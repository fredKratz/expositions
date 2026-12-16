import OMAStatements.S_oeis_a146123
import Mathlib

/-!
Self-contained proof of oeis-a146123.
Assembled under Apache-2.0 from:
- Reduction oeis-a146123.R1 by @Mapika
- Step oeis-a146123.R1.H1 by @k-sandhu
- Step oeis-a146123.R1.H2 by @tarnhold (PR #123826)
-/

section ReductionR1
/-!
# The window-sum-four arrays of Hardin

This reduction uses bounded radius-two connected components of the occupied binary cells.
Its two inputs are the polynomiality of the separated placement count and eleven finite
evaluations. A proof of both inputs with executable checks is available at
https://github.com/Mapika/open-math-agents/tree/4172ec2104ce7472ad6584072cf22c80fc288df3/research/neighbour-square-arrays.
The earlier A146125 certificate by sobrien032 (upstream PR 44773) handles a related board
with a different window and uses axis compression. This proof uses the sixteen windows
of A146123 and separates occupied cells at Manhattan distance greater than two.
The quartic was conjectured by Václav Kotěšovec in 2012 and the series and recurrence by
Colin Barker in 2018.
-/

namespace SquareWindows
open OMA.S_oeis_a146123

private abbrev Point (n : ℕ) := Fin n × Fin n
private def window (n r c : ℕ) : Finset (Point n) :=
  Finset.univ.filter fun p => r ≤ p.1.val ∧ p.1.val < r+(n-3) ∧
    c ≤ p.2.val ∧ p.2.val < c+(n-3)

private theorem shared_axis {n : ℕ} (hn : 5 ≤ n) (u v : Fin n)
    (h : u.val ≤ v.val+1 ∧ v.val ≤ u.val+1) :
    ∃ r ≤ 3, r ≤ u.val ∧ u.val < r+(n-3) ∧ r ≤ v.val ∧ v.val < r+(n-3) := by
  refine ⟨min 3 (min u.val v.val), by omega, ?_⟩
  have := u.isLt
  have := v.isLt
  omega

theorem shared_window {n : ℕ} (hn : 5 ≤ n) {p q : Point n} (h : Adj p q) :
    ∃ r ≤ 3, ∃ c ≤ 3, p ∈ window n r c ∧ q ∈ window n r c := by
  have hb : (p.1.val ≤ q.1.val + 1 ∧ q.1.val ≤ p.1.val + 1) ∧
      (p.2.val ≤ q.2.val + 1 ∧ q.2.val ≤ p.2.val + 1) := by
    rcases h with ⟨he, hw|hw⟩ | ⟨he,hw|hw⟩ <;> simp only [he] <;> omega
  obtain ⟨r,hr,hru,hru',hrv,hrv'⟩ := shared_axis hn _ _ hb.1
  obtain ⟨c,hc,hcu,hcu',hcv,hcv'⟩ := shared_axis hn _ _ hb.2
  exact ⟨r,hr,c,hc,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hru,hru',hcu,hcu'⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrv,hrv',hcv,hcv'⟩⟩

private def valid {n : ℕ} (x : Fin n → Fin n → ℕ) : Prop :=
  (∀ i j, IsSquare (x i j)) ∧ BlockSums (n-3) 4 x ∧
    ∀ p : Point n, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2

theorem binary {n : ℕ} (hn : 5 ≤ n) {x : Fin n → Fin n → ℕ} (hx : valid x)
    (p : Point n) : x p.1 p.2 ≤ 1 := by
  obtain ⟨q,ha,he⟩ := hx.2.2 p
  obtain ⟨r,hr,c,hc,hp,hq⟩ := shared_window hn ha
  have hne : p ≠ q := by
    rintro rfl
    rcases ha with ⟨_, h|h⟩ | ⟨_,h|h⟩ <;> omega
  have inc : ({p,q} : Finset (Point n)) ⊆ window n r c := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption
  have bound := Finset.sum_le_sum_of_subset (f := fun t : Point n => x t.1 t.2) inc
  rw [Finset.sum_pair hne] at bound
  have tot : ∑ t ∈ window n r c, x t.1 t.2 = 4 := hx.2.1 r c (by omega) (by omega)
  rw [tot, he] at bound
  obtain ⟨y,hy⟩ := hx.1 p.1 p.2
  by_cases h : y ≤ 1
  · interval_cases y <;> omega
  · have := Nat.mul_le_mul (show 2 ≤ y by omega) (show 2 ≤ y by omega)
    omega

private def validMask {n : ℕ} (s : Finset (Point n)) : Prop :=
  (∀ r ≤ 3, ∀ c ≤ 3, ((window n r c) ∩ s).card = 4) ∧
    ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)

private def marked {n : ℕ} (x : Fin n → Fin n → ℕ) := Finset.univ.filter fun p : Point n => x p.1 p.2 = 1
private def board {n : ℕ} (s : Finset (Point n)) (i j : Fin n) : ℕ := if (i,j) ∈ s then 1 else 0

private theorem sum_board {n : ℕ} (s : Finset (Point n)) (r c : ℕ) :
    ∑ t ∈ window n r c, board s t.1 t.2 = ((window n r c) ∩ s).card := by
  simp [board]

private theorem board_marked {n : ℕ} (hn : 5 ≤ n) {x : Fin n → Fin n → ℕ} (hx : valid x) :
    board (marked x) = x := by
  funext i j
  have h : x i j ≤ 1 := binary hn hx (i,j)
  simp only [board,marked,Finset.mem_filter,Finset.mem_univ,true_and]
  split <;> omega

theorem valid_board {n : ℕ} (hn : 5 ≤ n) (s : Finset (Point n)) : valid (board s) ↔ validMask s := by
  have biff (p q : Point n) : board s q.1 q.2 = board s p.1 p.2 ↔ (q ∈ s ↔ p ∈ s) := by
    simp only [board,Prod.mk.eta]
    split_ifs <;> simp_all
  constructor
  · intro h
    refine ⟨fun r hr c hc => ?_, ?_⟩
    · rw [← sum_board]
      exact h.2.1 r c (by omega) (by omega)
    · intro p
      obtain ⟨q,hd,he⟩ := h.2.2 p
      exact ⟨q,hd,(biff _ _).mp he⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      unfold board
      split <;> simp
    · intro r c hr hc
      exact (sum_board s r c).trans (h.1 _ (by omega) _ (by omega))
    · intro p
      obtain ⟨q,hd,he⟩ := h.2 p
      exact ⟨q,hd,(biff _ _).mpr he⟩

theorem source_binary_count {n : ℕ} (hn : 5 ≤ n) :
    a n = Nat.card {s : Finset (Point n) // validMask s} := by
  apply Nat.card_congr
  change {x : Fin n → Fin n → ℕ // valid x} ≃ _
  exact {
    toFun := fun ⟨x,hx⟩ => ⟨marked x,(valid_board hn _).mp ((board_marked hn hx).symm ▸ hx)⟩
    invFun := fun ⟨s,hs⟩ => ⟨board s,(valid_board hn _).mpr hs⟩
    left_inv := fun ⟨_,hx⟩ => Subtype.ext (board_marked hn hx)
    right_inv := fun ⟨s,_⟩ => Subtype.ext (by ext p; simp [marked,board])
  }
end SquareWindows


namespace SquareWindows

private theorem axis_set {n : ℕ} (hn : 12 ≤ n) (s : Finset (Point n)) (hs : s.Nonempty)
    (coord : Point n → Fin n) (bound : ∀ p ∈ s, ∀ q ∈ s, (coord p).val ≤ (coord q).val+8) :
    ∃ r ≤ 3, ∀ p ∈ s, r ≤ (coord p).val ∧ (coord p).val < r+(n-3) := by
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image s (fun p => (coord p).val) hs
  refine ⟨min 3 (coord u).val, by omega, ?_⟩
  intro p hp
  have := hmin _ hp
  have := bound p hp u hu
  have := (coord p).isLt
  omega

theorem local_card {n : ℕ} (hn : 12 ≤ n) {s : Finset (Point n)} (hs : validMask s)
    {c : Finset (Point n)} (hc : c ⊆ s) (b : ∀ p ∈ c, ∀ q ∈ c,
      p.1.val ≤ q.1.val+8 ∧ p.2.val ≤ q.2.val+8) : c.card ≤ 4 := by
  rcases c.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨r,hr,hr'⟩ := axis_set hn c hne Prod.fst (fun p hp q hq => (b p hp q hq).1)
  obtain ⟨t,ht,ht'⟩ := axis_set hn c hne Prod.snd (fun p hp q hq => (b p hp q hq).2)
  have incl : c ⊆ window n r t ∩ s := by
    intro p hp
    have h1 := hr' p hp
    have h2 := ht' p hp
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1.1,h1.2,h2⟩, hc hp⟩
  exact (Finset.card_le_card incl).trans (hs.1 r hr t ht).le

/-- A distance-two step implies these four coordinate bounds. -/
private def Near {n : ℕ} (p q : Point n) : Prop :=
  p.1.val ≤ q.1.val+2 ∧ q.1.val ≤ p.1.val+2 ∧
  p.2.val ≤ q.2.val+2 ∧ q.2.val ≤ p.2.val+2

/-- Connected growth, with one point added beside the existing group at each stage. -/
private inductive Grown (n : ℕ) : Finset (Point n) → Prop
  | one (p : Point n) : Grown n {p}
  | add {c : Finset (Point n)} {q : Point n} (g : Grown n c) (new_point : q ∉ c)
      (linked : ∃ p ∈ c, Near p q) : Grown n (insert q c)

private theorem spread {n : ℕ} {c : Finset (Point n)} (g : Grown n c) :
    ∀ p ∈ c, ∀ q ∈ c, p.1.val ≤ q.1.val+2*(c.card-1) ∧ p.2.val ≤ q.2.val+2*(c.card-1) := by
  induction g with
  | one => simp
  | @add c z g hz hl ih =>
    obtain ⟨u,hu,hu1,hu2,hu3,hu4⟩ := hl
    have ce : 0 < c.card := Finset.card_pos.mpr ⟨_,hu⟩
    rw [Finset.card_insert_of_notMem hz]
    intro p hp q hq
    simp only [Finset.mem_insert] at hp hq
    rcases hp with rfl|hp <;> rcases hq with rfl|hq
    · omega
    · have := ih u hu q hq
      omega
    · have := ih p hp u hu
      omega
    · have := ih p hp q hq
      omega

theorem cluster_card {n : ℕ} (hn : 12 ≤ n) {s : Finset (Point n)} (hs : validMask s)
    {c : Finset (Point n)} (g : Grown n c) (hc : c ⊆ s) : c.card ≤ 4 := by
  induction g with
  | one => simp
  | @add c q g hq hl ih =>
    have prev : c.card ≤ 4 := ih (fun p hp => hc (Finset.mem_insert_of_mem hp))
    have lim : (insert q c).card ≤ 5 := by rw [Finset.card_insert_of_notMem hq]; omega
    apply local_card hn hs hc
    intro p hp z hz
    have := spread (Grown.add g hq hl) p hp z hz
    omega

end SquareWindows


namespace SquareWindows
open OMA.S_oeis_a146123

private theorem adj_sym {n : ℕ} {p q : Point n} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h,k⟩ | ⟨h,k⟩
  · exact Or.inl ⟨h.symm,k.symm⟩
  · exact Or.inr ⟨h.symm,k.symm⟩

/-- Manhattan distance at most two without introducing integer coordinates. -/
private def linked {n : ℕ} (p q : Point n) : Prop :=
  p = q ∨ Adj p q ∨ ∃ z, Adj p z ∧ Adj z q

private theorem linked_sym {n : ℕ} {p q : Point n} (h : linked p q) : linked q p := by
  rcases h with rfl|h|⟨z,h1,h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (adj_sym h))
  · exact Or.inr (Or.inr ⟨z,adj_sym h2,adj_sym h1⟩)

private theorem adj_bounds {n : ℕ} {p q : Point n} (h : Adj p q) :
    p.1.val ≤ q.1.val+1 ∧ q.1.val ≤ p.1.val+1 ∧
    p.2.val ≤ q.2.val+1 ∧ q.2.val ≤ p.2.val+1 := by
  rcases h with ⟨he,hw|hw⟩ | ⟨he,hw|hw⟩ <;> simp only [he] <;> omega

private theorem linked_near {n : ℕ} {p q : Point n} (h : linked p q) : Near p q := by
  unfold Near
  rcases h with rfl|h|⟨z,h1,h2⟩
  · omega
  · have := adj_bounds h
    omega
  · have := adj_bounds h1
    have := adj_bounds h2
    omega

private inductive Connected {n : ℕ} : Finset (Point n) → Prop
  | one (p : Point n) : Connected {p}
  | add {c : Finset (Point n)} {q : Point n} (g : Connected c) (fresh : q ∉ c)
      (link : ∃ p ∈ c, linked p q) : Connected (insert q c)

theorem Connected.grown {n : ℕ} {c : Finset (Point n)} (h : Connected c) : Grown n c := by
  induction h with
  | one p => exact .one p
  | add _ fresh link ih =>
    obtain ⟨p,hp,h⟩ := link
    exact .add ih fresh ⟨p,hp,linked_near h⟩

private def closedInside {n : ℕ} (s c : Finset (Point n)) : Prop :=
  ∀ p ∈ c, ∀ q ∈ s, linked p q → q ∈ c

private def component {n : ℕ} (s c : Finset (Point n)) : Prop :=
  c ⊆ s ∧ Connected c ∧ closedInside s c

private theorem extend {n : ℕ} {s c : Finset (Point n)} (hc : c ⊆ s) (h : Connected c) :
    ∃ d, c ⊆ d ∧ component s d := by
  classical
  by_cases done : closedInside s c
  · exact ⟨c,Finset.Subset.rfl,hc,h,done⟩
  · unfold closedInside at done
    push Not at done
    obtain ⟨p,hp,q,hqs,link,fresh⟩ := done
    have grow := Connected.add h fresh ⟨p,hp,link⟩
    have sub : insert q c ⊆ s := Finset.insert_subset hqs hc
    obtain ⟨d,inc,hd⟩ := extend sub grow
    exact ⟨d,Finset.Subset.trans (Finset.subset_insert _ _) inc,hd⟩
termination_by s.card - c.card
decreasing_by
  have hlt := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem fresh] at hlt ⊢
  omega

theorem exists_component {n : ℕ} {s : Finset (Point n)} {p : Point n} (hp : p ∈ s) :
    ∃ d, p ∈ d ∧ component s d := by
  obtain ⟨d,hd,h⟩ := extend (Finset.singleton_subset_iff.mpr hp) (Connected.one p)
  exact ⟨d,hd (Finset.mem_singleton_self p),h⟩

private theorem connected_in_closed {n : ℕ} {s c d : Finset (Point n)}
    (hc : Connected c) (hs : c ⊆ s) (hd : closedInside s d) :
    ∀ z ∈ c, z ∈ d → c ⊆ d := by
  induction hc with
  | one p => simp
  | @add c q g fresh link ih =>
    obtain ⟨u,hu,hl⟩ := link
    have sc : c ⊆ s := (Finset.subset_insert _ _).trans hs
    have sq : q ∈ s := hs (Finset.mem_insert_self _ _)
    intro z hz hzd
    have prev : c ⊆ d := by
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ih sc u hu (hd _ hzd _ (sc hu) (linked_sym hl))
      · exact ih sc z hz hzd
    exact Finset.insert_subset (hd u (prev hu) q sq hl) prev

theorem component_unique {n : ℕ} {s c d : Finset (Point n)} (hc : component s c)
    (hd : component s d) {p : Point n} (hpc : p ∈ c) (hpd : p ∈ d) : c = d :=
  Finset.Subset.antisymm (connected_in_closed hc.2.1 hc.1 hd.2.2 p hpc hpd)
    (connected_in_closed hd.2.1 hd.1 hc.2.2 p hpd hpc)

private def goodNeighbours {n : ℕ} (s : Finset (Point n)) : Prop :=
  ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)

theorem component_good {n : ℕ} {s c : Finset (Point n)} (hs : goodNeighbours s)
    (hc : component s c) : goodNeighbours c := by
  intro p
  obtain ⟨q,hq,he⟩ := hs p
  refine ⟨q,hq,?_,?_⟩
  · intro h
    exact hc.2.2 q h p (he.mp (hc.1 h)) (Or.inr (Or.inl (adj_sym hq)))
  · intro h
    exact hc.2.2 p h q (he.mpr (hc.1 h)) (Or.inr (Or.inl hq))

end SquareWindows


namespace SquareWindows
open OMA.S_oeis_a146123

private noncomputable def components {n : ℕ} (s : Finset (Point n)) : Finset (Finset (Point n)) := by
  classical
  exact s.powerset.filter (component s)

theorem mem_components {n : ℕ} {s c : Finset (Point n)} : c ∈ components s ↔ component s c := by
  classical
  simp only [components, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

private def occupied {n : ℕ} (F : Finset (Finset (Point n))) := F.biUnion id

theorem mem_occupied {n : ℕ} {F : Finset (Finset (Point n))} {p : Point n} :
    p ∈ occupied F ↔ ∃ c ∈ F, p ∈ c := Finset.mem_biUnion

theorem occupied_components {n : ℕ} (s : Finset (Point n)) : occupied (components s) = s := by
  ext p
  rw [mem_occupied]
  constructor
  · rintro ⟨c,hc,hp⟩
    exact (mem_components.mp hc).1 hp
  · intro hp
    obtain ⟨c,hpc,hc⟩ := exists_component hp
    exact ⟨c,mem_components.mpr hc,hpc⟩

private def separated {n : ℕ} (F : Finset (Finset (Point n))) : Prop :=
  ∀ c ∈ F, ∀ d ∈ F, ∀ p ∈ c, ∀ q ∈ d, linked p q → c = d

theorem components_separated {n : ℕ} (s : Finset (Point n)) : separated (components s) := by
  intro c hc d hd p hp q hq hl
  have cc := mem_components.mp hc
  have cd := mem_components.mp hd
  exact component_unique cc cd (cc.2.2 p hp q (cd.1 hq) hl) hq

private theorem connected_nonempty {n : ℕ} {c : Finset (Point n)} (h : Connected c) : c.Nonempty := by
  cases h with
  | one p => exact ⟨p,by simp⟩
  | add _ _ _ => exact ⟨_,Finset.mem_insert_self _ _⟩

private theorem component_of_family {n : ℕ} {F : Finset (Finset (Point n))}
    (sep : separated F) {c} (hc : c ∈ F) (con : Connected c) : component (occupied F) c := by
  refine ⟨fun p hp => mem_occupied.mpr ⟨c,hc,hp⟩,con,?_⟩
  intro p hp q hq hl
  obtain ⟨d,hd,hqd⟩ := mem_occupied.mp hq
  exact (sep c hc d hd p hp q hqd hl) ▸ hqd

theorem components_occupied {n : ℕ} {F : Finset (Finset (Point n))}
    (sep : separated F) (con : ∀ c ∈ F, Connected c) : components (occupied F) = F := by
  ext c
  rw [mem_components]
  constructor
  · intro hc
    obtain ⟨p,hp⟩ := connected_nonempty hc.2.1
    obtain ⟨d,hd,hpd⟩ := mem_occupied.mp (hc.1 hp)
    exact (component_unique hc (component_of_family sep hd (con d hd)) hp hpd) ▸ hd
  · intro hc
    exact component_of_family sep hc (con c hc)

private theorem has_neighbour {n : ℕ} (hn : 2 ≤ n) (p : Point n) : ∃ q, Adj p q := by
  have hi := p.1.isLt
  by_cases hz : p.1.val = 0
  · exact ⟨(⟨1,by omega⟩,p.2),Or.inr ⟨rfl,Or.inl (by simp [hz])⟩⟩
  · exact ⟨(⟨p.1.val-1,by omega⟩,p.2),Or.inr ⟨rfl,Or.inr (by change p.1.val-1+1 = p.1.val; omega)⟩⟩

private theorem adjacent_sym {n : ℕ} {p q : Point n} (h : Adj p q) : Adj q p := by
  rcases h with ⟨h,k⟩ | ⟨h,k⟩
  · exact Or.inl ⟨h.symm,k.symm⟩
  · exact Or.inr ⟨h.symm,k.symm⟩

theorem occupied_good {n : ℕ} (hn : 2 ≤ n) {F : Finset (Finset (Point n))}
    (sep : separated F) (good : ∀ c ∈ F, goodNeighbours c) : goodNeighbours (occupied F) := by
  classical
  intro p
  by_cases hp : p ∈ occupied F
  · obtain ⟨c,hc,hpc⟩ := mem_occupied.mp hp
    obtain ⟨q,hq,he⟩ := good c hc p
    exact ⟨q,hq,iff_of_true (mem_occupied.mpr ⟨c,hc,he.mpr hpc⟩) hp⟩
  · obtain ⟨u,hu⟩ := has_neighbour hn p
    by_cases hm : u ∈ occupied F
    · obtain ⟨c,hc,huc⟩ := mem_occupied.mp hm
      obtain ⟨q,hq,he⟩ := good c hc p
      have hqc : q ∉ c := fun h => hp (mem_occupied.mpr ⟨c,hc,he.mp h⟩)
      refine ⟨q,hq,iff_of_false ?_ hp⟩
      intro h
      obtain ⟨d,hd,hqd⟩ := mem_occupied.mp h
      have same := sep c hc d hd u huc q hqd (Or.inr (Or.inr ⟨p,adjacent_sym hu,hq⟩))
      exact hqc (same ▸ hqd)
    · exact ⟨u,hu,iff_of_false hm hp⟩

private def legalFamily {n : ℕ} (F : Finset (Finset (Point n))) : Prop :=
  (∀ c ∈ F, Connected c ∧ c.card ≤ 4 ∧ goodNeighbours c) ∧ separated F ∧
    ∀ r ≤ 3, ∀ t ≤ 3, ((window n r t) ∩ occupied F).card = 4

theorem valid_iff_family {n : ℕ} (hn : 12 ≤ n) {s : Finset (Point n)} :
    validMask s ↔ legalFamily (components s) := by
  rw [legalFamily,occupied_components]
  constructor
  · intro hs
    refine ⟨?_,components_separated _,hs.1⟩
    intro c hc
    have h := mem_components.mp hc
    exact ⟨h.2.1,cluster_card hn hs h.2.1.grown h.1,component_good hs.2 h⟩
  · rintro ⟨hg,hsep,hw⟩
    refine ⟨hw,?_⟩
    rw [←occupied_components s]
    exact occupied_good (by omega) hsep (fun c hc => (hg c hc).2.2)

theorem legal_occupied {n : ℕ} (hn : 12 ≤ n) {F : Finset (Finset (Point n))}
    (hF : legalFamily F) : validMask (occupied F) := by
  exact ⟨hF.2.2,occupied_good (by omega) hF.2.1 (fun c hc => (hF.1 c hc).2.2)⟩

private noncomputable def familyEquiv {n : ℕ} (hn : 12 ≤ n) :
    {s : Finset (Point n) // validMask s} ≃ {F : Finset (Finset (Point n)) // legalFamily F} where
  toFun s := ⟨components s.val,(valid_iff_family hn).mp s.property⟩
  invFun F := ⟨occupied F.val,legal_occupied hn F.property⟩
  left_inv s := Subtype.ext (occupied_components s.val)
  right_inv F := Subtype.ext (components_occupied F.property.2.1 (fun c hc => (F.property.1 c hc).1))

theorem source_family_count {n : ℕ} (hn : 12 ≤ n) :
    a n = Nat.card {F : Finset (Finset (Point n)) // legalFamily F} :=
  (source_binary_count (by omega)).trans (Nat.card_congr (familyEquiv hn))

end SquareWindows


namespace SquareWindows

/-- The exponent of one window in the product of the placement monomials. -/
theorem additive_exponent {n : ℕ} {F : Finset (Finset (Point n))} (sep : separated F)
    (w : Finset (Point n)) : ((occupied F) ∩ w).card = ∑ c ∈ F, (c ∩ w).card := by
  classical
  unfold occupied
  rw [Finset.biUnion_inter]
  apply Finset.card_biUnion
  intro c hc d hd ne
  apply Finset.disjoint_left.mpr
  intro p hpc hpd
  have hl : linked p p := Or.inl rfl
  exact ne (sep c hc d hd p (Finset.mem_inter.mp hpc).1 p (Finset.mem_inter.mp hpd).1 hl)

/-- An intrinsic finite cut condition for distance-two connectivity. -/
private def cutConnected {n : ℕ} (c : Finset (Point n)) : Prop :=
  c.Nonempty ∧ ∀ d : Finset (Point n), d.Nonempty → d ⊆ c →
    (∀ p ∈ d, ∀ q ∈ c, linked p q → q ∈ d) → d = c

theorem connected_iff_cut {n : ℕ} {c : Finset (Point n)} : Connected c ↔ cutConnected c := by
  constructor
  · intro h
    refine ⟨connected_nonempty h,?_⟩
    intro d hd sub closed
    obtain ⟨p,hp⟩ := hd
    exact Finset.Subset.antisymm sub (connected_in_closed h Finset.Subset.rfl closed p (sub hp) hp)
  · rintro ⟨⟨p,hp⟩,cut⟩
    obtain ⟨d,hd,comp⟩ := exists_component hp
    have same := cut d ⟨p,hd⟩ comp.1 comp.2.2
    exact same ▸ comp.2.1

private def admissible {n : ℕ} (F : Finset (Finset (Point n))) : Prop :=
  (∀ c ∈ F, cutConnected c ∧ c.card ≤ 4 ∧ goodNeighbours c) ∧ separated F ∧
  ∀ r ≤ 3, ∀ t ≤ 3, (∑ c ∈ F, (c ∩ window n r t).card) = 4

theorem legal_iff_admissible {n : ℕ} {F : Finset (Finset (Point n))} :
    legalFamily F ↔ admissible F := by
  simp only [admissible,←connected_iff_cut]
  constructor
  · rintro ⟨c,sep,h⟩
    refine ⟨c,sep,fun r hr t ht => ?_⟩
    rw [← additive_exponent sep,Finset.inter_comm]
    exact h r hr t ht
  · rintro ⟨c,sep,h⟩
    refine ⟨c,sep,fun r hr t ht => ?_⟩
    rw [Finset.inter_comm,additive_exponent sep]
    exact h r hr t ht

theorem source_admissible_count {n : ℕ} (hn : 12 ≤ n) :
    OMA.S_oeis_a146123.a n = Nat.card {F : Finset (Finset (Point n)) // admissible F} :=
  (source_family_count hn).trans (Nat.card_congr (Equiv.subtypeEquivRight fun _ => legal_iff_admissible))

end SquareWindows


namespace SquareWindows
open OMA.S_oeis_a146123

private theorem windows_five (r c : Fin 4) : (window 5 r.val c.val).card = 4 := by
  revert r c
  decide

private theorem full_five : validMask (Finset.univ : Finset (Point 5)) := by
  constructor
  · intro r hr c hc
    simpa using windows_five ⟨r,by omega⟩ ⟨c,by omega⟩
  · have exists_adj : ∀ p : Point 5, ∃ q, Adj p q := by
      intro p
      by_cases h : p.1.val = 0
      · exact ⟨(1,p.2),Or.inr ⟨rfl,Or.inl (by simp [h])⟩⟩
      · exact ⟨(⟨p.1.val-1,by have := p.1.isLt; omega⟩,p.2),Or.inr ⟨rfl,Or.inr (by
          change p.1.val-1+1=p.1.val; omega)⟩⟩
    intro p
    obtain ⟨q,h⟩ := exists_adj p
    exact ⟨q,h,by simp⟩

private theorem unique_five {s : Finset (Point 5)} (hs : validMask s) : s = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro p
  let r : Fin 4 := ⟨min p.1.val 3, by omega⟩
  let c : Fin 4 := ⟨min p.2.val 3, by omega⟩
  have inside : p ∈ window 5 r.val c.val := by
    simp only [window,Finset.mem_filter,Finset.mem_univ,true_and]
    dsimp [r,c]
    have := p.1.isLt
    have := p.2.isLt
    omega
  have h : window 5 r.val c.val ∩ s = window 5 r.val c.val := by
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [windows_five,hs.1 r.val (by omega) c.val (by omega)]
  exact (Finset.mem_inter.mp (h ▸ inside)).2

theorem count_five : a 5 = 1 := by
  rw [source_binary_count (by decide : 5≤5)]
  exact (Nat.card_eq_one_iff_exists).mpr ⟨⟨Finset.univ,full_five⟩,fun b => Subtype.ext (unique_five b.property)⟩

end SquareWindows


namespace SquareWindows

/-- The number of occupied cells on row i in the horizontal interval starting at c. -/
private def rowSlice {n : ℕ} (s : Finset (Point n)) (i c : ℕ) : Finset (Point n) :=
  s.filter fun p => p.1.val = i ∧ c ≤ p.2.val ∧ p.2.val < c+(n-3)

theorem shift_balance {n : ℕ} (hn : 4 ≤ n) (s : Finset (Point n)) (r c : ℕ) :
    ((window n (r+1) c) ∩ s).card + (rowSlice s r c).card =
    ((window n r c) ∩ s).card + (rowSlice s (r+(n-3)) c).card := by
  classical
  let mid := s.filter fun p => r < p.1.val ∧ p.1.val < r+(n-3) ∧
    c ≤ p.2.val ∧ p.2.val < c+(n-3)
  have left : window n r c ∩ s = mid ∪ rowSlice s r c := by
    ext p
    simp only [mid,rowSlice,window,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    grind
  have right : window n (r+1) c ∩ s = mid ∪ rowSlice s (r+(n-3)) c := by
    ext p
    simp only [mid,rowSlice,window,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    grind
  have dis1 : Disjoint mid (rowSlice s r c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [mid,rowSlice,Finset.mem_filter] at hp hq
    omega
  have dis2 : Disjoint mid (rowSlice s (r+(n-3)) c) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [mid,rowSlice,Finset.mem_filter] at hp hq
    omega
  rw [left,right,Finset.card_union_of_disjoint dis1,Finset.card_union_of_disjoint dis2]
  omega

private def rowChecks {n : ℕ} (s : Finset (Point n)) : Prop :=
  (∀ c ≤ 3, (window n 0 c ∩ s).card = 4 ∧
    ∀ r < 3, (rowSlice s r c).card = (rowSlice s (r+(n-3)) c).card) ∧ goodNeighbours s

theorem valid_iff_rowChecks {n : ℕ} (hn : 4 ≤ n) (s : Finset (Point n)) :
    validMask s ↔ rowChecks s := by
  constructor
  · rintro ⟨hw,hg⟩
    refine ⟨fun c hc => ⟨hw 0 (by decide) c hc,?_⟩,hg⟩
    intro r hr
    have h := shift_balance hn s r c
    rw [hw (r+1) (by omega) c hc,hw r (by omega) c hc] at h
    omega
  · rintro ⟨hc,hg⟩
    refine ⟨?_,hg⟩
    intro r hr c hcol
    obtain ⟨h0,hs⟩ := hc c hcol
    induction r with
    | zero => exact h0
    | succ r ih =>
      have h := shift_balance hn s r c
      rw [ih (by omega),hs r (by omega)] at h
      omega

theorem source_row_count {n : ℕ} (hn : 5 ≤ n) :
    OMA.S_oeis_a146123.a n = Nat.card {s : Finset (Point n) // rowChecks s} :=
  (source_binary_count hn).trans (Nat.card_congr (Equiv.subtypeEquivRight fun s =>
    valid_iff_rowChecks (by omega) s))

end SquareWindows


namespace OMA.R_oeis_a146123_R1
open OMA.S_oeis_a146123 SquareWindows PowerSeries

/-- Counts obtained by the finite binary-board enumeration at widths five through sixteen. -/
private def initial : ℕ → ℕ
  | 5 => 1
  | 6 => 540
  | 7 => 4120
  | 8 => 12188
  | 9 => 31000
  | 10 => 67216
  | 11 => 129464
  | 12 => 228136
  | 13 => 375388
  | 14 => 585140
  | 15 => 873076
  | 16 => 1256644
  | _ => 0

/-- From width twelve on, the count of pairwise separated, individually permitted
connected groups with four occupied cells per window is polynomial of degree at most four. -/
def H1 : Prop := ∃ c₄ c₃ c₂ c₁ c₀ : ℚ, ∀ n : ℕ, 12 ≤ n →
  let P := Fin n × Fin n
  let near : P → P → Prop := fun p q => p=q ∨ Adj p q ∨ ∃ z, Adj p z ∧ Adj z q
  let connected (c : Finset P) := c.Nonempty ∧ ∀ d : Finset P, d.Nonempty → d ⊆ c →
    (∀ p ∈ d, ∀ q ∈ c, near p q → q ∈ d) → d = c
  let good (c : Finset P) := ∀ p, ∃ q, Adj p q ∧ (q ∈ c ↔ p ∈ c)
  let w (r t : ℕ) := Finset.univ.filter fun p : P => r ≤ p.1.val ∧ p.1.val < r+(n-3) ∧
    t ≤ p.2.val ∧ p.2.val < t+(n-3)
  ((Nat.card {F : Finset (Finset P) //
    (∀ c ∈ F, connected c ∧ c.card ≤ 4 ∧ good c) ∧
    (∀ c ∈ F, ∀ d ∈ F, ∀ p ∈ c, ∀ q ∈ d, near p q → c=d) ∧
    ∀ r ≤ 3, ∀ t ≤ 3, (∑ c ∈ F, (c ∩ w r t).card) = 4} : ℕ) : ℚ) =
    c₄*n^4 + c₃*n^3 + c₂*n^2 + c₁*n + c₀

/-- Eleven finite row enumerations. Check the top window in each column position
and match the weights of the first three rows to their three bottom partners. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 16 →
  let P := Fin n × Fin n
  let w (r t : ℕ) := Finset.univ.filter fun p : P => r ≤ p.1.val ∧ p.1.val < r+(n-3) ∧
    t ≤ p.2.val ∧ p.2.val < t+(n-3)
  let row (s : Finset P) (i t : ℕ) := s.filter fun p =>
    p.1.val=i ∧ t ≤ p.2.val ∧ p.2.val < t+(n-3)
  Nat.card {s : Finset P // (∀ t ≤ 3, (w 0 t ∩ s).card=4 ∧
    ∀ i < 3, (row s i t).card = (row s (i+(n-3)) t).card) ∧
    ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)} =
    ([540,4120,12188,31000,67216,129464,228136,375388,585140,873076,1256644] : List ℕ).getD (n-6) 0

section


theorem small (h : H2) {n : ℕ} (lower : 5 ≤ n) (upper : n ≤ 16) : a n = initial n := by
  by_cases eq : n = 5
  · subst n
    exact count_five
  · have hl : 6 ≤ n := by omega
    have table := h n hl upper
    rw [source_row_count lower]
    exact table.trans (by interval_cases n <;> rfl)

private def quartic (x : ℚ) : ℚ := (147/2)*x^4 - 1355*x^3 + (18985/2)*x^2 - 29703*x + 34996

theorem quartic_count (h1 : H1) (h2 : H2) {n : ℕ} (hn : 8≤n) : (a n : ℚ) = quartic n := by
  obtain ⟨c₄,c₃,c₂,c₁,c₀,h⟩ := h1
  have p (m : ℕ) (hm : 12 ≤ m) :
      (a m : ℚ) = c₄*m^4+c₃*m^3+c₂*m^2+c₁*m+c₀ := by
    rw [source_admissible_count hm]
    exact h m hm
  have rows (m : ℕ) (hl : 12 ≤ m) (hu : m ≤ 16) :
      (initial m : ℚ) = c₄*m^4+c₃*m^3+c₂*m^2+c₁*m+c₀ := by
    rw [←small h2 (by omega) hu]
    exact p m hl
  have q₁ := rows 12 (by decide) (by decide)
  have q₂ := rows 13 (by decide) (by decide)
  have q₃ := rows 14 (by decide) (by decide)
  have q₄ := rows 15 (by decide) (by decide)
  have q₅ := rows 16 (by decide) (by decide)
  norm_num [initial] at q₁ q₂ q₃ q₄ q₅
  have a₄ : c₄ = 147/2 := by linarith
  have a₃ : c₃ = -1355 := by linarith
  have a₂ : c₂ = 18985/2 := by linarith
  have a₁ : c₁ = -29703 := by linarith
  have a₀ : c₀ = 34996 := by linarith
  by_cases hl : 12 ≤ n
  · rw [p n hl,a₄,a₃,a₂,a₁,a₀]
    unfold quartic
    ring
  · have hsmall := small h2 (n:=n) (by omega) (by omega)
    rw [hsmall]
    interval_cases n <;> norm_num [quartic,initial]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a146123.main := by
  intro h1 h2
  have step (k : ℕ) : (a (k+13) : ℚ) = 5*a (k+12) - 10*a (k+11) + 10*a (k+10)
      - 5*a (k+9) + a (k+8) := by
    rw [quartic_count h1 h2 (by omega : 8≤k+13),quartic_count h1 h2 (by omega : 8≤k+12),
      quartic_count h1 h2 (by omega : 8≤k+11),quartic_count h1 h2 (by omega : 8≤k+10),
      quartic_count h1 h2 (by omega : 8≤k+9),quartic_count h1 h2 (by omega : 8≤k+8)]
    push_cast
    unfold quartic
    ring
  constructor
  · let F : PowerSeries ℚ := mk (fun n => if n < 5 then 0 else (a n : ℚ))
    change F * _ = _
    have denom : F * (1-X)^5 = F - C (5:ℚ)*(F*X^1) + C (10:ℚ)*(F*X^2)
        - C (10:ℚ)*(F*X^3) + C (5:ℚ)*(F*X^4) - C (1:ℚ)*(F*X^5) := by
      simp only [map_ofNat,map_one]
      ring
    have num : (X:PowerSeries ℚ)^5 + 535*X^6 + 1430*X^7 - 3022*X^8 + 5865*X^9
        - 4405*X^10 + 1564*X^11 - 204*X^12 =
        C (1:ℚ)*X^5 + C (535:ℚ)*X^6 + C (1430:ℚ)*X^7 - C (3022:ℚ)*X^8
        + C (5865:ℚ)*X^9 - C (4405:ℚ)*X^10 + C (1564:ℚ)*X^11 - C (204:ℚ)*X^12 := by
      simp only [map_ofNat,map_one,one_mul]
    rw [denom,num]
    ext n
    simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',F,coeff_mk]
    by_cases hn : n ≤ 12
    · interval_cases n <;> norm_num [small h2 (by decide : 5≤5) (by decide : 5≤16),
          small h2 (by decide : 5≤6) (by decide : 6≤16), small h2 (by decide : 5≤7) (by decide : 7≤16),
          small h2 (by decide : 5≤8) (by decide : 8≤16), small h2 (by decide : 5≤9) (by decide : 9≤16),
          small h2 (by decide : 5≤10) (by decide : 10≤16), small h2 (by decide : 5≤11) (by decide : 11≤16),
          small h2 (by decide : 5≤12) (by decide : 12≤16), initial]
    · obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
      simp
      simp only [if_neg (by omega : ¬ k+13<5),if_neg (by omega : ¬ k+12<5),
        if_neg (by omega : ¬ k+11<5),if_neg (by omega : ¬ k+10<5),
        if_neg (by omega : ¬ k+9<5),if_neg (by omega : ¬ k+8<5)]
      linarith only [step k]
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+13 := ⟨n-13,by omega⟩
    simp
    exact_mod_cast step k

end

end OMA.R_oeis_a146123_R1
end ReductionR1

section StepH1
/-!
Axis-compression proof of OMA.R_oeis_a146123_R1.H1.
Adapts the support-rank gap-embedding framework from A146125/A146126
to the sixteen (n-3) x (n-3) windows of sum four (boundary width 3 on each side),
showing that the count is a polynomial of degree at most four for all n >= 12.
-/

namespace A146123H1

open Finset Polynomial OMA.S_oeis_a146123

private abbrev compressedPoint (n : ℕ) := Fin n × Fin n

private def compressedWindow (n r c : ℕ) : Finset (compressedPoint n) :=
  Finset.univ.filter fun p => r ≤ p.1.val ∧ p.1.val < r + (n - 3) ∧
    c ≤ p.2.val ∧ p.2.val < c + (n - 3)

private def compressedGoodNeighbours {n : ℕ} (s : Finset (compressedPoint n)) : Prop :=
  ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)

private def compressedValidMask {n : ℕ} (s : Finset (compressedPoint n)) : Prop :=
  (∀ r ≤ 3, ∀ c ≤ 3, ((compressedWindow n r c) ∩ s).card = 4) ∧ compressedGoodNeighbours s

private def middle {n : ℕ} (i : Fin n) : Prop := 3 ≤ i.val ∧ i.val < n - 3

private instance {n : ℕ} (i : Fin n) : Decidable (middle i) := by
  unfold middle; infer_instance

private theorem axis_weight {n : ℕ} (hn : 6 ≤ n) {s : Finset (compressedPoint n)}
    (hw : ∀ r ≤ 3, ∀ c ≤ 3, ((compressedWindow n r c) ∩ s).card = 4) :
    (s.filter fun p => middle p.1).card + (s.filter fun p => middle p.2).card ≤ 8 := by
  have w (r : ℕ) (hr : r ≤ 3) : (s.filter fun p => p ∈ compressedWindow n r r).card = 4 := by
    rw [filter_mem_eq_inter, inter_comm]
    exact hw r hr r hr
  have two : (s.filter fun p => p ∈ compressedWindow n 0 0).card +
      (s.filter fun p => p ∈ compressedWindow n 3 3).card = 8 := by
    rw [w _ (by decide), w _ (by decide)]
  rw [← two]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have ar := p.1.isLt
  have ac := p.2.isLt
  by_cases r0 : 3 ≤ p.1.val <;> by_cases r3 : p.1.val < n - 3 <;>
    by_cases c0 : 3 ≤ p.2.val <;> by_cases c3 : p.2.val < n - 3 <;>
    simp [compressedWindow, middle, r0, r3, c0, c3, show 3 + (n - 3) = n by omega] <;> omega

private abbrev Gap (r : ℕ) := Finset (Fin (r + 1))
private abbrev Grid (r c : ℕ) := Finset (Fin r × Fin c)

private def touch {r : ℕ} (g : Gap r) (i j : Fin r) : Prop :=
  (i.val + 1 = j.val ∧ j.castSucc ∉ g) ∨ (j.val + 1 = i.val ∧ i.castSucc ∉ g)

private def rankAdj {r c : ℕ} (R : Gap r) (C : Gap c) (p q : Fin r × Fin c) : Prop :=
  (p.1 = q.1 ∧ touch C p.2 q.2) ∨ (p.2 = q.2 ∧ touch R p.1 q.1)

private def door {r c : ℕ} (R : Gap r) (C : Gap c) (p : Fin r × Fin c) : Prop :=
  p.1.castSucc ∈ R ∨ p.1.succ ∈ R ∨ p.2.castSucc ∈ C ∨ p.2.succ ∈ C

private def Valid {r c : ℕ} (S : Grid r c) (R : Gap r) (C : Gap c) : Prop :=
  ∀ p, (p ∉ S ∧ door R C p) ∨ ∃ q, rankAdj R C p q ∧ (q ∈ S ↔ p ∈ S)

private instance {r c : ℕ} (S : Grid r c) (R : Gap r) (C : Gap c) : Decidable (Valid S R C) := by
  unfold Valid rankAdj touch door
  infer_instance

private def embedWeight (n r b : ℕ) : ℕ :=
  if b = 0 then (if n = r then 1 else 0)
  else if r + b ≤ n then (n - r - 1).choose (b - 1) else 0

private def point {n r : ℕ} (e : Fin r ↪o Fin n) (j : ℕ) : ℕ :=
  if h : j < r then (e ⟨j, h⟩).val else n

private def previous {n r : ℕ} (e : Fin r ↪o Fin n) : ℕ → ℕ
  | 0 => 0
  | j + 1 => point e j + 1

private def gapLength {n r : ℕ} (e : Fin r ↪o Fin n) (j : Fin (r + 1)) : ℕ :=
  point e j - previous e j

private def gapMask {n r : ℕ} (e : Fin r ↪o Fin n) : Gap r :=
  univ.filter (fun j => 0 < gapLength e j)

private theorem mem_gapMask {n r} (e : Fin r ↪o Fin n) (j : Fin (r + 1)) :
    j ∈ gapMask e ↔ previous e j < point e j := by
  simp [gapMask, gapLength]

private theorem point_lt_next {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j < r) :
    point e j < point e (j + 1) := by
  simp only [point, dif_pos h]
  split <;> rename_i hj
  · exact e.strictMono (show (⟨j, h⟩ : Fin r) < ⟨j + 1, hj⟩ by exact Nat.lt_succ_self _)
  · exact (e ⟨j, h⟩).isLt

private def extGap {r : ℕ} (g : Fin (r + 1) → ℕ) (j : ℕ) : ℕ :=
  if h : j ≤ r then g ⟨j, by omega⟩ else 0

private def pos {r : ℕ} (g : Fin (r + 1) → ℕ) (j : ℕ) : ℕ :=
  j + ∑ i ∈ range (j + 1), extGap g i

private theorem pos_succ {r : ℕ} (g : Fin (r + 1) → ℕ) (j : ℕ) :
    pos g (j + 1) = pos g j + 1 + extGap g (j + 1) := by
  simp only [pos, sum_range_succ _ (j + 1)]; omega

private theorem pos_strict {r : ℕ} (g : Fin (r + 1) → ℕ) : StrictMono (pos g) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [pos_succ]; omega

private theorem pos_last {r : ℕ} (g : Fin (r + 1) → ℕ) : pos g r = r + ∑ i, g i := by
  unfold pos
  rw [← Fin.sum_univ_eq_sum_range (extGap g) (r + 1)]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [extGap, Nat.le_of_lt_succ i.isLt]

private theorem pos_read {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j ≤ r) :
    pos (gapLength e) j = point e j := by
  induction j with
  | zero => simp [pos, extGap, gapLength, previous]
  | succ j ih =>
    rw [pos_succ, ih (by omega)]
    have hh := point_lt_next e j (by omega)
    simp only [extGap, dif_pos h, gapLength, previous]
    omega

private def GapVector (n r : ℕ) := {g : Fin (r + 1) → ℕ // r + ∑ i, g i = n}

private def writeGaps {n r} (g : GapVector n r) : Fin r ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun j : Fin r => ⟨pos g.val j, by
    have h := pos_strict g.val j.isLt
    rw [pos_last, g.prop] at h
    exact h⟩) (fun _ _ h => pos_strict g.val h)

private theorem point_write {n r} (g : GapVector n r) (j : ℕ) (h : j ≤ r) :
    point (writeGaps g) j = pos g.val j := by
  by_cases hh : j < r
  · simp [point, hh, writeGaps, OrderEmbedding.ofStrictMono]
  · have hj : j = r := by omega
    subst j
    simp [point, pos_last, g.prop]

private def coordEquiv (n r : ℕ) : (Fin r ↪o Fin n) ≃ GapVector n r where
  toFun e := ⟨gapLength e, by
    have h := pos_read e r le_rfl
    simpa [pos_last, point] using h⟩
  invFun := writeGaps
  left_inv e := by
    ext i
    change pos (gapLength e) i.val = (e i).val
    simpa [point, i.isLt] using pos_read e i.val (Nat.le_of_lt i.isLt)
  right_inv g := by
    apply Subtype.ext
    funext i
    change gapLength (writeGaps g) i = g.val i
    obtain ⟨j, hj⟩ := i
    have hjr := Nat.le_of_lt_succ hj
    unfold gapLength
    change point (writeGaps g) j - previous (writeGaps g) j = _
    rw [point_write g j hjr]
    cases j with
    | zero => simp [pos, previous, extGap]
    | succ k =>
      rw [pos_succ]; simp only [previous, point_write g k (by omega)]
      simp [extGap, hjr]

private def Fixed (n r : ℕ) (s : Gap r) :=
  {g : GapVector n r // ∀ i, i ∈ s ↔ 0 < g.val i}

private def restrictCoord (n r : ℕ) (s : Gap r) :
    {e : Fin r ↪o Fin n // gapMask e = s} ≃ Fixed n r s :=
  (coordEquiv n r).subtypeEquiv <| by
    intro e
    change gapMask e = s ↔ ∀ i, i ∈ s ↔ 0 < gapLength e i
    constructor
    · rintro rfl i; simp [gapMask]
    · intro h; ext i; simpa [gapMask] using (h i).symm

private def expand {r : ℕ} (s : Gap r) (f : s → ℕ) (i : Fin (r + 1)) :=
  if h : i ∈ s then f ⟨i, h⟩ + 1 else 0

private theorem sum_expand {r : ℕ} (s : Gap r) (f : s → ℕ) :
    ∑ i, expand s f i = (∑ i, f i) + s.card := by
  unfold expand
  rw [← sum_attach_eq_sum_dite s (fun i => f i + 1)]
  simp [sum_add_distrib]

private def extra {n r} {s : Gap r} (g : Fixed n r s) (i : s) : ℕ := g.val.val i - 1

private theorem expand_extra {n r} {s : Gap r} (g : Fixed n r s) :
    expand s (extra g) = g.val.val := by
  funext i
  by_cases h : i ∈ s
  · have hp := (g.prop i).mp h
    simp [expand, extra, h]; omega
  · have hp := (g.prop i).not.mp h
    simp [expand, h]; omega

private theorem total_eq {n r} {s : Gap r} (g : Fixed n r s) :
    n = r + (∑ i, extra g i) + s.card := by
  have h := g.val.prop
  rw [← expand_extra g, sum_expand] at h
  omega

private def extraEquiv {n r} (s : Gap r) (hn : r + s.card ≤ n) :
    Fixed n r s ≃ {f : s → ℕ // ∑ i, f i = n - r - s.card} where
  toFun g := ⟨extra g, by have h := total_eq g; omega⟩
  invFun f := ⟨⟨expand s f.val, by rw [sum_expand, f.prop]; omega⟩, by
    intro i; by_cases h : i ∈ s <;> simp [expand, h]⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact expand_extra g
  right_inv f := by
    apply Subtype.ext
    funext i
    simp [extra, expand, i.prop]

private theorem count_gapMask (n r : ℕ) (s : Gap r) :
    Nat.card {e : Fin r ↪o Fin n // gapMask e = s} = embedWeight n r s.card := by
  classical
  rw [Nat.card_congr (restrictCoord n r s)]
  by_cases hn : r + s.card ≤ n
  · let e := (extraEquiv s hn).trans (Sym.equivNatSumOfFintype s (n - r - s.card)).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]
    simp only [Fintype.card_coe]
    unfold embedWeight
    by_cases hb : s.card = 0
    · simp only [hb, zero_add, Nat.sub_zero, ↓reduceIte]
      by_cases he : n = r
      · simp [he]
      · rw [if_neg he, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [if_neg hb, if_pos hn]
      have h := Nat.choose_symm (n := s.card + (n - r - s.card) - 1) (k := n - r - s.card) (by omega)
      rw [← h]; congr 1 <;> omega
  · have : IsEmpty (Fixed n r s) := ⟨fun g => by have h := total_eq g; omega⟩
    simp only [Nat.card_of_isEmpty, embedWeight, if_neg hn]
    split_ifs <;> omega

private theorem point_index {n r} (e : Fin r ↪o Fin n) (i : Fin r) : point e i = (e i).val := by
  simp [point, i.isLt]

private theorem no_point_in_gap {n r} (e : Fin r ↪o Fin n) (j : Fin (r + 1)) (v : Fin n)
    (hlo : previous e j ≤ v.val) (hhi : v.val < point e j) : v ∉ Set.range e := by
  rintro ⟨u, rfl⟩
  by_cases h : j.val ≤ u.val
  · have hj : j.val < r := lt_of_le_of_lt h u.isLt
    have hh := e.monotone (show (⟨j.val, hj⟩ : Fin r) ≤ u from h)
    simp only [point, dif_pos hj] at hhi
    exact (not_lt_of_ge hh) hhi
  · obtain ⟨j, hj⟩ := j
    cases j with
    | zero => simp at h
    | succ j =>
      change ¬ j + 1 ≤ u.val at h
      have hjr : j < r := by omega
      have hh := e.monotone (show u ≤ (⟨j, hjr⟩ : Fin r) from by change u.val ≤ j; omega)
      change point e j + 1 ≤ (e u).val at hlo
      simp only [point, dif_pos hjr] at hlo
      exact (not_lt_of_ge hh) hlo

private theorem left_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    i.castSucc ∈ gapMask e ↔ ∃ v : Fin n, v ∉ Set.range e ∧ v.val + 1 = (e i).val := by
  rw [mem_gapMask]
  change previous e i.val < point e i.val ↔ _
  rw [point_index]
  constructor
  · intro h
    let v : Fin n := ⟨(e i).val - 1, by have := (e i).isLt; omega⟩
    have hv : v.val + 1 = (e i).val := by dsimp [v]; omega
    refine ⟨v, no_point_in_gap e i.castSucc v ?_ ?_, hv⟩
    · change previous e i.val ≤ v.val; omega
    · change v.val < point e i.val; rw [point_index]; omega
  · rintro ⟨v, hn, hv⟩
    obtain ⟨k, hk⟩ := i
    cases k with
    | zero => change 0 < _; omega
    | succ k =>
      have hkr : k < r := by omega
      let l : Fin r := ⟨k, hkr⟩
      have hlt : (e l).val < (e ⟨k + 1, hk⟩).val := e.strictMono (Nat.lt_succ_self k)
      change point e k + 1 < _
      rw [point, dif_pos hkr]
      by_contra! he
      apply hn
      exact ⟨l, Fin.ext (by change (e l).val + 1 ≥ (e ⟨k + 1, hk⟩).val at he; omega)⟩

private theorem right_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    i.succ ∈ gapMask e ↔ ∃ v : Fin n, v ∉ Set.range e ∧ (e i).val + 1 = v.val := by
  rw [mem_gapMask]
  change point e i.val + 1 < point e (i.val + 1) ↔ _
  rw [point_index]
  constructor
  · intro h
    have hb : point e (i.val + 1) ≤ n := by
      unfold point; split <;> first | exact Nat.le_of_lt (Fin.isLt _) | exact le_rfl
    let v : Fin n := ⟨(e i).val + 1, by omega⟩
    exact ⟨v, no_point_in_gap e i.succ v (by change point e i.val + 1 ≤ _; rw [point_index]) h, rfl⟩
  · rintro ⟨v, hn, hv⟩
    have hh := point_lt_next e i.val i.isLt
    rw [point_index] at hh
    by_contra! he
    have heq : point e (i.val + 1) = v.val := by omega
    by_cases hs : i.val + 1 < r
    · exact hn ⟨⟨i.val + 1, hs⟩, Fin.ext (by simpa [point, hs] using heq)⟩
    · simp [point, hs] at heq; have := v.isLt; omega

private theorem gap_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    (i.castSucc ∈ gapMask e ∨ i.succ ∈ gapMask e) ↔
      ∃ k : Fin n, k ∉ Set.range e ∧ ((e i).val + 1 = k.val ∨ k.val + 1 = (e i).val) := by
  rw [left_door, right_door]; grind

private theorem forward_touch {n r} (e : Fin r ↪o Fin n) (i j : Fin r) :
    (i.val + 1 = j.val ∧ j.castSucc ∉ gapMask e) ↔ (e i).val + 1 = (e j).val := by
  rw [mem_gapMask]
  change (i.val + 1 = j.val ∧ ¬ previous e j.val < point e j.val) ↔ _
  rw [point_index]
  constructor
  · rintro ⟨h, hg⟩
    rw [← h] at hg
    change ¬ point e i.val + 1 < (e j).val at hg
    rw [point_index] at hg
    have hh : (e i).val < (e j).val :=
      e.strictMono (show i < j from by change i.val < j.val; omega)
    omega
  · intro h
    have hij : i < j :=
      e.lt_iff_lt.mp (show e i < e j by change (e i).val < (e j).val; omega)
    have hval : i.val < j.val := hij
    have hrank : i.val + 1 = j.val := by
      by_contra! hg
      let u : Fin r := ⟨i.val + 1, by have := j.isLt; omega⟩
      have ha : (e i).val < (e u).val := e.strictMono (Nat.lt_succ_self _)
      have hb : (e u).val < (e j).val :=
        e.strictMono (show u < j from by change i.val + 1 < j.val; omega)
      omega
    refine ⟨hrank, ?_⟩
    rw [← hrank]; change ¬ point e i.val + 1 < (e j).val; rw [point_index]; omega

private theorem gap_touch {n r} (e : Fin r ↪o Fin n) (i j : Fin r) :
    touch (gapMask e) i j ↔ (e i).val + 1 = (e j).val ∨ (e j).val + 1 = (e i).val := by
  simp only [touch, forward_touch]

private def drawGrid {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) : Grid n n :=
  S.image fun p => (er p.1, ec p.2)

private theorem draw_inj {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n) :
    Function.Injective (fun p : Fin r × Fin c => (er p.1, ec p.2)) :=
  fun _ _ h => Prod.ext (er.injective (congrArg Prod.fst h)) (ec.injective (congrArg Prod.snd h))

private theorem draw_card {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) : (drawGrid er ec S).card = S.card :=
  card_image_of_injective _ (draw_inj er ec)

private def SingleEnds {r m} (e : Fin (r + 2) ↪o Fin (m + 2)) : Prop :=
  e 0 = 0 ∧ e (Fin.last (r + 1)) = Fin.last (m + 1)

private def SingleBoundary {r : ℕ} (g : Gap r) : Prop :=
  (0 : Fin (r + 1)) ∉ g ∧ Fin.last r ∉ g

private theorem single_ends_gap {r m} (e : Fin (r + 2) ↪o Fin (m + 2)) :
    SingleBoundary (gapMask e) ↔ SingleEnds e := by
  have hi : 0 < r + 2 := by omega
  have hfirst : point e 0 = (e 0).val := by simp [point, hi]
  have hlast : point e (r + 1) = (e (Fin.last (r + 1))).val := by
    simp only [point, dif_pos (by omega : r + 1 < r + 2)]; rfl
  have hprevious : previous e (r + 2) = (e (Fin.last (r + 1))).val + 1 := by
    simp only [previous, hlast]
  change (¬ (0 : Fin (r + 2 + 1)) ∈ gapMask e) ∧ (¬ Fin.last (r + 2) ∈ gapMask e) ↔ _
  simp only [mem_gapMask, Fin.val_zero, Fin.val_last, hfirst, hprevious]
  have hend : point e (r + 2) = m + 2 := by simp only [point, dif_neg (Nat.lt_irrefl _)]
  rw [hend]
  change (¬ 0 < (e 0).val) ∧ (¬ (e (Fin.last (r + 1))).val + 1 < m + 2) ↔ SingleEnds e
  simp only [SingleEnds, Fin.ext_iff, Fin.val_last, Fin.val_zero]
  omega

private def atRank {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p : Fin r × Fin c) := (er p.1, ec p.2)

private theorem atRank_mem {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) (p : Fin r × Fin c) : atRank er ec p ∈ drawGrid er ec S ↔ p ∈ S := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := mem_image.mp h
    have h1 := er.injective (congrArg Prod.fst he)
    have h2 := ec.injective (congrArg Prod.snd he)
    exact (Prod.ext h1 h2 : q = p) ▸ hq
  · exact fun h => mem_image.mpr ⟨_, h, rfl⟩

private theorem atRank_adj {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p q : Fin r × Fin c) :
    Adj (atRank er ec p) (atRank er ec q) ↔ rankAdj (gapMask er) (gapMask ec) p q := by
  simp only [Adj, atRank, rankAdj, gap_touch, er.injective.eq_iff, ec.injective.eq_iff]

private theorem outside_empty {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) (q : Fin n × Fin n)
    (hout : q.1 ∉ Set.range er ∨ q.2 ∉ Set.range ec) : q ∉ drawGrid er ec S := by
  rintro h
  obtain ⟨p, _, rfl⟩ := mem_image.mp h
  exact hout.elim (fun h => h ⟨p.1, rfl⟩) (fun h => h ⟨p.2, rfl⟩)

private theorem door_iff_outside {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p : Fin r × Fin c) :
    door (gapMask er) (gapMask ec) p ↔
      ∃ q : Fin n × Fin n, Adj (atRank er ec p) q ∧
        (q.1 ∉ Set.range er ∨ q.2 ∉ Set.range ec) := by
  have hh : door (gapMask er) (gapMask ec) p ↔
      (p.1.castSucc ∈ gapMask er ∨ p.1.succ ∈ gapMask er) ∨
        (p.2.castSucc ∈ gapMask ec ∨ p.2.succ ∈ gapMask ec) := by
    unfold door
    tauto
  rw [hh, gap_door, gap_door]
  constructor
  · rintro (⟨k, hk, hd⟩ | ⟨k, hk, hd⟩)
    · exact ⟨(k, ec p.2), Or.inr ⟨rfl, hd⟩, Or.inl hk⟩
    · exact ⟨(er p.1, k), Or.inl ⟨rfl, hd⟩, Or.inr hk⟩
  · rintro ⟨⟨u, v⟩, ha, hout⟩
    change ((er p.1 = u ∧ _) ∨ (ec p.2 = v ∧ _)) at ha
    rcases ha with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · exact Or.inr ⟨v, hout.resolve_left (fun h => h ⟨_, rfl⟩), hd⟩
    · exact Or.inl ⟨u, hout.resolve_right (fun h => h ⟨_, rfl⟩), hd⟩

private theorem next_coordinate {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    ∃ y : Fin n, x.val + 1 = y.val ∨ y.val + 1 = x.val := by
  by_cases h : x.val + 1 < n
  · exact ⟨⟨_, h⟩, Or.inl rfl⟩
  · exact ⟨⟨x.val - 1, by omega⟩, Or.inr (by simp; omega)⟩

private theorem draw_valid_iff {n r c : ℕ} (hn : 2 ≤ n) (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) :
    compressedGoodNeighbours (drawGrid er ec S) ↔ Valid S (gapMask er) (gapMask ec) := by
  constructor
  · intro h p
    obtain ⟨q, had, hm⟩ := h (atRank er ec p)
    by_cases hr : q.1 ∈ Set.range er
    · by_cases hc : q.2 ∈ Set.range ec
      · obtain ⟨i, hi⟩ := hr
        obtain ⟨j, hj⟩ := hc
        have hq : atRank er ec (i, j) = q := Prod.ext hi hj
        rw [← hq] at had hm
        exact Or.inr ⟨(i, j), (atRank_adj er ec _ _).mp had,
          by simpa only [atRank_mem] using hm⟩
      · have hout := Or.inr (a := q.1 ∉ Set.range er) hc
        exact Or.inl ⟨fun hp => outside_empty er ec S q hout
          (hm.mpr ((atRank_mem er ec S p).mpr hp)),
          (door_iff_outside er ec p).mpr ⟨q, had, hout⟩⟩
    · have hout := Or.inl (b := q.2 ∉ Set.range ec) hr
      exact Or.inl ⟨fun hp => outside_empty er ec S q hout
        (hm.mpr ((atRank_mem er ec S p).mpr hp)),
        (door_iff_outside er ec p).mpr ⟨q, had, hout⟩⟩
  · intro hv ⟨x, y⟩
    by_cases hx : x ∈ Set.range er
    · by_cases hy : y ∈ Set.range ec
      · obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        change ∃ q, Adj (atRank er ec (i, j)) q ∧ (_ ↔ atRank er ec (i, j) ∈ _)
        rcases hv (i, j) with ⟨hp, hd⟩ | ⟨q, hq, hm⟩
        · obtain ⟨q, hq, hout⟩ := (door_iff_outside er ec _).mp hd
          exact ⟨q, hq, by simp [outside_empty er ec S q hout, atRank_mem, hp]⟩
        · exact ⟨atRank er ec q, (atRank_adj er ec _ _).mpr hq,
            by simpa only [atRank_mem] using hm⟩
      · obtain ⟨z, hz⟩ := next_coordinate hn x
        exact ⟨(z, y), Or.inr ⟨rfl, hz⟩, by
          simp [outside_empty er ec S (z, y) (Or.inr hy),
            outside_empty er ec S (x, y) (Or.inr hy)]⟩
    · obtain ⟨z, hz⟩ := next_coordinate hn y
      exact ⟨(x, z), Or.inl ⟨rfl, hz⟩, by
        simp [outside_empty er ec S (x, z) (Or.inl hx),
          outside_empty er ec S (x, y) (Or.inl hx)]⟩

private noncomputable instance embFintype (r n : ℕ) : Fintype (Fin r ↪o Fin n) :=
  Fintype.ofInjective (fun e : Fin r ↪o Fin n => (e : Fin r → Fin n)) DFunLike.coe_injective

private theorem gap_sum {n r : ℕ} (f : Gap r → ℕ) :
    (∑ e : Fin r ↪o Fin n, f (gapMask e)) =
      ∑ g : Gap r, embedWeight n r g.card * f g := by
  classical
  let g := @gapMask n r
  calc
    _ = ∑ z : (s : Gap r) × {e : Fin r ↪o Fin n // g e = s}, f (g z.2.val) :=
      ((Equiv.sigmaFiberEquiv g).sum_comp (fun e => f (g e))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro s _
      have hs (x : {e : Fin r ↪o Fin n // g e = s}) : g x.val = s := x.property
      simp_rw [hs]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, count_gapMask]
      rfl

private theorem subtype_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) : (∑ x : {x // P x}, f x.val) = ∑ x, if P x then f x else 0 := by
  rw [← sum_subtype (univ.filter P) (by simp) f, sum_filter]

/-! Six boundary positions: three at the front (0, 1, 2) and three at the back (r+3, r+4, r+5). -/

private def b2 (r : ℕ) : Fin (r + 6) := ⟨2, by omega⟩
private def e3 (r : ℕ) : Fin (r + 6) := ⟨r + 3, by omega⟩
private def e4 (r : ℕ) : Fin (r + 6) := ⟨r + 4, by omega⟩
private def e5 (r : ℕ) : Fin (r + 6) := Fin.last (r + 5)

private def compressedMarked {m} (s : Finset (Fin (m + 6))) : Finset (Fin (m + 6)) :=
  insert 0 (insert 1 (insert (b2 m) (insert (e3 m) (insert (e4 m) (insert (e5 m) s)))))

private def Ends {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) : Prop :=
  e 0 = 0 ∧ e 1 = 1 ∧ e (b2 r) = b2 m ∧ e (e3 r) = e3 m ∧ e (e4 r) = e4 m ∧ e (e5 r) = e5 m

private instance {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) : Decidable (Ends e) := by
  unfold Ends; infer_instance

private def BoundaryGap {r : ℕ} (g : Gap (r + 6)) : Prop :=
  SingleBoundary g ∧ (1 : Fin (r + 7)) ∉ g ∧ (b2 r).castSucc ∉ g ∧
    (e4 r).castSucc ∉ g ∧ (e5 r).castSucc ∉ g

private instance {r} (g : Gap (r + 6)) : Decidable (BoundaryGap g) := by
  unfold BoundaryGap SingleBoundary; infer_instance

private theorem ends_gap {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) :
    BoundaryGap (gapMask e) ↔ Ends e := by
  have hc (i j : Fin (r + 6)) (hj : i.val + 1 = j.val) :
      j.castSucc ∉ gapMask e ↔ (e i).val + 1 = (e j).val := by
    have h := gap_touch e i j
    have he : (e i).val < (e j).val :=
      e.strictMono (show i < j from by change i.val < j.val; omega)
    unfold touch at h
    grind
  have l1 := hc 0 1 (by simp)
  have l2 := hc 1 (b2 r) (by simp [b2])
  have h1 := hc (e3 r) (e4 r) (by simp [e3, e4])
  have h2 := hc (e4 r) (e5 r) (by simp [e4, e5])
  have hb := @single_ends_gap (r + 4) (m + 4) e
  change SingleBoundary (gapMask e) ↔ e 0 = 0 ∧ e (e5 r) = e5 m at hb
  change (1 : Fin (r + 7)) ∉ gapMask e ↔ (e 0).val + 1 = (e 1).val at l1
  simp only [BoundaryGap, Ends, hb, l1, l2, h1, h2, Fin.ext_iff]
  simp only [b2, e3, e4, e5, Fin.val_zero, Fin.val_one, Fin.val_last]
  omega

private theorem ends_of_image {r m} (e : Fin (r + 6) ↪o Fin (m + 6))
    (s : Finset (Fin (m + 6))) (hr : univ.image e = compressedMarked s) : Ends e := by
  have ex (i : Fin (m + 6)) (hi : i ∈ compressedMarked s) : ∃ j, e j = i := by
    simpa [← hr] using hi
  obtain ⟨i0, hi0⟩ := ex 0 (by simp [compressedMarked])
  obtain ⟨i1, hi1⟩ := ex 1 (by simp [compressedMarked])
  obtain ⟨i2, hi2⟩ := ex (b2 m) (by simp [compressedMarked])
  obtain ⟨u3, hu3⟩ := ex (e3 m) (by simp [compressedMarked])
  obtain ⟨u4, hu4⟩ := ex (e4 m) (by simp [compressedMarked])
  obtain ⟨u5, hu5⟩ := ex (e5 m) (by simp [compressedMarked])
  have h0 : e 0 = 0 := le_antisymm (hi0 ▸ e.monotone (Fin.zero_le i0)) (Fin.zero_le _)
  have h5 : e (e5 r) = e5 m := le_antisymm (Fin.le_last _) (hu5 ▸ e.monotone (Fin.le_last u5))
  have lt01 : (e 0).val < (e 1).val :=
    e.strictMono (show (0 : Fin (r + 6)) < 1 from by change (0 : Fin (r + 6)).val < (1 : Fin (r + 6)).val; simp)
  have lt12 : (e 1).val < (e (b2 r)).val :=
    e.strictMono (show (1 : Fin (r + 6)) < b2 r from by change (1 : Fin (r + 6)).val < 2; simp)
  have lt34 : (e (e3 r)).val < (e (e4 r)).val :=
    e.strictMono (show e3 r < e4 r from by change r + 3 < r + 4; omega)
  have lt45 : (e (e4 r)).val < (e (e5 r)).val :=
    e.strictMono (show e4 r < e5 r from by change r + 4 < r + 5; omega)
  have hi1_pos : 1 ≤ i1.val := by
    by_contra! H
    have J : i1 = 0 := Fin.ext (by change i1.val = 0; omega)
    rw [J, h0] at hi1
    have := congrArg Fin.val hi1
    simp at this
  have h1_le : (e 1).val ≤ 1 := by
    have h := e.monotone (show (1 : Fin (r + 6)) ≤ i1 from by change 1 ≤ i1.val; omega)
    rw [hi1] at h; exact h
  have h1 : e 1 = 1 := Fin.ext (by simp [h0] at lt01; change (e 1).val = 1; omega)
  have hi2_ge : 2 ≤ i2.val := by
    by_contra! H
    have hle : i2 ≤ 1 := by change i2.val ≤ 1; omega
    have hm := e.monotone hle
    rw [hi2, h1] at hm
    change (b2 m).val ≤ (1 : Fin (m + 6)).val at hm
    simp [b2] at hm
  have h2_le : (e (b2 r)).val ≤ 2 := by
    have h := e.monotone (show b2 r ≤ i2 from by change 2 ≤ i2.val; omega)
    rw [hi2] at h; exact h
  have h2 : e (b2 r) = b2 m := Fin.ext (by
    simp [h1] at lt12; change (e (b2 r)).val = 2; omega)
  have hu4_le : u4 ≤ e4 r := by
    by_contra! H
    have eq : u4 = e5 r := Fin.ext (by
      have := u4.isLt; change r + 4 < u4.val at H; change u4.val = r + 5; omega)
    rw [eq, h5] at hu4
    have := congrArg Fin.val hu4
    change m + 5 = m + 4 at this
    omega
  have h4_ge := e.monotone hu4_le
  rw [hu4] at h4_ge
  have h4 : e (e4 r) = e4 m := Fin.ext (by
    change m + 4 ≤ (e (e4 r)).val at h4_ge
    rw [h5] at lt45
    change (e (e4 r)).val < m + 5 at lt45
    change (e (e4 r)).val = m + 4
    omega)
  have hu3_le : u3 ≤ e3 r := by
    by_contra! H
    have hge : e4 r ≤ u3 := by change r + 4 ≤ u3.val; change r + 3 < u3.val at H; omega
    have hm := e.monotone hge
    rw [h4, hu3] at hm
    change m + 4 ≤ m + 3 at hm
    omega
  have h3_ge := e.monotone hu3_le
  rw [hu3] at h3_ge
  have h3 : e (e3 r) = e3 m := Fin.ext (by
    change m + 3 ≤ (e (e3 r)).val at h3_ge
    rw [h4] at lt34
    change (e (e3 r)).val < m + 4 at lt34
    change (e (e3 r)).val = m + 3
    omega)
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private def keep {n : ℕ} (s : Fin 4) (i : Fin n) : Prop :=
  s.val ≤ i.val ∧ i.val + (3 - s.val) < n

private instance {n} (s : Fin 4) (i : Fin n) : Decidable (keep s i) := by
  unfold keep; infer_instance

private theorem keep_image {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) (he : Ends e)
    (s : Fin 4) (i : Fin (r + 6)) : keep s (e i) ↔ keep s i := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := he
  have H (t : Fin (r + 6)) : e i = e t ↔ i = t := e.injective.eq_iff
  have h0 := H 0; have h1 := H 1; have h2 := H (b2 r)
  have h3 := H (e3 r); have h4 := H (e4 r); have h5 := H (e5 r)
  rw [a0] at h0; rw [a1] at h1; rw [a2] at h2
  rw [a3] at h3; rw [a4] at h4; rw [a5] at h5
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, b2, e3, e4, e5, Fin.val_last] at h0 h1 h2 h3 h4 h5
  have := (e i).isLt; have := i.isLt
  fin_cases s <;> unfold keep <;> simp <;> omega

private def ir (n : ℕ) (s : Finset (Fin n)) := s.filter (fun i => 3 ≤ i.val ∧ i.val + 3 < n)
private def interiorIndex {r : ℕ} (i : Fin (r + 6)) : Prop := 3 ≤ i.val ∧ i.val + 3 < r + 6

private def FullInterior {r c : ℕ} (S : Grid (r + 6) (c + 6)) : Prop :=
  (∀ i, interiorIndex i → i ∈ S.image Prod.fst) ∧
  (∀ j, interiorIndex j → j ∈ S.image Prod.snd)

private def Blocks {r c : ℕ} (S : Grid r c) : Prop :=
  ∀ u v : Fin 4, (S.filter (fun p => keep u p.1 ∧ keep v p.2)).card = 4

private instance {r c} (S : Grid r c) : Decidable (Blocks S) := by unfold Blocks; infer_instance
private instance {r c} (S : Grid (r + 6) (c + 6)) : Decidable (FullInterior S) := by
  unfold FullInterior interiorIndex; infer_instance

private def Shapes (r c : ℕ) : Finset (Grid (r + 6) (c + 6)) :=
  univ.filter (fun S => FullInterior S ∧ Blocks S)

private def patternCount (n : ℕ) : ℕ :=
  ∑ r : Fin 9, ∑ c : Fin 9, if r.val + c.val ≤ 8 then
    ∑ S ∈ Shapes r c, ∑ R : Gap (r.val + 6), ∑ C : Gap (c.val + 6),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        embedWeight n (r.val + 6) R.card * embedWeight n (c.val + 6) C.card else 0
    else 0

private theorem full_iff_marked {r} (s : Finset (Fin (r + 6))) :
    (∀ i, interiorIndex i → i ∈ s) ↔ compressedMarked s = univ := by
  rw [eq_univ_iff_forall]
  simp only [compressedMarked, mem_insert, Fin.ext_iff, Fin.val_zero, Fin.val_one, b2,
    e3, e4, e5, Fin.val_last, interiorIndex]
  constructor
  · intro hr i
    have := i.isLt
    by_cases hi : 3 ≤ i.val ∧ i.val + 3 < r + 6
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr i hi))))))
    · omega
  · intro hr i hi
    specialize hr i
    grind

private theorem marked_size {m} (s : Finset (Fin (m + 6))) :
    (compressedMarked s).card = (ir (m + 6) s).card + 6 := by
  have h : compressedMarked s = compressedMarked (ir (m + 6) s) := by
    ext i
    simp only [compressedMarked, ir, mem_insert, mem_filter, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, b2, e3, e4, e5, Fin.val_last]
    have := i.isLt
    grind
  rw [h]
  simp [compressedMarked, ir, b2, e3, e4, e5, Fin.ext_iff]

private theorem marked_project {r m} (s : Finset (Fin (r + 6)))
    (e : Fin (r + 6) ↪o Fin (m + 6)) (he : Ends e) :
    compressedMarked (s.image e) = (compressedMarked s).image e := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := he
  simp [compressedMarked, a0, a1, a2, a3, a4, a5]

private theorem block_iff {n : ℕ} (hn : 6 ≤ n) (s : Grid n n) :
    Blocks s ↔ ∀ r ≤ 3, ∀ c ≤ 3, ((compressedWindow n r c) ∩ s).card = 4 := by
  have eq (u v : Fin 4) : s.filter (fun p => keep u p.1 ∧ keep v p.2) =
      compressedWindow n u.val v.val ∩ s := by
    ext p
    simp only [mem_filter, compressedWindow, mem_inter, mem_univ, true_and, keep]
    have := u.isLt; have := v.isLt
    grind
  constructor
  · intro hb r hr c hc
    exact (congrArg card (eq ⟨r, by omega⟩ ⟨c, by omega⟩)).symm.trans (hb _ _)
  · intro hb r c
    rw [eq]
    exact hb _ (by omega) _ (by omega)

private theorem ir_le {n : ℕ} (s : Grid n n) (f : compressedPoint n → Fin n) :
    (ir n (s.image f)).card ≤ (s.filter fun p => middle (f p)).card := by
  have eq : ir n (s.image f) = (s.filter (fun p => middle (f p))).image f := by
    ext i
    simp only [ir, mem_filter, mem_image, middle]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, b, c⟩
      exact ⟨p, mem_filter.mpr ⟨hp, b, by omega⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hp, b, c⟩ := mem_filter.mp hp
      exact ⟨⟨_, hp, rfl⟩, b, by omega⟩
  rw [eq]
  exact card_image_le

private theorem axes_bound {n : ℕ} (T : Grid n n) (hn : 6 ≤ n) (ht : Blocks T) :
    (ir n (T.image Prod.fst)).card + (ir n (T.image Prod.snd)).card ≤ 8 :=
  (Nat.add_le_add (ir_le T Prod.fst) (ir_le T Prod.snd)).trans
    (axis_weight hn ((block_iff hn T).mp ht))

private theorem marked_projects {r c m} (er : Fin (r + 6) ↪o Fin (m + 6))
    (ec : Fin (c + 6) ↪o Fin (m + 6)) (her : Ends er) (hec : Ends ec)
    (S : Grid (r + 6) (c + 6)) (h : FullInterior S) :
    compressedMarked ((drawGrid er ec S).image Prod.fst) = univ.image er ∧
    compressedMarked ((drawGrid er ec S).image Prod.snd) = univ.image ec := by
  have hr := (full_iff_marked _).mp h.1
  have hc := (full_iff_marked _).mp h.2
  constructor
  · rw [← hr, ← marked_project _ _ her]
    simp only [drawGrid, image_image, Function.comp_def]
  · rw [← hc, ← marked_project _ _ hec]
    simp only [drawGrid, image_image, Function.comp_def]

private theorem blocks_draw {r c m} (er : Fin (r + 6) ↪o Fin (m + 6))
    (ec : Fin (c + 6) ↪o Fin (m + 6)) (her : Ends er) (hec : Ends ec)
    (S : Grid (r + 6) (c + 6)) :
    Blocks (drawGrid er ec S) ↔ Blocks S := by
  have h (u v : Fin 4) :
      (drawGrid er ec S).filter (fun p => keep u p.1 ∧ keep v p.2) =
        drawGrid er ec (S.filter (fun p => keep u p.1 ∧ keep v p.2)) := by
    classical
    simp only [drawGrid, filter_image, keep_image er her, keep_image ec hec]
  unfold Blocks
  simp_rw [h, draw_card]

private abbrev EndEmb (r m : ℕ) := {e : Fin (r + 6) ↪o Fin (m + 6) // Ends e}

private abbrev Placement (m : ℕ) := (r : Fin 9) × (c : Fin 9) ×
  (_S : {S : Grid (r.val + 6) (c.val + 6) // S ∈ Shapes r c ∧ r.val + c.val ≤ 8}) ×
  (EndEmb r m × EndEmb c m)

private def placedGrid {m} (x : Placement m) : Grid (m + 6) (m + 6) :=
  drawGrid x.2.2.2.1.val x.2.2.2.2.val x.2.2.1.val

private theorem placed_blocks {m} (u : Placement m) : Blocks (placedGrid u) :=
  (blocks_draw _ _ u.2.2.2.1.property u.2.2.2.2.property _).mpr
    ((mem_filter.mp u.2.2.1.property.1).2.2)

private theorem placed_injective {m} : Function.Injective (@placedGrid m) := by
  rintro ⟨r, c, ⟨S, hS⟩, ⟨er, her⟩, ⟨ec, hec⟩⟩ ⟨r', c', ⟨T, hT⟩, ⟨fr, hfr⟩, ⟨fc, hfc⟩⟩ he
  change drawGrid er ec S = drawGrid fr fc T at he
  obtain ⟨hr, hc⟩ := marked_projects er ec her hec S (mem_filter.mp hS.1).2.1
  obtain ⟨hr', hc'⟩ := marked_projects fr fc hfr hfc T (mem_filter.mp hT.1).2.1
  rw [he, hr'] at hr
  rw [he, hc'] at hc
  have rr : r = r' := by
    apply Fin.ext
    have eq := congrArg card hr
    simp only [card_image_of_injective _ er.injective, card_image_of_injective _ fr.injective,
      card_univ, Fintype.card_fin] at eq
    omega
  have cc : c = c' := by
    apply Fin.ext
    have eq := congrArg card hc
    simp only [card_image_of_injective _ ec.injective, card_image_of_injective _ fc.injective,
      card_univ, Fintype.card_fin] at eq
    omega
  subst r'
  subst c'
  have uniqueMap {k : ℕ} (f g : Fin k ↪o Fin (m + 6))
      (hg : univ.image f = univ.image g) : f = g := by
    have hcard : (univ.image f).card = k := by simp [card_image_of_injective _ f.injective]
    apply (orderEmbOfFin_unique' hcard (f := f) (by simp)).trans
    symm
    apply orderEmbOfFin_unique' hcard
    rw [hg]
    simp
  obtain rfl := uniqueMap fr er hr
  obtain rfl := uniqueMap fc ec hc
  have st : S = T := Finset.image_injective (draw_inj fr fc) he
  subst T
  rfl

private theorem exists_placement {m : ℕ} (T : Grid (m + 6) (m + 6)) (ht : Blocks T) :
    ∃ u : Placement m, placedGrid u = T := by
  let rows := compressedMarked (T.image Prod.fst)
  let cols := compressedMarked (T.image Prod.snd)
  have hsum := axes_bound T (by omega) ht
  let r : Fin 9 := ⟨(ir (m + 6) (T.image Prod.fst)).card, by omega⟩
  let c : Fin 9 := ⟨(ir (m + 6) (T.image Prod.snd)).card, by omega⟩
  have hr : rows.card = r.val + 6 := marked_size _
  have hc : cols.card = c.val + 6 := marked_size _
  let er := rows.orderEmbOfFin hr
  let ec := cols.orderEmbOfFin hc
  have erange : univ.image er = rows := image_orderEmbOfFin_univ ..
  have ecrange : univ.image ec = cols := image_orderEmbOfFin_univ ..
  have her := ends_of_image er _ erange
  have hec := ends_of_image ec _ ecrange
  let S : Grid (r.val + 6) (c.val + 6) := univ.filter fun p => (er p.1, ec p.2) ∈ T
  have rang {a b : Fin (m + 6)} (h : (a, b) ∈ T) :
      (∃ i, er i = a) ∧ (∃ j, ec j = b) := by
    constructor
    · have ha : a ∈ rows := by
        simpa [rows, compressedMarked] using
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_image_of_mem Prod.fst h))))))
      simpa [← erange] using ha
    · have hb : b ∈ cols := by
        simpa [cols, compressedMarked] using
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_image_of_mem Prod.snd h))))))
      simpa [← ecrange] using hb
  have same : drawGrid er ec S = T := by
    ext ⟨a, b⟩
    constructor
    · rintro hp
      rcases mem_image.mp hp with ⟨⟨i, j⟩, h, he⟩
      rw [← he]
      exact (mem_filter.mp h).2
    · intro h
      obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := rang h
      exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have marked_mem {k} {e : Fin (k + 6) ↪o Fin (m + 6)} {Z : Finset (Fin (m + 6))}
      (he : Ends e) (i : Fin (k + 6)) (hi : interiorIndex i) (hs : e i ∈ compressedMarked Z) :
      e i ∈ Z := by
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := he
    rcases mem_insert.mp hs with h | hs
    · have e0 : i = 0 := e.injective (h.trans a0.symm)
      subst i; simp [interiorIndex] at hi
    rcases mem_insert.mp hs with h | hs
    · have e1 : i = 1 := e.injective (h.trans a1.symm)
      subst i; simp [interiorIndex] at hi
    rcases mem_insert.mp hs with h | hs
    · have e2 : i = b2 k := e.injective (h.trans a2.symm)
      subst i; simp [interiorIndex, b2] at hi
    rcases mem_insert.mp hs with h | hs
    · have e3' : i = e3 k := e.injective (h.trans a3.symm)
      subst i; simp [interiorIndex, e3] at hi
    rcases mem_insert.mp hs with h | hs
    · have e4' : i = e4 k := e.injective (h.trans a4.symm)
      subst i; simp [interiorIndex, e4] at hi
    rcases mem_insert.mp hs with h | hs
    · have e5' : i = e5 k := e.injective (h.trans a5.symm)
      subst i; simp [interiorIndex, e5] at hi
    exact hs
  have full : FullInterior S := by
    constructor
    · intro i hi
      have hrm : er i ∈ rows := erange ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨⟨a, b⟩, htab, ha⟩ := mem_image.mp (marked_mem her i hi hrm)
      change a = er i at ha
      subst a
      obtain ⟨_, ⟨j, rfl⟩⟩ := rang htab
      exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, htab⟩, rfl⟩
    · intro j hj
      have hcm : ec j ∈ cols := ecrange ▸ mem_image_of_mem _ (mem_univ j)
      obtain ⟨⟨a, b⟩, htab, hb⟩ := mem_image.mp (marked_mem hec j hj hcm)
      change b = ec j at hb
      subst b
      obtain ⟨⟨i, rfl⟩, _⟩ := rang htab
      exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, htab⟩, rfl⟩
  have hblock := (blocks_draw er ec her hec S).mp (same.symm ▸ ht)
  exact ⟨⟨r, c, ⟨S, by simpa [Shapes, full, hblock] using hsum⟩, ⟨er, her⟩, ⟨ec, hec⟩⟩, same⟩

private noncomputable def placementEquiv {m : ℕ} :
    Placement m ≃ {T : Grid (m + 6) (m + 6) // Blocks T} :=
  Equiv.ofBijective (fun u => ⟨placedGrid u, placed_blocks u⟩)
    ⟨fun _ _ he => placed_injective (congrArg Subtype.val he), fun ⟨T, hT⟩ => by
      obtain ⟨u, hu⟩ := exists_placement T hT
      exact ⟨u, Subtype.ext hu⟩⟩

private theorem end_sum {m r} (f : Gap (r + 6) → ℕ) :
    (∑ e : EndEmb r m, f (gapMask e.val)) =
      ∑ g : Gap (r + 6), embedWeight (m + 6) (r + 6) g.card * (if BoundaryGap g then f g else 0) := by
  classical
  change (∑ e : {e : Fin (r + 6) ↪o Fin (m + 6) // Ends e}, f (gapMask e.val)) = _
  rw [subtype_sum Ends (fun e => f (gapMask e))]
  simpa only [ends_gap] using
    gap_sum (n := m + 6) (r := r + 6) (fun g => if BoundaryGap g then f g else 0)

private theorem end_count {r c m} (S : Grid (r + 6) (c + 6)) :
    (∑ er : EndEmb r m, ∑ ec : EndEmb c m,
      if Valid S (gapMask er.val) (gapMask ec.val) then 1 else 0) =
    ∑ R : Gap (r + 6), ∑ C : Gap (c + 6),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        embedWeight (m + 6) (r + 6) R.card * embedWeight (m + 6) (c + 6) C.card else 0 := by
  classical
  rw [end_sum (m := m) (r := r) (fun R => ∑ ec : EndEmb c m,
      if Valid S R (gapMask ec.val) then 1 else 0)]
  apply sum_congr rfl
  intro R _
  by_cases hr : BoundaryGap R
  · simp only [hr, if_true, true_and]
    rw [end_sum (m := m) (r := c) (fun C => if Valid S R C then 1 else 0), mul_sum]
    apply sum_congr rfl
    intro C _
    by_cases hc : BoundaryGap C <;> by_cases hv : Valid S R C <;> simp [hc, hv]
  · simp [hr]

set_option maxHeartbeats 1500000 in
private theorem a_eq_patternCount (n : ℕ) (hn : 6 ≤ n) : a n = patternCount n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  let ind (T : Grid (m + 6) (m + 6)) : ℕ := if compressedGoodNeighbours T then 1 else 0
  calc
    _ = ∑ T : {T : Grid (m + 6) (m + 6) // Blocks T}, ind T.val := by
      have localCount : a (m + 6) =
          Nat.card {s : Finset (compressedPoint (m + 6)) // compressedValidMask s} :=
        SquareWindows.source_binary_count (by omega)
      rw [localCount, Nat.card_eq_fintype_card,
        Fintype.card_subtype (compressedValidMask (n := m + 6)), subtype_sum, card_filter]
      apply sum_congr rfl
      intro T _
      have bor : compressedValidMask T ↔ Blocks T ∧ compressedGoodNeighbours T :=
        and_congr_left fun _ => (block_iff hn T).symm
      by_cases h : Blocks T <;> by_cases h' : compressedGoodNeighbours T <;> simp [ind, bor, h, h']
    _ = ∑ u : Placement m, ind (placedGrid u) :=
      ((placementEquiv (m := m)).sum_comp (fun T => ind T.val)).symm
    _ = patternCount (m + 6) := by
      unfold patternCount Placement
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro r _
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro c _
      rw [Fintype.sum_sigma]
      let count (S : Grid (r.val + 6) (c.val + 6)) :=
        ∑ R : Gap (r.val + 6), ∑ C : Gap (c.val + 6),
          if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
            embedWeight (m + 6) (r.val + 6) R.card * embedWeight (m + 6) (c.val + 6) C.card else 0
      calc
        _ = ∑ S : {S : Grid (r.val + 6) (c.val + 6) // S ∈ Shapes r c ∧ r.val + c.val ≤ 8},
              count S.val := by
          apply sum_congr rfl
          intro S _
          rw [Fintype.sum_prod_type]
          simpa only [count, ind, placedGrid, draw_valid_iff (show 2 ≤ m + 6 by omega)] using
            end_count (m := m) S.val
        _ = _ := by
          rw [subtype_sum]
          by_cases h : r.val + c.val ≤ 8
          · simp only [h, and_true, if_pos]
            exact Fintype.sum_extend_by_zero (Shapes r c) count
          · simp [h]

private noncomputable def basis (r b : ℕ) : ℚ[X] :=
  if b = 0 then 0 else C ((b - 1).factorial : ℚ)⁻¹ *
    (descPochhammer ℚ (b - 1)).comp (X - C (↑(r + 1) : ℚ))

private theorem basis_eval {n r b : ℕ} (hn : r < n) :
    (basis r b).eval (n : ℚ) = embedWeight n r b := by
  by_cases hb : b = 0
  · simp [basis, embedWeight, hb, hn.ne']
  have e : (n : ℚ) - (r + 1 : ℕ) = (↑(n - r - 1) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - r), Nat.cast_sub hn.le]; push_cast; ring
  have fac : ((b - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [basis, hb, if_false, eval_mul, eval_C, eval_comp, eval_sub, eval_X, e,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, inv_mul_cancel_left₀ fac]
  unfold embedWeight
  rw [if_neg hb]
  by_cases h : r + b ≤ n
  · rw [if_pos h]
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (by omega : n - r - 1 < b - 1)]

private theorem basis_deg (r b : ℕ) : (basis r b).natDegree ≤ b - 1 := by
  by_cases hb : b = 0
  · simp [basis, hb]
  rw [basis, if_neg hb]
  apply natDegree_mul_le.trans
  simp only [natDegree_C, zero_add]
  apply natDegree_comp_le.trans
  rw [descPochhammer_natDegree, natDegree_X_sub_C, mul_one]

private noncomputable def rankPolynomial : ℚ[X] :=
  ∑ r : Fin 9, ∑ c : Fin 9, if r.val + c.val ≤ 8 then
    ∑ S ∈ Shapes r c, ∑ R : Gap (r.val + 6), ∑ C : Gap (c.val + 6),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        basis (r.val + 6) R.card * basis (c.val + 6) C.card else 0
    else 0

private theorem cut_pos {r} {G : Gap (r + 6)} (hg : BoundaryGap G) (j : Fin (r + 7))
    (hj : j ∈ G) : 3 ≤ j.val ∧ j.val ≤ r + 3 := by
  obtain ⟨⟨hz, hl⟩, h1, h2, h4, h5⟩ := hg
  have a0 : j.val ≠ 0 := fun h => hz ((show j = 0 from Fin.ext h) ▸ hj)
  have a1 : j.val ≠ 1 := fun h => h1 ((show j = 1 from Fin.ext h) ▸ hj)
  have a2 : j.val ≠ 2 := fun h => h2 ((show j = (b2 r).castSucc from Fin.ext h) ▸ hj)
  have a4 : j.val ≠ r + 4 := fun h => h4 ((show j = (e4 r).castSucc from Fin.ext h) ▸ hj)
  have a5 : j.val ≠ r + 5 := fun h => h5 ((show j = (e5 r).castSucc from Fin.ext h) ▸ hj)
  have a6 : j.val ≠ r + 6 := fun h => hl ((show j = Fin.last (r + 6) from Fin.ext h) ▸ hj)
  have := j.isLt
  omega

private theorem touch_side {m} {G : Gap m} {i j : Fin m} (ht : touch G i j)
    (k : Fin (m + 1)) (hk : k ∈ G) : (k.val ≤ i.val ↔ k.val ≤ j.val) := by
  rcases ht with ⟨he, ha⟩ | ⟨he, ha⟩
  · have hn : k.val ≠ j.val := fun h => ha ((show k = j.castSucc from Fin.ext h) ▸ hk)
    omega
  · have hn : k.val ≠ i.val := fun h => ha ((show k = i.castSucc from Fin.ext h) ▸ hk)
    omega

private theorem gap_charge {α : Type*} [DecidableEq α] {r} (S : Finset α) (f : α → Fin (r + 6))
    (G : Gap (r + 6)) (hg : BoundaryGap G) (hs : ∀ i, interiorIndex i → i ∈ S.image f)
    (neighbor : ∀ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ k ∈ G, (k.val ≤ (f p).val ↔ k.val ≤ (f q).val)) :
    2 * (G.card - 1) ≤ (S.filter (fun p => 3 ≤ (f p).val ∧ (f p).val + 3 < r + 6)).card := by
  classical
  by_cases h0 : G.card = 0
  · simp [h0]
  have hh : G.card = (G.card - 1) + 1 := by omega
  let e := G.orderEmbOfFin hh
  have mem (i) : e i ∈ G := orderEmbOfFin_mem ..
  let band (i : Fin (G.card - 1)) := S.filter fun p =>
    (e i.castSucc).val ≤ (f p).val ∧ (f p).val < (e i.succ).val
  have valid (i : Fin (G.card - 1)) : 2 ≤ (band i).card := by
    have lt : (e i.castSucc).val < (e i.succ).val := e.strictMono Fin.castSucc_lt_succ
    have hl := cut_pos hg _ (mem i.castSucc)
    have hr := cut_pos hg _ (mem i.succ)
    let j : Fin (r + 6) := ⟨(e i.castSucc).val, by omega⟩
    have hi : interiorIndex j := by
      change 3 ≤ (e i.castSucc).val ∧ (e i.castSucc).val + 3 < r + 6; omega
    obtain ⟨p, hp, hf⟩ := mem_image.mp (hs j hi)
    have hpv : (f p).val = (e i.castSucc).val := congrArg Fin.val hf
    obtain ⟨q, hq, hn, hside⟩ := neighbor p hp
    have x := hside _ (mem i.castSucc)
    have y := hside _ (mem i.succ)
    have b1 : p ∈ band i := mem_filter.mpr ⟨hp, by omega⟩
    have b2 : q ∈ band i := mem_filter.mpr ⟨hq, by omega⟩
    have sub : {p, q} ⊆ band i := by simpa [insert_subset_iff] using And.intro b1 b2
    simpa [hn] using card_le_card sub
  have dis : (↑(univ : Finset (Fin (G.card - 1))) : Set (Fin (G.card - 1))).PairwiseDisjoint band := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    have x := (mem_filter.mp hp).2
    have y := (mem_filter.mp hq).2
    rcases lt_or_gt_of_ne hij with h | h
    · have : (e i.succ).val ≤ (e j.castSucc).val :=
        e.monotone (by simpa using h : i.succ ≤ j.castSucc)
      omega
    · have : (e j.succ).val ≤ (e i.castSucc).val :=
        e.monotone (by simpa using h : j.succ ≤ i.castSucc)
      omega
  have sub : univ.biUnion band ⊆ S.filter (fun p => 3 ≤ (f p).val ∧ (f p).val + 3 < r + 6) := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    obtain ⟨hm, x⟩ := mem_filter.mp hi
    have hl := cut_pos hg _ (mem i.castSucc)
    have hr := cut_pos hg _ (mem i.succ)
    exact mem_filter.mpr ⟨hm, by omega⟩
  calc
    2 * (G.card - 1) = ∑ _i : Fin (G.card - 1), 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin (G.card - 1), (band i).card := sum_le_sum fun i _ => valid i
    _ = (univ.biUnion band).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card sub

private theorem rect_charge {r c} (S : Grid (r + 6) (c + 6)) (hs : Blocks S) :
    (S.filter (fun p => 3 ≤ p.1.val ∧ p.1.val + 3 < r + 6)).card +
    (S.filter (fun p => 3 ≤ p.2.val ∧ p.2.val + 3 < c + 6)).card ≤ 8 := by
  have a := hs 0 0
  have b := hs 3 3
  rw [← (show _ + _ = 8 from (congrArg₂ Nat.add a b))]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  simp only [keep, Fin.isValue, Fin.val_zero, zero_le, true_and,
    Nat.sub_zero, show ((3 : Fin 4) : ℕ) = 3 by decide, Nat.sub_self, Nat.add_zero]
  have hr := p.1.isLt
  have hc := p.2.isLt
  split_ifs <;> omega

private theorem interior_gap_dimension {r c} (S : Grid (r + 6) (c + 6))
    (R : Gap (r + 6)) (C : Gap (c + 6))
    (hs : S ∈ Shapes r c) (hg : BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C) :
    (R.card - 1) + (C.card - 1) ≤ 4 := by
  obtain ⟨hfill, hblocks⟩ := (mem_filter.mp hs).2
  have hn (p) (hp : p ∈ S) : ∃ q ∈ S, q ≠ p ∧ rankAdj R C p q := by
    rcases hg.2.2 p with h | ⟨q, ha, hq⟩
    · exact False.elim (h.1 hp)
    · refine ⟨q, hq.mpr hp, ?_, ha⟩
      rintro rfl
      rcases ha with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
  have a := gap_charge S Prod.fst R hg.1 hfill.1 (by
    intro p hp
    obtain ⟨q, hq, hn, h⟩ := hn p hp
    refine ⟨q, hq, hn.symm, ?_⟩
    intro k hk
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · simp [h]
    · exact touch_side h k hk)
  have b := gap_charge S Prod.snd C hg.2.1 hfill.2 (by
    intro p hp
    obtain ⟨q, hq, hn, h⟩ := hn p hp
    refine ⟨q, hq, hn.symm, ?_⟩
    intro k hk
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact touch_side h k hk
    · simp [h])
  have z := rect_charge S hblocks
  omega

private theorem poly_quartic : rankPolynomial.natDegree ≤ 4 := by
  unfold rankPolynomial
  apply natDegree_sum_le_of_forall_le; intro r _
  apply natDegree_sum_le_of_forall_le; intro c _
  split <;> rename_i h
  · apply natDegree_sum_le_of_forall_le; intro S hS
    apply natDegree_sum_le_of_forall_le; intro R _
    apply natDegree_sum_le_of_forall_le; intro C _
    split <;> rename_i hrc
    · exact natDegree_mul_le.trans ((Nat.add_le_add (basis_deg _ _) (basis_deg _ _)).trans
        (interior_gap_dimension S R C hS hrc))
    · simp
  · simp

/-! Row-charge bounds, boundary row pairing, and optional cuts for r in {6, 7, 8}. -/

private theorem row_cell_bound {r c} (S : Grid (r + 6) (c + 6)) (hs : Blocks S) (u : Fin 4) :
    (S.filter (fun p => keep u p.1)).card ≤ 8 := by
  have e := congrArg₂ (fun x y : ℕ => x + y) (hs u 0) (hs u 3)
  rw [← (show _ = 8 from e)]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hv := p.2.isLt
  by_cases x : keep u p.1 <;> by_cases y : keep 0 p.2 <;> by_cases z : keep 3 p.2 <;>
    simp [x, y, z]
  simp only [keep, Fin.val_zero, show ((3 : Fin 4) : ℕ) = 3 by decide,
    zero_le, true_and, Nat.sub_zero, Nat.sub_self, Nat.add_zero] at *
  omega

private theorem row_sum_le {r c} (S : Grid (r + 6) (c + 6)) (hs : Blocks S) (u : Fin 4)
    (A : Finset (Fin (r + 6))) (hA : ∀ i ∈ A, keep u i) :
    ∑ i ∈ A, (S.filter (fun p => p.1 = i)).card ≤ 8 := by
  have dis : (↑A : Set (Fin (r + 6))).PairwiseDisjoint (fun i => S.filter (fun p => p.1 = i)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    exact hij ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  have sub : A.biUnion (fun i => S.filter (fun p => p.1 = i)) ⊆ S.filter (fun p => keep u p.1) := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
    obtain ⟨hpS, rfl⟩ := mem_filter.mp hpi
    exact mem_filter.mpr ⟨hpS, hA _ hi⟩
  calc
    ∑ i ∈ A, (S.filter (fun p => p.1 = i)).card
      = (A.biUnion (fun i => S.filter (fun p => p.1 = i))).card := (card_biUnion dis).symm
    _ ≤ (S.filter (fun p => keep u p.1)).card := card_le_card sub
    _ ≤ 8 := row_cell_bound S hs u

private theorem paired_rows {r c} (S : Grid (r + 6) (c + 6)) (hs : Blocks S) (u : Fin 3)
    (v : Fin 4) : (S.filter (fun p => p.1.val = u.val ∧ keep v p.2)).card =
    (S.filter (fun p => p.1.val = r + 3 + u.val ∧ keep v p.2)).card := by
  have eq : (S.filter (fun p => p.1.val = u.val ∧ keep v p.2)).card +
      (S.filter (fun p => keep u.succ p.1 ∧ keep v p.2)).card =
    (S.filter (fun p => p.1.val = r + 3 + u.val ∧ keep v p.2)).card +
      (S.filter (fun p => keep u.castSucc p.1 ∧ keep v p.2)).card := by
    simp only [card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    have hu := u.isLt
    by_cases xy : keep v p.2 <;> by_cases a : p.1.val = u.val <;>
      by_cases b : p.1.val = r + 3 + u.val <;> by_cases x : keep u.succ p.1 <;>
      by_cases y : keep u.castSucc p.1 <;> simp [xy, a, b, x, y] <;>
      simp only [keep, Fin.val_succ, Fin.val_castSucc] at x y <;> omega
  rw [hs, hs] at eq
  omega

private theorem paired_support {r c} (S : Grid (r + 6) (c + 6)) (hs : Blocks S) (u : Fin 3)
    (i j : Fin (r + 6)) (hi : i.val = u.val) (hj : j.val = r + 3 + u.val) :
    i ∈ S.image Prod.fst ↔ j ∈ S.image Prod.fst := by
  have support (k : Fin (r + 6)) : k ∈ S.image Prod.fst ↔
      ∃ v : Fin 4, 0 < (S.filter (fun p => p.1.val = k.val ∧ keep v p.2)).card := by
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      obtain ⟨v, hv⟩ : ∃ v : Fin 4, keep v p.2 := by
        by_cases h : p.2.val + 3 < c + 6
        · exact ⟨0, by simpa [keep] using h⟩
        · refine ⟨3, ?_⟩
          have := p.2.isLt
          change 3 ≤ p.2.val ∧ p.2.val + (3 - 3) < c + 6
          omega
      exact ⟨v, card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl, hv⟩⟩⟩
    · rintro ⟨v, hv⟩
      obtain ⟨p, hp⟩ := card_pos.mp hv
      obtain ⟨h, he, _⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨p, h, Fin.ext he⟩
  rw [support, support]
  simp only [hi, hj, paired_rows S hs u]

private def allowed {m c} (S : Grid m c) (G : Gap m) (C : Gap c) (p : Fin m × Fin c) : Prop :=
  (p ∉ S ∧ door G C p) ∨ ∃ q, rankAdj G C p q ∧ (q ∈ S ↔ p ∈ S)

private theorem empty_allowed {m c} (S : Grid m (c + 6)) (G : Gap m) (C : Gap (c + 6))
    {p : Fin m × Fin (c + 6)} (hm : p.1 ∉ S.image Prod.fst) : allowed S G C p := by
  have hem (j : Fin (c + 6)) : (p.1, j) ∉ S := fun h => hm (mem_image.mpr ⟨_, h, rfl⟩)
  have hp : p ∉ S := hem _
  obtain ⟨j, hj⟩ : ∃ j : Fin (c + 6), p.2.val + 1 = j.val ∨ j.val + 1 = p.2.val := by
    by_cases h : p.2.val + 1 < c + 6
    · exact ⟨⟨_, h⟩, Or.inl rfl⟩
    · have := p.2.isLt; exact ⟨⟨p.2.val - 1, by omega⟩, Or.inr (by simp; omega)⟩
  rcases hj with hj | hj
  · by_cases cut : j.castSucc ∈ C
    · have h : j.castSucc = p.2.succ := Fin.ext (by simpa using hj.symm)
      exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inr (h ▸ cut)))⟩
    · exact Or.inr ⟨(p.1, j), Or.inl ⟨rfl, Or.inl ⟨hj, cut⟩⟩, iff_of_false (hem _) hp⟩
  · by_cases cut : p.2.castSucc ∈ C
    · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inl cut))⟩
    · exact Or.inr ⟨(p.1, j), Or.inl ⟨rfl, Or.inr ⟨hj, cut⟩⟩, iff_of_false (hem _) hp⟩

private theorem row_change {m c} (S : Grid m (c + 6)) (G T : Gap m) (C : Gap (c + 6))
    (i : Fin m) (k : Fin (m + 1)) (hem : i ∉ S.image Prod.fst)
    (he : i.val = k.val ∨ i.val + 1 = k.val)
    (same : ∀ j, j ≠ k → (j ∈ G ↔ j ∈ T)) : Valid S G C → Valid S T C := by
  intro old p
  have empty (j : Fin (c + 6)) : (i, j) ∉ S := fun hm => hem (mem_image.mpr ⟨_, hm, rfl⟩)
  by_cases onrow : p.1 = i
  · apply empty_allowed
    rwa [onrow]
  have near (a : p.1.castSucc = k ∨ p.1.succ = k) : p.1.val + 1 = i.val ∨ i.val + 1 = p.1.val := by
    have hne : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
    rcases a with a | a <;> have hh := congrArg Fin.val a <;>
      simp only [Fin.val_succ, Fin.val_castSucc] at hh <;> omega
  by_cases easy : p ∉ S ∧ (p.1.castSucc = k ∨ p.1.succ = k)
  · obtain ⟨hp, a⟩ := easy
    have ha := near a
    rcases ha with hj | hj
    · by_cases cut : i.castSucc ∈ T
      · have h : i.castSucc = p.1.succ := Fin.ext (by simpa using hj.symm)
        exact Or.inl ⟨hp, Or.inr (Or.inl (h ▸ cut))⟩
      · exact Or.inr ⟨(i, p.2), Or.inr ⟨rfl, Or.inl ⟨hj, cut⟩⟩, iff_of_false (empty _) hp⟩
    · by_cases cut : p.1.castSucc ∈ T
      · exact Or.inl ⟨hp, Or.inl cut⟩
      · exact Or.inr ⟨(i, p.2), Or.inr ⟨rfl, Or.inr ⟨hj, cut⟩⟩, iff_of_false (empty _) hp⟩
  rcases old p with ⟨hp, hg | hg | hg | hg⟩ | ⟨q, hq, hbits⟩
  · exact Or.inl ⟨hp, Or.inl ((same _ (fun heq => easy ⟨hp, Or.inl heq⟩)).mp hg)⟩
  · exact Or.inl ⟨hp, Or.inr (Or.inl ((same _ (fun heq => easy ⟨hp, Or.inr heq⟩)).mp hg))⟩
  · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inl hg))⟩
  · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inr hg))⟩
  · refine Or.inr ⟨q, ?_, hbits⟩
    rcases hq with hq | ⟨hh, ht | ht⟩
    · exact Or.inl hq
    · obtain ⟨step, free⟩ := ht
      by_cases hj : q.1.castSucc = k
      · have hpnear : p.1.succ = k := (Fin.ext step).trans hj
        have hqrow : q.1 = i := by
          apply Fin.ext
          have hh' := congrArg Fin.val hj
          simp only [Fin.val_castSucc] at hh'
          have hval : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
          omega
        have absent : q ∉ S := fun h => hem (hqrow ▸ mem_image.mpr ⟨q, h, rfl⟩)
        exact (easy ⟨fun h => absent (hbits.mpr h), Or.inr hpnear⟩).elim
      · exact Or.inr ⟨hh, Or.inl ⟨step, fun h => free ((same _ hj).mpr h)⟩⟩
    · obtain ⟨step, free⟩ := ht
      by_cases hj : p.1.castSucc = k
      · have hqrow : q.1 = i := by
          apply Fin.ext
          have hh' := congrArg Fin.val hj
          simp only [Fin.val_castSucc] at hh'
          have hval : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
          omega
        have absent : q ∉ S := fun h => hem (hqrow ▸ mem_image.mpr ⟨q, h, rfl⟩)
        exact (easy ⟨fun h => absent (hbits.mpr h), Or.inl hj⟩).elim
      · exact Or.inr ⟨hh, Or.inr ⟨step, fun h => free ((same _ hj).mpr h)⟩⟩

private theorem toggle_valid {r c} (S : Grid (r + 6) (c + 6)) (G : Gap (r + 6)) (C : Gap (c + 6))
    (i : Fin (r + 6)) (k : Fin (r + 7)) (hem : i ∉ S.image Prod.fst)
    (h : i.val = k.val ∨ i.val + 1 = k.val) :
    Valid S (insert k G) C ↔ Valid S (G.erase k) C :=
  ⟨row_change S _ _ C i k hem h (by intro j hj; simp [hj]),
   row_change S _ _ C i k hem h (by intro j hj; simp [hj])⟩

private def permitted {r c} (S : Grid (r + 6) (c + 6)) (G : Gap (r + 6)) (C : Gap (c + 6)) : ℚ :=
  if BoundaryGap G ∧ BoundaryGap C ∧ Valid S G C then 1 else 0

private theorem boundary_toggle {r} (k : Fin (r + 7)) (lo : 3 ≤ k.val) (hi : k.val ≤ r + 3)
    (G : Gap (r + 6)) : BoundaryGap (insert k G) ↔ BoundaryGap (G.erase k) := by
  have z0 : (0 : Fin (r + 7)) ≠ k := by intro h; have := congrArg Fin.val h; simp at this; omega
  have z1 : (1 : Fin (r + 7)) ≠ k := by intro h; have := congrArg Fin.val h; simp at this; omega
  have z2 : (b2 r).castSucc ≠ k := by intro h; have := congrArg Fin.val h; simp [b2] at this; omega
  have z4 : (e4 r).castSucc ≠ k := by intro h; have := congrArg Fin.val h; simp [e4] at this; omega
  have z5 : (e5 r).castSucc ≠ k := by intro h; have := congrArg Fin.val h; simp [e5] at this; omega
  have z6 : Fin.last (r + 6) ≠ k := by intro h; have := congrArg Fin.val h; simp at this; omega
  simp [BoundaryGap, SingleBoundary, z0, z1, z2, z4, z5, z6]

private theorem cut_optional {r c} (S : Grid (r + 6) (c + 6)) (C : Gap (c + 6))
    (i : Fin (r + 6)) (k : Fin (r + 7)) (hem : i ∉ S.image Prod.fst)
    (h : i.val = k.val ∨ i.val + 1 = k.val) (lo : 3 ≤ k.val) (hi : k.val ≤ r + 3) :
    ∀ G : Gap (r + 6), permitted S (insert k G) C = permitted S (G.erase k) C := by
  intro G
  simp only [permitted, toggle_valid S G C i k hem h, boundary_toggle k lo hi G]

private theorem isolated_row_invalid {r c} (S : Grid (r + 6) (c + 6)) (G : Gap (r + 6))
    (C : Gap (c + 6)) (i : Fin (r + 6))
    (hone : (S.filter (fun p => p.1 = i)).card = 1)
    (hup : ∀ j : Fin (r + 6), j.val + 1 = i.val → j ∉ S.image Prod.fst)
    (hdn : ∀ j : Fin (r + 6), i.val + 1 = j.val → j ∉ S.image Prod.fst) :
    ¬ Valid S G C := by
  intro hv
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (S.filter (fun p => p.1 = i)).card)
  obtain ⟨hpS, hpi⟩ := mem_filter.mp hp
  rcases hv p with ⟨hnp, _⟩ | ⟨q, hq, hbits⟩
  · exact hnp hpS
  · have hqS : q ∈ S := hbits.mpr hpS
    rcases hq with ⟨hrow, ht | ht⟩ | ⟨_, ht | ht⟩
    · have hne : p ≠ q := by intro he; subst he; omega
      have hqmem : q ∈ S.filter (fun x => x.1 = i) := mem_filter.mpr ⟨hqS, hrow.symm.trans hpi⟩
      have hsub : ({p, q} : Finset _) ⊆ S.filter (fun x => x.1 = i) := by
        simpa [insert_subset_iff] using And.intro hp hqmem
      have h2 := card_le_card hsub
      simp [hne, hone] at h2
    · have hne : p ≠ q := by intro he; subst he; omega
      have hqmem : q ∈ S.filter (fun x => x.1 = i) := mem_filter.mpr ⟨hqS, hrow.symm.trans hpi⟩
      have hsub : ({p, q} : Finset _) ⊆ S.filter (fun x => x.1 = i) := by
        simpa [insert_subset_iff] using And.intro hp hqmem
      have h2 := card_le_card hsub
      simp [hne, hone] at h2
    · exact hdn q.1 (by rw [← hpi]; exact ht.1) (mem_image.mpr ⟨q, hqS, rfl⟩)
    · exact hup q.1 (by rw [← hpi]; exact ht.1) (mem_image.mpr ⟨q, hqS, rfl⟩)

private theorem split_row_change {r c} (S : Grid (r + 6) (c + 6)) (G T : Gap (r + 6))
    (C : Gap (c + 6)) (k : Fin (r + 7)) (hklo : 4 ≤ k.val) (hkhi : k.val ≤ r + 2)
    (hem_lo : ∀ i : Fin (r + 6), i.val < 3 → i ∉ S.image Prod.fst)
    (hem_hi : ∀ i : Fin (r + 6), r + 3 ≤ i.val → i ∉ S.image Prod.fst)
    (huniq : ∀ i : Fin (r + 6), 3 ≤ i.val → i.val < r + 3 →
      (S.filter (fun p => p.1 = i)).card = 1)
    (hsplit : ∀ j : Fin (c + 6), ¬ ((⟨k.val - 1, by omega⟩, j) ∈ S ∧ (⟨k.val, by omega⟩, j) ∈ S))
    (same : ∀ u, u ≠ k → (u ∈ G ↔ u ∈ T)) :
    Valid S G C → Valid S T C := by
  intro hv
  let iL : Fin (r + 6) := ⟨k.val - 1, by omega⟩
  let iR : Fin (r + 6) := ⟨k.val, by omega⟩
  have row_unique {i : Fin (r + 6)} (h1 : 3 ≤ i.val) (h2 : i.val < r + 3)
      {a b : Fin (c + 6)} (ha : (i, a) ∈ S) (hb : (i, b) ∈ S) : a = b := by
    by_contra hne
    have hpne : (i, a) ≠ (i, b) := fun h => hne (congrArg Prod.snd h)
    have hsub : ({(i, a), (i, b)} : Finset _) ⊆ S.filter (fun p => p.1 = i) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, rfl⟩
    have hc := card_le_card hsub
    simp [hpne, huniq i h1 h2] at hc
  have hiL_lo : 3 ≤ iL.val := by dsimp [iL]; omega
  have hiL_hi : iL.val < r + 3 := by dsimp [iL]; omega
  have hiR_lo : 3 ≤ iR.val := by dsimp [iR]; omega
  have hiR_hi : iR.val < r + 3 := by dsimp [iR]; omega
  have hL_pair : ∃ (iLL : Fin (r + 6)), iLL.val + 1 = iL.val ∧ iL.castSucc ∉ T ∧
      ∀ j : Fin (c + 6), (iL, j) ∈ S ↔ (iLL, j) ∈ S := by
    obtain ⟨⟨pL1, pL2⟩, hpL⟩ := card_pos.mp (by rw [huniq iL hiL_lo hiL_hi]; omega)
    obtain ⟨hpLS, hpLi⟩ := mem_filter.mp hpL
    dsimp at hpLi; subst hpLi
    rcases hv (iL, pL2) with ⟨hnp, _⟩ | ⟨⟨q1, q2⟩, hq, hbits⟩
    · exact (hnp hpLS).elim
    · have hqS : (q1, q2) ∈ S := hbits.mpr hpLS
      rcases hq with ⟨hrow, ht⟩ | ⟨hcol, ht | ht⟩
      · dsimp at hrow ht
        subst hrow
        have hne : pL2 ≠ q2 := by
          rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> intro he <;> subst he <;> omega
        exact (hne (row_unique hiL_lo hiL_hi hpLS hqS)).elim
      · dsimp at hcol ht
        subst hcol
        have hqR : q1 = iR := Fin.ext (by
          have := ht.1; dsimp [iL, iR] at this ⊢; omega)
        subst hqR
        exact (hsplit pL2 ⟨hpLS, hqS⟩).elim
      · dsimp at hcol ht
        subst hcol
        have hqmid : 3 ≤ q1.val ∧ q1.val < r + 3 := by
          have hge3 : 3 ≤ q1.val := by
            by_contra! H
            exact hem_lo q1 H (mem_image.mpr ⟨(q1, pL2), hqS, rfl⟩)
          have := ht.1; dsimp [iL] at this; omega
        have hne_k : iL.castSucc ≠ k := by
          intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc] at this
          dsimp [iL] at this; omega
        have hcutT : iL.castSucc ∉ T := fun hT => ht.2 ((same _ hne_k).mpr hT)
        refine ⟨q1, ht.1, hcutT, fun j => ?_⟩
        constructor
        · intro hj
          have heq := row_unique hiL_lo hiL_hi hj hpLS
          subst heq; exact hqS
        · intro hj
          have heq := row_unique hqmid.1 hqmid.2 hj hqS
          subst heq; exact hpLS
  have hR_pair : ∃ (iRR : Fin (r + 6)), iR.val + 1 = iRR.val ∧ iRR.castSucc ∉ T ∧
      ∀ j : Fin (c + 6), (iR, j) ∈ S ↔ (iRR, j) ∈ S := by
    obtain ⟨⟨pR1, pR2⟩, hpR⟩ := card_pos.mp (by rw [huniq iR hiR_lo hiR_hi]; omega)
    obtain ⟨hpRS, hpRi⟩ := mem_filter.mp hpR
    dsimp at hpRi; subst hpRi
    rcases hv (iR, pR2) with ⟨hnp, _⟩ | ⟨⟨q1, q2⟩, hq, hbits⟩
    · exact (hnp hpRS).elim
    · have hqS : (q1, q2) ∈ S := hbits.mpr hpRS
      rcases hq with ⟨hrow, ht⟩ | ⟨hcol, ht | ht⟩
      · dsimp at hrow ht
        subst hrow
        have hne : pR2 ≠ q2 := by
          rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> intro he <;> subst he <;> omega
        exact (hne (row_unique hiR_lo hiR_hi hpRS hqS)).elim
      · dsimp at hcol ht
        subst hcol
        have hqmid : 3 ≤ q1.val ∧ q1.val < r + 3 := by
          have hlt : q1.val < r + 3 := by
            by_contra! H
            exact hem_hi q1 H (mem_image.mpr ⟨(q1, pR2), hqS, rfl⟩)
          have := ht.1; dsimp [iR] at this; omega
        have hne_k : q1.castSucc ≠ k := by
          intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc] at this
          have hst := ht.1; dsimp [iR] at hst; omega
        have hcutT : q1.castSucc ∉ T := fun hT => ht.2 ((same _ hne_k).mpr hT)
        refine ⟨q1, ht.1, hcutT, fun j => ?_⟩
        constructor
        · intro hj
          have heq := row_unique hiR_lo hiR_hi hj hpRS
          subst heq; exact hqS
        · intro hj
          have heq := row_unique hqmid.1 hqmid.2 hj hqS
          subst heq; exact hpRS
      · dsimp at hcol ht
        subst hcol
        have hqL : q1 = iL := Fin.ext (by
          have := ht.1; dsimp [iL, iR] at this ⊢; omega)
        subst hqL
        exact (hsplit pR2 ⟨hqS, hpRS⟩).elim
  obtain ⟨iLL, hLL_step, hLL_cut, hLL_iff⟩ := hL_pair
  obtain ⟨iRR, hRR_step, hRR_cut, hRR_iff⟩ := hR_pair
  intro p
  by_cases hpL : p.1 = iL
  · refine Or.inr ⟨(iLL, p.2), Or.inr ⟨rfl, Or.inr ⟨by rw [hpL]; exact hLL_step, by simpa [hpL] using hLL_cut⟩⟩, ?_⟩
    have : p = (iL, p.2) := Prod.ext hpL rfl
    rw [this]
    exact (hLL_iff p.2).symm
  by_cases hpR : p.1 = iR
  · refine Or.inr ⟨(iRR, p.2), Or.inr ⟨rfl, Or.inl ⟨by rw [hpR]; exact hRR_step, hRR_cut⟩⟩, ?_⟩
    have : p = (iR, p.2) := Prod.ext hpR rfl
    rw [this]
    exact (hRR_iff p.2).symm
  have hcast : p.1.castSucc ≠ k := by
    intro he; apply hpR; apply Fin.ext
    have := congrArg Fin.val he; simpa [iR] using this
  have hsucc : p.1.succ ≠ k := by
    intro he; apply hpL; apply Fin.ext
    have := congrArg Fin.val he; simp [iL] at this ⊢; omega
  rcases hv p with ⟨hnp, hg | hg | hg | hg⟩ | ⟨q, hq, hbits⟩
  · exact Or.inl ⟨hnp, Or.inl ((same _ hcast).mp hg)⟩
  · exact Or.inl ⟨hnp, Or.inr (Or.inl ((same _ hsucc).mp hg))⟩
  · exact Or.inl ⟨hnp, Or.inr (Or.inr (Or.inl hg))⟩
  · exact Or.inl ⟨hnp, Or.inr (Or.inr (Or.inr hg))⟩
  · refine Or.inr ⟨q, ?_, hbits⟩
    rcases hq with hq | ⟨hh, ⟨step, free⟩ | ⟨step, free⟩⟩
    · exact Or.inl hq
    · have hqne : q.1.castSucc ≠ k := by
        intro he; apply hsucc; exact (Fin.ext step).trans he
      exact Or.inr ⟨hh, Or.inl ⟨step, fun h => free ((same _ hqne).mpr h)⟩⟩
    · exact Or.inr ⟨hh, Or.inr ⟨step, fun h => free ((same _ hcast).mpr h)⟩⟩

private def OptionalAxis (r : ℕ) (f : Gap (r + 6) → ℚ) : Prop :=
  ∃ free : Gap (r + 6), r + 6 < 12 + free.card ∧ ∀ j ∈ free, ∀ G, f (insert j G) = f (G.erase j)

private theorem row_optional {r c : ℕ} (hr : r ≤ 8) (S : Grid (r + 6) (c + 6))
    (hs : S ∈ Shapes r c) (C : Gap (c + 6)) :
    OptionalAxis r (fun G => permitted S G C) := by
  by_cases h6 : r < 6
  · exact ⟨∅, by simp; omega, by simp⟩
  obtain ⟨fill, blocks⟩ := (mem_filter.mp hs).2
  let mid : Finset (Fin (r + 6)) := Icc ⟨3, by omega⟩ ⟨r + 2, by omega⟩
  have hmid_card : mid.card = r := by simp [mid, Fin.card_Icc]
  have hmid_pos : ∀ i ∈ mid, 1 ≤ (S.filter (fun p => p.1 = i)).card := by
    intro i hi
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    change 3 ≤ i.val at hl
    change i.val ≤ r + 2 at hu
    obtain ⟨p, hpS, hpi⟩ := mem_image.mp (fill.1 i ⟨hl, by omega⟩)
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hpS, hpi⟩⟩
  have hmid_sum : r ≤ ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card := by
    calc r = ∑ _i ∈ mid, 1 := by simp [hmid_card]
      _ ≤ ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card := sum_le_sum hmid_pos
  have hnot_mid (i : Fin (r + 6)) (hi : i.val < 3 ∨ r + 3 ≤ i.val) : i ∉ mid := by
    intro hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm
    change 3 ≤ i.val at hl
    change i.val ≤ r + 2 at hu
    omega
  have hA0 : (S.filter (fun p => p.1 = 0)).card + (S.filter (fun p => p.1 = 1)).card +
      (S.filter (fun p => p.1 = b2 r)).card + ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card ≤ 8 := by
    let A0 : Finset (Fin (r + 6)) := insert 0 (insert 1 (insert (b2 r) mid))
    have hsum := row_sum_le S blocks 0 A0 (by
      intro i hi
      simp only [A0, mem_insert] at hi
      rcases hi with rfl | rfl | rfl | hm
      · simp [keep]
      · simp [keep]
      · simp [keep, b2]
      · obtain ⟨hl, hu⟩ := mem_Icc.mp hm
        change 3 ≤ i.val at hl; change i.val ≤ r + 2 at hu
        simp [keep]; omega)
    have h01 : (0 : Fin (r + 6)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
    have h02 : (0 : Fin (r + 6)) ≠ b2 r := by intro h; have := congrArg Fin.val h; simp [b2] at this
    have h12 : (1 : Fin (r + 6)) ≠ b2 r := by intro h; have := congrArg Fin.val h; simp [b2] at this
    have h0m : (0 : Fin (r + 6)) ∉ mid := hnot_mid 0 (by simp)
    have h1m : (1 : Fin (r + 6)) ∉ mid := hnot_mid 1 (by simp)
    have h2m : b2 r ∉ mid := hnot_mid (b2 r) (by simp [b2])
    simpa [A0, sum_insert, h01, h02, h12, h0m, h1m, h2m, add_assoc] using hsum
  have hA3 : (S.filter (fun p => p.1 = e3 r)).card + (S.filter (fun p => p.1 = e4 r)).card +
      (S.filter (fun p => p.1 = e5 r)).card + ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card ≤ 8 := by
    let A3 : Finset (Fin (r + 6)) := insert (e3 r) (insert (e4 r) (insert (e5 r) mid))
    have hsum := row_sum_le S blocks 3 A3 (by
      intro i hi
      simp only [A3, mem_insert] at hi
      rcases hi with rfl | rfl | rfl | hm
      · simp [keep, e3]
      · simp [keep, e4]
      · simp [keep, e5]
      · obtain ⟨hl, hu⟩ := mem_Icc.mp hm
        change 3 ≤ i.val at hl; change i.val ≤ r + 2 at hu
        simp [keep]; omega)
    have h34 : e3 r ≠ e4 r := by intro h; have := congrArg Fin.val h; simp [e3, e4] at this
    have h35 : e3 r ≠ e5 r := by intro h; have := congrArg Fin.val h; simp [e3, e5] at this
    have h45 : e4 r ≠ e5 r := by intro h; have := congrArg Fin.val h; simp [e4, e5] at this
    have h3m : e3 r ∉ mid := hnot_mid (e3 r) (by simp [e3])
    have h4m : e4 r ∉ mid := hnot_mid (e4 r) (by simp [e4])
    have h5m : e5 r ∉ mid := hnot_mid (e5 r) (by simp [e5])
    simpa [A3, sum_insert, h34, h35, h45, h3m, h4m, h5m, add_assoc] using hsum
  have mem_iff_pos (i : Fin (r + 6)) : i ∈ S.image Prod.fst ↔ 0 < (S.filter (fun p => p.1 = i)).card := by
    rw [card_pos]
    constructor
    · intro h; obtain ⟨p, hp, rfl⟩ := mem_image.mp h; exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
    · rintro ⟨p, hp⟩; obtain ⟨hpS, rfl⟩ := mem_filter.mp hp; exact mem_image.mpr ⟨p, hpS, rfl⟩
  let front : Fin (r + 7) := ⟨3, by omega⟩
  let back : Fin (r + 7) := ⟨r + 3, by omega⟩
  have hFront (he : b2 r ∉ S.image Prod.fst) :=
    cut_optional S C (b2 r) front he (Or.inr (by simp [b2, front])) (by simp [front]) (by simp [front])
  have hBack (he : e3 r ∉ S.image Prod.fst) :=
    cut_optional S C (e3 r) back he (Or.inl (by simp [e3, back])) (by simp [back]) (by simp [back])
  have hpair0 := paired_support S blocks 0 (0 : Fin (r + 6)) (e3 r) rfl (by simp [e3])
  have hpair2 := paired_support S blocks 2 (b2 r) (e5 r) (by simp [b2]) (by simp [e5])
  have hZeroOpt (hinv : ∀ G, ¬ Valid S G C) :
      OptionalAxis r (fun G => permitted S G C) := by
    refine ⟨{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}, ?_, ?_⟩
    · simp; omega
    · intro j _ G; simp [permitted, hinv]
  by_cases hr6 : r = 6
  · by_cases h2 : b2 r ∉ S.image Prod.fst
    · exact ⟨{front}, by simp; omega, by simpa using hFront h2⟩
    by_cases h0 : (0 : Fin (r + 6)) ∉ S.image Prod.fst
    · exact ⟨{back}, by simp; omega, by simpa using hBack (fun he => h0 (hpair0.mpr he))⟩
    have h0' : (0 : Fin (r + 6)) ∈ S.image Prod.fst := Classical.not_not.mp h0
    have h2' : b2 r ∈ S.image Prod.fst := Classical.not_not.mp h2
    have c0 : 0 < (S.filter (fun p => p.1 = 0)).card := (mem_iff_pos 0).mp h0'
    have c2 : 0 < (S.filter (fun p => p.1 = b2 r)).card := (mem_iff_pos (b2 r)).mp h2'
    have c0eq : (S.filter (fun p => p.1 = 0)).card = 1 := by omega
    have c1eq : (S.filter (fun p => p.1 = 1)).card = 0 := by omega
    apply hZeroOpt
    intro G
    apply isolated_row_invalid S G C 0 c0eq
    · intro j hj; simp at hj
    · intro j hj
      have hj1 : j = 1 := Fin.ext (by simp at hj; exact hj.symm)
      subst hj1; rw [mem_iff_pos]; omega
  by_cases hr7 : r = 7
  · by_cases h0 : (0 : Fin (r + 6)) ∈ S.image Prod.fst
    · have c0 : 0 < (S.filter (fun p => p.1 = 0)).card := (mem_iff_pos 0).mp h0
      have c0eq : (S.filter (fun p => p.1 = 0)).card = 1 := by omega
      have c1eq : (S.filter (fun p => p.1 = 1)).card = 0 := by omega
      apply hZeroOpt
      intro G
      apply isolated_row_invalid S G C 0 c0eq
      · intro j hj; simp at hj
      · intro j hj
        have hj1 : j = 1 := Fin.ext (by simp at hj; exact hj.symm)
        subst hj1; rw [mem_iff_pos]; omega
    by_cases h2 : b2 r ∈ S.image Prod.fst
    · have h5 : e5 r ∈ S.image Prod.fst := hpair2.mp h2
      have c5 : 0 < (S.filter (fun p => p.1 = e5 r)).card := (mem_iff_pos (e5 r)).mp h5
      have c5eq : (S.filter (fun p => p.1 = e5 r)).card = 1 := by omega
      have c4eq : (S.filter (fun p => p.1 = e4 r)).card = 0 := by omega
      apply hZeroOpt
      intro G
      apply isolated_row_invalid S G C (e5 r) c5eq
      · intro j hj
        have hj4 : j = e4 r := Fin.ext (by simp [e4, e5] at hj ⊢; omega)
        subst hj4; rw [mem_iff_pos]; omega
      · intro j hj
        have := j.isLt; simp [e5] at hj; omega
    have hfb : front ≠ back := by
      intro h; have := congrArg Fin.val h; dsimp [front, back] at this; omega
    refine ⟨{front, back}, by simp [hfb]; omega, ?_⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hFront h2
    · exact hBack (fun he => h0 (hpair0.mpr he))
  have hr8 : r = 8 := by omega
  have hmid_eq : ∀ i ∈ mid, (S.filter (fun p => p.1 = i)).card = 1 := by
    intro i hi
    have hge := hmid_pos i hi
    have hrest : r - 1 ≤ ∑ j ∈ mid.erase i, (S.filter (fun p => p.1 = j)).card := by
      calc r - 1 = (mid.erase i).card := by rw [card_erase_of_mem hi, hmid_card]
        _ = ∑ _j ∈ mid.erase i, 1 := by simp
        _ ≤ ∑ j ∈ mid.erase i, (S.filter (fun p => p.1 = j)).card :=
          sum_le_sum fun j hj => hmid_pos j (mem_of_mem_erase hj)
    have htot := add_sum_erase mid (fun j => (S.filter (fun p => p.1 = j)).card) hi
    omega
  have hem_lo : ∀ i : Fin (r + 6), i.val < 3 → i ∉ S.image Prod.fst := by
    intro i hi
    rw [mem_iff_pos]
    have : i = 0 ∨ i = 1 ∨ i = b2 r := by
      have := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext (by simp [b2, h])))
    rcases this with rfl | rfl | rfl <;> omega
  have hem_hi : ∀ i : Fin (r + 6), r + 3 ≤ i.val → i ∉ S.image Prod.fst := by
    intro i hi
    rw [mem_iff_pos]
    have : i = e3 r ∨ i = e4 r ∨ i = e5 r := by
      have := i.isLt
      rcases (show i.val = r + 3 ∨ i.val = r + 4 ∨ i.val = r + 5 by omega) with h | h | h
      · exact Or.inl (Fin.ext (by simp [e3, h]))
      · exact Or.inr (Or.inl (Fin.ext (by simp [e4, h])))
      · exact Or.inr (Or.inr (Fin.ext (by simp [e5, h])))
    rcases this with rfl | rfl | rfl <;> omega
  have huniq : ∀ i : Fin (r + 6), 3 ≤ i.val → i.val < r + 3 →
      (S.filter (fun p => p.1 = i)).card = 1 := by
    intro i h1 h2
    exact hmid_eq i (mem_Icc.mpr ⟨h1, by change i.val ≤ r + 2; omega⟩)
  have hsplit_ex : ∃ k : Fin (r + 7), ∃ hklo : 4 ≤ k.val, ∃ hkhi : k.val ≤ r + 2,
      ∀ j : Fin (c + 6), ¬ ((⟨k.val - 1, by omega⟩, j) ∈ S ∧ (⟨k.val, by omega⟩, j) ∈ S) := by
    by_contra! hall
    obtain ⟨p3, hp3⟩ := card_pos.mp (by rw [huniq ⟨3, by omega⟩ (by simp) (by simp; omega)]; omega)
    obtain ⟨hp3S, hp3i⟩ := mem_filter.mp hp3
    let j0 : Fin (c + 6) := p3.2
    have hcol : ∀ t : ℕ, (ht : t < r) → (⟨3 + t, by omega⟩, j0) ∈ S := by
      intro t
      induction t with
      | zero =>
        intro _
        have hp3eq : p3 = (⟨3, by omega⟩, j0) := Prod.ext hp3i rfl
        rwa [← hp3eq]
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        obtain ⟨j, hj1, hj2⟩ := hall ⟨4 + t, by omega⟩ (by simp) (by simp; omega)
        have hrow : (⟨3 + t, by omega⟩ : Fin (r + 6)) = ⟨(4 + t) - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← hrow] at hj1
        have hjeq : j = j0 := by
          by_contra hne
          let ri : Fin (r + 6) := ⟨3 + t, by omega⟩
          have hpne : (ri, j) ≠ (ri, j0) := fun h => hne (congrArg Prod.snd h)
          have hsub : ({(ri, j), (ri, j0)} : Finset _) ⊆
              S.filter (fun p => p.1 = ri) := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_filter.mpr ⟨hj1, rfl⟩
            · exact mem_filter.mpr ⟨hprev, rfl⟩
          have hc := card_le_card hsub
          simp [hpne, huniq ri (by simp [ri]) (by simp [ri]; omega)] at hc
        subst hjeq
        have hrow2 : (⟨3 + (t + 1), by omega⟩ : Fin (r + 6)) = ⟨4 + t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hrow2]
        exact hj2
    let colPts : Finset (Fin (r + 6) × Fin (c + 6)) :=
      (univ : Finset (Fin r)).image (fun t => (⟨3 + t.val, by omega⟩, j0))
    have hcol_card : colPts.card = r := by
      rw [card_image_of_injective]
      · simp
      · intro a b hab
        apply Fin.ext
        have := congrArg (fun p => p.1.val) hab
        simp at this; omega
    by_cases hj : keep 0 j0
    · have hsub : colPts ⊆ S.filter (fun p => keep 0 p.1 ∧ keep 0 p.2) := by
        intro p hp
        obtain ⟨t, _, rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨hcol t.val t.isLt, ⟨by simp [keep]; omega, hj⟩⟩
      have hc := card_le_card hsub
      rw [hcol_card, blocks 0 0] at hc
      omega
    · have hj3 : keep 3 j0 := by
        have := j0.isLt
        simp only [keep, Fin.val_zero, zero_le, true_and, Nat.sub_zero,
          show ((3 : Fin 4) : ℕ) = 3 by decide, Nat.sub_self, Nat.add_zero] at hj ⊢
        omega
      have hsub : colPts ⊆ S.filter (fun p => keep 3 p.1 ∧ keep 3 p.2) := by
        intro p hp
        obtain ⟨t, _, rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨hcol t.val t.isLt, ⟨by simp [keep]; omega, hj3⟩⟩
      have hc := card_le_card hsub
      rw [hcol_card, blocks 3 3] at hc
      omega
  obtain ⟨k, hklo, hkhi, hsplit⟩ := hsplit_ex
  have hk_opt : ∀ G : Gap (r + 6), permitted S (insert k G) C = permitted S (G.erase k) C := by
    intro G
    have hv : Valid S (insert k G) C ↔ Valid S (G.erase k) C :=
      ⟨split_row_change S _ _ C k hklo hkhi hem_lo hem_hi huniq hsplit (by intro u hu; simp [hu]),
       split_row_change S _ _ C k hklo hkhi hem_lo hem_hi huniq hsplit (by intro u hu; simp [hu])⟩
    simp only [permitted, hv, boundary_toggle k (by omega) (by omega) G]
  have hfk : front ≠ k := by intro h; have := congrArg Fin.val h; dsimp [front] at this; omega
  have hfb : front ≠ back := by intro h; have := congrArg Fin.val h; dsimp [front, back] at this; omega
  have hkb : k ≠ back := by intro h; have := congrArg Fin.val h; dsimp [back] at this; omega
  refine ⟨{front, k, back}, by simp [hfk, hfb, hkb]; omega, ?_⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hFront (hem_lo (b2 r) (by simp [b2]))
  · exact hk_opt
  · exact hBack (hem_hi (e3 r) (by simp [e3]))

/-! Pascal shift and polynomial evaluation from n = 12 onward. -/

private theorem embedWeight_succ {n r : ℕ} (h : r < n) (g : ℕ) :
    embedWeight n r (g + 1) = (n - r - 1).choose g := by
  unfold embedWeight
  by_cases he : r + (g + 1) ≤ n
  · simp [he]
  · simp [he, Nat.choose_eq_zero_of_lt (show n - r - 1 < g by omega)]

private theorem embedWeight_pascal (n r g : ℕ) :
    embedWeight n r g + embedWeight n r (g + 1) = embedWeight (n + 1) r (g + 1) := by
  cases g with
  | zero =>
    simp only [embedWeight, if_true, zero_add, one_ne_zero,
      if_false, Nat.sub_self, Nat.choose_zero_right]
    split_ifs <;> omega
  | succ g =>
    by_cases h : r < n
    · rw [embedWeight_succ h, embedWeight_succ h, embedWeight_succ (by omega : r < n + 1)]
      rw [show n + 1 - r - 1 = (n - r - 1) + 1 by omega, Nat.choose_succ_succ]
    · simp [embedWeight, show ¬ r + (g + 1) ≤ n by omega, show ¬ r + (g + 1 + 1) ≤ n by omega,
        show ¬ r + (g + 1 + 1) ≤ n + 1 by omega]

private theorem basis_pascal (r g : ℕ) :
    basis r g + basis r (g + 1) = (basis r (g + 1)).comp (X + 1) := by
  let e (i : ℕ) : ℚ := ((i + r + 1 : ℕ) : ℚ)
  have hinj : Function.Injective e := by
    intro a b h
    have : a + r + 1 = b + r + 1 := Nat.cast_injective (R := ℚ) h
    omega
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨i, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_add, eval_comp, eval_X, eval_one, e]
  rw [← Nat.cast_add_one, basis_eval (by omega), basis_eval (by omega), basis_eval (by omega)]
  exact_mod_cast embedWeight_pascal (i + r + 1) r g

private theorem shift_optional {α : Type*} [DecidableEq α] {U : Finset α} {j : α}
    (hj : j ∈ U) (f : Finset α → ℚ) (hf : ∀ G, f (insert j G) = f (G.erase j))
    (w v : ℕ → ℚ) (hw : ∀ g, w g + w (g + 1) = v (g + 1)) (offset : ℕ) :
    ∑ G ∈ U.powerset, f G * w (G.card + offset) =
      ∑ G ∈ (U.erase j).powerset, f G * v (G.card + (offset + 1)) := by
  conv_lhs => rw [← insert_erase hj]
  rw [sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  apply sum_congr rfl
  intro G hG
  have hnot : j ∉ G := fun h => (notMem_erase _ _) (mem_powerset.mp hG h)
  rw [hf, erase_eq_of_notMem hnot, card_insert_of_notMem hnot,
    show G.card + 1 + offset = G.card + offset + 1 by omega, ← mul_add, hw]
  rw [Nat.add_assoc]

private theorem axis_compare {α : Type*} [DecidableEq α] (f : Finset α → ℚ)
    (r : ℕ) (free : Finset α) :
    ∀ (U : Finset α) (n offset : ℕ), free ⊆ U → r < n + free.card →
    (∀ j ∈ free, ∀ G, f (insert j G) = f (G.erase j)) →
    (∑ G ∈ U.powerset, f G * (basis r (G.card + offset)).eval (n : ℚ)) =
      ∑ G ∈ U.powerset, f G * (embedWeight n r (G.card + offset) : ℚ) := by
  induction free using Finset.induction_on with
  | empty =>
    intro U n d _ hn _
    have h : r < n := by simpa using hn
    simp only [basis_eval h]
  | @insert j free hj ih =>
    intro U n d hsub hn hinv
    have hjU := hsub (mem_insert_self j free)
    have shiftB (g : ℕ) :
        (basis r g).eval (n : ℚ) + (basis r (g + 1)).eval (n : ℚ) =
          (basis r (g + 1)).eval ((n + 1 : ℕ) : ℚ) := by
      rw [← eval_add, basis_pascal, eval_comp]
      simp
    have shiftW (g : ℕ) :
        (embedWeight n r g : ℚ) + (embedWeight n r (g + 1) : ℚ) =
          (embedWeight (n + 1) r (g + 1) : ℚ) := by
      exact_mod_cast embedWeight_pascal n r g
    rw [shift_optional hjU f (hinv _ (mem_insert_self ..))
      (fun k => (basis r k).eval (n : ℚ)) (fun k => (basis r k).eval ((n + 1 : ℕ) : ℚ)) shiftB d,
      shift_optional hjU f (hinv _ (mem_insert_self ..))
      (fun k => (embedWeight n r k : ℚ)) (fun k => (embedWeight (n + 1) r k : ℚ)) shiftW d]
    apply ih
    · intro i hi
      exact mem_erase.mpr ⟨fun h => hj (h ▸ hi), hsub (mem_insert_of_mem hi)⟩
    · rw [card_insert_of_notMem hj] at hn
      omega
    · intro i hi
      exact hinv i (mem_insert_of_mem hi)

private theorem axis_sum (n r : ℕ) (f : Gap (r + 6) → ℚ) (hn : 12 ≤ n)
    (hopt : OptionalAxis r f) :
    (∑ G : Gap (r + 6), f G * (basis (r + 6) G.card).eval (n : ℚ)) =
      ∑ G : Gap (r + 6), f G * (embedWeight n (r + 6) G.card : ℚ) := by
  obtain ⟨free, hsize, hinv⟩ := hopt
  simpa using axis_compare f (r + 6) free univ n 0 (subset_univ _) (by omega) hinv

private def flipGrid {r c} (S : Grid r c) : Grid c r :=
  S.map (Equiv.prodComm _ _).toEmbedding

private theorem mem_flip {r c} (S : Grid r c) (x : Fin c × Fin r) :
    x ∈ flipGrid S ↔ x.swap ∈ S := by
  change x ∈ S.map (Equiv.prodComm _ _).toEmbedding ↔ _
  rw [Finset.mem_map_equiv]; rfl

private theorem flip_shape {r c : ℕ} {S : Grid (r + 6) (c + 6)} (hs : S ∈ Shapes r c) :
    flipGrid S ∈ Shapes c r := by
  simp only [Shapes, mem_filter, mem_univ, true_and] at hs ⊢
  constructor
  · obtain ⟨hr, hc⟩ := hs.1
    constructor
    · intro j hj
      obtain ⟨q, hq, eq⟩ := mem_image.mp (hc j hj)
      exact mem_image.mpr ⟨q.swap, (mem_flip _ _).mpr hq, eq⟩
    · intro i hi
      obtain ⟨q, hq, eq⟩ := mem_image.mp (hr i hi)
      exact mem_image.mpr ⟨q.swap, (mem_flip _ _).mpr hq, eq⟩
  · intro u v
    rw [flipGrid, filter_map, card_map, ← hs.2 v u]
    congr 1
    ext p
    simp [and_comm]

private theorem flip_valid_one {r c} {S : Grid r c} {R : Gap r} {C : Gap c}
    (h : Valid S R C) : Valid (flipGrid S) C R := by
  intro p
  rcases h p.swap with ⟨hem, hd⟩ | ⟨q, hq, he⟩
  · refine Or.inl ⟨fun hp => hem ((mem_flip _ _).mp hp), ?_⟩
    simpa [door, or_comm, or_left_comm, or_assoc] using hd
  · refine Or.inr ⟨q.swap, ?_, ?_⟩
    · simpa [rankAdj, or_comm] using hq
    · simpa only [mem_flip, Prod.swap_swap] using he

private theorem flip_valid {r c} (S : Grid r c) (R : Gap r) (C : Gap c) :
    Valid (flipGrid S) C R ↔ Valid S R C := by
  have twice : flipGrid (flipGrid S) = S := by ext x; simp only [mem_flip, Prod.swap_swap]
  exact ⟨fun h => twice ▸ flip_valid_one h, flip_valid_one⟩

private def shapeFlag {r c : ℕ} (S : Grid (r + 6) (c + 6)) (R : Gap (r + 6)) (C : Gap (c + 6)) : ℚ :=
  if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then 1 else 0

private theorem flip_flag {r c} (S : Grid (r + 6) (c + 6)) (R : Gap (r + 6)) (C : Gap (c + 6)) :
    shapeFlag (flipGrid S) C R = shapeFlag S R C := by
  simp [shapeFlag, flip_valid, and_left_comm]

private theorem combine_axes {r c n : ℕ} (hn : 12 ≤ n)
    (f : Gap (r + 6) → Gap (c + 6) → ℚ)
    (hR : ∀ C, OptionalAxis r (fun R => f R C))
    (hC : ∀ R, OptionalAxis c (f R)) :
    (∑ R, ∑ C, f R C * (basis (r + 6) R.card).eval (n : ℚ) * (basis (c + 6) C.card).eval (n : ℚ)) =
      ∑ R, ∑ C, f R C * (embedWeight n (r + 6) R.card : ℚ) * (embedWeight n (c + 6) C.card : ℚ) := by
  let br (R : Gap (r + 6)) := (basis (r + 6) R.card).eval (n : ℚ)
  let bc (C : Gap (c + 6)) := (basis (c + 6) C.card).eval (n : ℚ)
  let wr (R : Gap (r + 6)) := (embedWeight n (r + 6) R.card : ℚ)
  let wc (C : Gap (c + 6)) := (embedWeight n (c + 6) C.card : ℚ)
  change (∑ R, ∑ C, f R C * br R * bc C) = ∑ R, ∑ C, f R C * wr R * wc C
  calc
    _ = ∑ C, (∑ R, f R C * br R) * bc C := by simp only [sum_mul]; rw [sum_comm]
    _ = ∑ C, (∑ R, f R C * wr R) * bc C := by
      apply sum_congr rfl
      intro C _
      rw [show (∑ R, f R C * br R) = ∑ R, f R C * wr R from axis_sum n r _ hn (hR C)]
    _ = ∑ R, (∑ C, f R C * bc C) * wr R := by
      simp only [sum_mul]
      rw [sum_comm]
      simp only [mul_right_comm]
    _ = ∑ R, (∑ C, f R C * wc C) * wr R := by
      apply sum_congr rfl
      intro R _
      rw [show (∑ C, f R C * bc C) = ∑ C, f R C * wc C from axis_sum n c _ hn (hC R)]
    _ = _ := by simp only [sum_mul, mul_right_comm]

private theorem poly_eval_12 (n : ℕ) (hn : 12 ≤ n) :
    rankPolynomial.eval (n : ℚ) = patternCount n := by
  simp only [rankPolynomial, patternCount, eval_finsetSum, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_mul, Nat.cast_zero]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro c _
  split <;> rename_i h
  · simp only [eval_finsetSum]
    apply sum_congr rfl; intro S hs
    have hrow : ∀ C, OptionalAxis r.val (fun R => shapeFlag S R C) :=
      fun C => row_optional (by omega) S hs C
    have hcol : ∀ R, OptionalAxis c.val (shapeFlag S R) := by
      intro R
      have h' := row_optional (by omega : c.val ≤ 8) (flipGrid S) (flip_shape hs) R
      have hfun : (fun G => permitted (flipGrid S) G R) = shapeFlag S R := by
        funext G
        simp [shapeFlag, permitted, flip_valid, and_left_comm]
      rwa [hfun] at h'
    have both := combine_axes hn (shapeFlag S) hrow hcol
    simpa only [shapeFlag, ite_mul, one_mul, zero_mul, apply_ite (Polynomial.eval (n : ℚ)),
      eval_mul, eval_zero] using both
  · simp

private theorem quartic_coefficients (P : ℚ[X]) (hd : P.natDegree ≤ 4) : ∀ x : ℚ,
    P.eval x = P.coeff 4 * x ^ 4 + P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 +
      P.coeff 1 * x + P.coeff 0 := by
  intro x
  rw [Polynomial.eval_eq_sum_range' (n := 5) (by omega)]
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
  ring

end A146123H1

open A146123H1 in
private theorem h1_solution : OMA.R_oeis_a146123_R1.H1 := by
  let P := rankPolynomial
  refine ⟨P.coeff 4, P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0, ?_⟩
  intro n hn
  have ha := quartic_coefficients P poly_quartic (n : ℚ)
  change rankPolynomial.eval (n : ℚ) = _ at ha
  rw [poly_eval_12 n hn, ← a_eq_patternCount n (by omega),
    SquareWindows.source_admissible_count hn] at ha
  exact ha
end StepH1

section StepH2
namespace OeisA146123R1H2

open Finset OMA.S_oeis_a146123


abbrev Pt (n : ℕ) := Fin n × Fin n

def q17 (n r t : ℕ) : Finset (Pt n) :=
  univ.filter fun p : Pt n =>
    r ≤ p.1.val ∧ p.1.val < r + (n - 3) ∧ t ≤ p.2.val ∧ p.2.val < t + (n - 3)

def rowSet (n : ℕ) (s : Finset (Pt n)) (i t : ℕ) : Finset (Pt n) :=
  s.filter fun p => p.1.val = i ∧ t ≤ p.2.val ∧ p.2.val < t + (n - 3)

def GoodNb (n : ℕ) (s : Finset (Pt n)) : Prop :=
  ∀ p : Pt n, ∃ q : Pt n, Adj p q ∧ (q ∈ s ↔ p ∈ s)

def ValidH2 (n : ℕ) (s : Finset (Pt n)) : Prop :=
  (∀ t ≤ 3, (q17 n 0 t ∩ s).card = 4 ∧
    ∀ i < 3, (rowSet n s i t).card = (rowSet n s (i + (n - 3)) t).card) ∧
  GoodNb n s

def ValidFull (n : ℕ) (s : Finset (Pt n)) : Prop :=
  (∀ r ≤ 3, ∀ t ≤ 3, (q17 n r t ∩ s).card = 4) ∧ GoodNb n s

private lemma winSet_shift {n : ℕ} (_hn : 4 ≤ n) (s : Finset (Pt n)) (r t : ℕ) :
    (q17 n (r + 1) t ∩ s).card + (rowSet n s r t).card =
    (q17 n r t ∩ s).card + (rowSet n s (r + (n - 3)) t).card := by
  let mid := s.filter fun p : Pt n =>
    r < p.1.val ∧ p.1.val < r + (n - 3) ∧ t ≤ p.2.val ∧ p.2.val < t + (n - 3)
  have h1 : q17 n r t ∩ s = mid ∪ rowSet n s r t := by
    ext p
    simp only [q17, rowSet, mid, mem_inter, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hr1, hr2, ht1, ht2⟩, hps⟩
      by_cases heq : p.1.val = r
      · exact Or.inr ⟨hps, heq, ht1, ht2⟩
      · exact Or.inl ⟨hps, by omega, hr2, ht1, ht2⟩
    · rintro (⟨hps, hr1, hr2, ht1, ht2⟩ | ⟨hps, rfl, ht1, ht2⟩)
      · exact ⟨⟨by omega, hr2, ht1, ht2⟩, hps⟩
      · exact ⟨⟨le_rfl, by omega, ht1, ht2⟩, hps⟩
  have h2 : q17 n (r + 1) t ∩ s = mid ∪ rowSet n s (r + (n - 3)) t := by
    ext p
    simp only [q17, rowSet, mid, mem_inter, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hr1, hr2, ht1, ht2⟩, hps⟩
      by_cases heq : p.1.val = r + (n - 3)
      · exact Or.inr ⟨hps, heq, ht1, ht2⟩
      · exact Or.inl ⟨hps, by omega, by omega, ht1, ht2⟩
    · rintro (⟨hps, hr1, hr2, ht1, ht2⟩ | ⟨hps, heq, ht1, ht2⟩)
      · exact ⟨⟨by omega, by omega, ht1, ht2⟩, hps⟩
      · exact ⟨⟨by omega, by omega, ht1, ht2⟩, hps⟩
  have hd1 : Disjoint mid (rowSet n s r t) := by
    rw [disjoint_left]; intro p hp1 hp2
    simp only [mid, rowSet, mem_filter] at hp1 hp2; omega
  have hd2 : Disjoint mid (rowSet n s (r + (n - 3)) t) := by
    rw [disjoint_left]; intro p hp1 hp2
    simp only [mid, rowSet, mem_filter] at hp1 hp2; omega
  rw [h1, h2, card_union_of_disjoint hd1, card_union_of_disjoint hd2]
  omega

lemma validH2_iff_validFull {n : ℕ} (hn : 4 ≤ n) (s : Finset (Pt n)) :
    ValidH2 n s ↔ ValidFull n s := by
  constructor
  · rintro ⟨hw, hg⟩
    refine ⟨fun r hr t ht => ?_, hg⟩
    obtain ⟨h0, hrow⟩ := hw t ht
    induction r with
    | zero => exact h0
    | succ r ih =>
      have hsh := winSet_shift hn s r t
      rw [ih (by omega), hrow r (by omega)] at hsh
      omega
  · rintro ⟨hw, hg⟩
    refine ⟨fun t ht => ⟨hw 0 (by omega) t ht, fun i hi => ?_⟩, hg⟩
    have hsh := winSet_shift hn s i t
    rw [hw (i + 1) (by omega) t ht, hw i (by omega) t ht] at hsh
    omega

/-! ### Symmetry operations and the no-noncorner-isolated-zero theorem for `7 ≤ n` -/

def q99 (n : ℕ) (p : Pt n) : Prop :=
  (p.1.val = 0 ∨ p.1.val = n - 1) ∧ (p.2.val = 0 ∨ p.2.val = n - 1)

def q11 (n : ℕ) (s : Finset (Pt n)) : Prop :=
  (∀ r ≤ 3, ∀ t ≤ 3, (q17 n r t ∩ s).card = 4) ∧
  (∀ p ∈ s, ∃ q ∈ s, Adj p q) ∧
  (∀ p : Pt n, q99 n p → p ∉ s → ∃ q : Pt n, Adj p q ∧ q ∉ s)

private def q61 {n : ℕ} (x : Fin n) : Fin n :=
  ⟨n - 1 - x.val, by omega⟩

private lemma q6 {n : ℕ} (x : Fin n) : q61 (q61 x) = x := by
  ext; simp [q61]; omega

private def q15 {n : ℕ} (p : Pt n) : Pt n := (q61 p.1, p.2)
private def q27 {n : ℕ} (p : Pt n) : Pt n := (p.1, q61 p.2)
def q47 {n : ℕ} (p : Pt n) : Pt n := (p.2, p.1)

def q8 {n : ℕ} (f : Pt n ≃ Pt n) (s : Finset (Pt n)) : Finset (Pt n) :=
  s.map f.toEmbedding

private def q38 (n : ℕ) : Pt n ≃ Pt n where
  toFun := q15
  invFun := q15
  left_inv p := by ext <;> simp [q15, q6]
  right_inv p := by ext <;> simp [q15, q6]

private def q54 (n : ℕ) : Pt n ≃ Pt n where
  toFun := q27
  invFun := q27
  left_inv p := by ext <;> simp [q27, q6]
  right_inv p := by ext <;> simp [q27, q6]

def q31 (n : ℕ) : Pt n ≃ Pt n where
  toFun := q47
  invFun := q47
  left_inv p := by ext <;> rfl
  right_inv p := by ext <;> rfl

private lemma adj_flipR {n : ℕ} {p q : Pt n} : Adj (q15 p) (q15 q) ↔ Adj p q := by
  have hp := p.1.isLt; have hq := q.1.isLt
  constructor <;> intro h
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · refine Or.inl ⟨?_, h2⟩
      have := congrArg q61 h1; simpa [q15, q6] using this
    · simp only [q15, q61] at h1 h2; exact Or.inr ⟨h1, Or.inr (by omega)⟩
    · simp only [q15, q61] at h1 h2; exact Or.inr ⟨h1, Or.inl (by omega)⟩
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · exact Or.inl ⟨by simp [q15, h1], h2⟩
    · exact Or.inr ⟨h1, Or.inr (by simp [q15, q61]; omega)⟩
    · exact Or.inr ⟨h1, Or.inl (by simp [q15, q61]; omega)⟩

private lemma adj_flipC {n : ℕ} {p q : Pt n} : Adj (q27 p) (q27 q) ↔ Adj p q := by
  have hp := p.2.isLt; have hq := q.2.isLt
  constructor <;> intro h
  · rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · simp only [q27, q61] at h1 h2; exact Or.inl ⟨h1, Or.inr (by omega)⟩
    · simp only [q27, q61] at h1 h2; exact Or.inl ⟨h1, Or.inl (by omega)⟩
    · refine Or.inr ⟨?_, h2⟩
      have := congrArg q61 h1; simpa [q27, q6] using this
  · rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, Or.inr (by simp [q27, q61]; omega)⟩
    · exact Or.inl ⟨h1, Or.inl (by simp [q27, q61]; omega)⟩
    · exact Or.inr ⟨by simp [q27, h1], h2⟩

private lemma adj_swap {n : ℕ} {p q : Pt n} : Adj (q47 p) (q47 q) ↔ Adj p q := by
  unfold Adj q47; exact Or.comm

private lemma validOnesCorners_flipR {n : ℕ} (hn : 4 ≤ n) {s : Finset (Pt n)}
    (hs : q11 n s) : q11 n (q8 (q38 n) s) := by
  refine ⟨fun r hr t ht => ?_, ?_, ?_⟩
  · have hbij : q17 n r t ∩ q8 (q38 n) s =
        q8 (q38 n) (q17 n (3 - r) t ∩ s) := by
      ext p
      simp only [q17, q8, q38, Equiv.coe_fn_symm_mk,
        mem_inter, mem_filter, mem_univ, true_and, mem_map_equiv]
      have hp := p.1.isLt
      simp only [q15, q61]
      constructor <;> rintro ⟨⟨hr1, hr2, ht1, ht2⟩, hps⟩ <;>
        exact ⟨⟨by omega, by omega, ht1, ht2⟩, hps⟩
    rw [hbij, q8, card_map]
    exact hs.1 (3 - r) (by omega) t ht
  · intro p hp
    simp only [q8, mem_map_equiv, q38, Equiv.coe_fn_symm_mk] at hp
    obtain ⟨q, hqs, hadj⟩ := hs.2.1 (q15 p) hp
    refine ⟨q15 q, ?_, ?_⟩
    · simp [q8, q38, q15, q6, hqs]
    · rw [← adj_flipR] at hadj; simpa [q15, q6] using hadj
  · intro p hcor hp
    have hcor' : q99 n (q15 p) := by
      have := p.1.isLt; simp only [q99, q15, q61] at hcor ⊢; omega
    have hp' : q15 p ∉ s := by simpa [q8, q38] using hp
    obtain ⟨q, hadj, hq⟩ := hs.2.2 (q15 p) hcor' hp'
    refine ⟨q15 q, ?_, ?_⟩
    · rw [← adj_flipR] at hadj; simpa [q15, q6] using hadj
    · simpa [q8, q38, q15, q6] using hq

private lemma validOnesCorners_flipC {n : ℕ} (hn : 4 ≤ n) {s : Finset (Pt n)}
    (hs : q11 n s) : q11 n (q8 (q54 n) s) := by
  refine ⟨fun r hr t ht => ?_, ?_, ?_⟩
  · have hbij : q17 n r t ∩ q8 (q54 n) s =
        q8 (q54 n) (q17 n r (3 - t) ∩ s) := by
      ext p
      simp only [q17, q8, q54, Equiv.coe_fn_symm_mk,
        mem_inter, mem_filter, mem_univ, true_and, mem_map_equiv]
      have hp := p.2.isLt
      simp only [q27, q61]
      constructor <;> rintro ⟨⟨hr1, hr2, ht1, ht2⟩, hps⟩ <;>
        exact ⟨⟨hr1, hr2, by omega, by omega⟩, hps⟩
    rw [hbij, q8, card_map]
    exact hs.1 r hr (3 - t) (by omega)
  · intro p hp
    simp only [q8, mem_map_equiv, q54, Equiv.coe_fn_symm_mk] at hp
    obtain ⟨q, hqs, hadj⟩ := hs.2.1 (q27 p) hp
    refine ⟨q27 q, ?_, ?_⟩
    · simp [q8, q54, q27, q6, hqs]
    · rw [← adj_flipC] at hadj; simpa [q27, q6] using hadj
  · intro p hcor hp
    have hcor' : q99 n (q27 p) := by
      have := p.2.isLt; simp only [q99, q27, q61] at hcor ⊢; omega
    have hp' : q27 p ∉ s := by simpa [q8, q54] using hp
    obtain ⟨q, hadj, hq⟩ := hs.2.2 (q27 p) hcor' hp'
    refine ⟨q27 q, ?_, ?_⟩
    · rw [← adj_flipC] at hadj; simpa [q27, q6] using hadj
    · simpa [q8, q54, q27, q6] using hq

lemma q80 {n : ℕ} {s : Finset (Pt n)}
    (hs : q11 n s) : q11 n (q8 (q31 n) s) := by
  refine ⟨fun r hr t ht => ?_, ?_, ?_⟩
  · have hbij : q17 n r t ∩ q8 (q31 n) s =
        q8 (q31 n) (q17 n t r ∩ s) := by
      ext p
      simp only [q17, q8, q31, Equiv.coe_fn_symm_mk,
        mem_inter, mem_filter, mem_univ, true_and, mem_map_equiv, q47]
      tauto
    rw [hbij, q8, card_map]
    exact hs.1 t ht r hr
  · intro p hp
    simp only [q8, mem_map_equiv, q31, Equiv.coe_fn_symm_mk] at hp
    obtain ⟨q, hqs, hadj⟩ := hs.2.1 (q47 p) hp
    refine ⟨q47 q, ?_, ?_⟩
    · simp [q8, q31, q47, hqs]
    · exact adj_swap.mp (by simpa [q47] using hadj)
  · intro p hcor hp
    have hcor' : q99 n (q47 p) := hcor.symm
    have hp' : q47 p ∉ s := by simpa [q8, q31] using hp
    obtain ⟨q, hadj, hq⟩ := hs.2.2 (q47 p) hcor' hp'
    refine ⟨q47 q, adj_swap.mp (by simpa [q47] using hadj), ?_⟩
    simpa [q8, q31, q47] using hq

private lemma no_interior_iso_zero_base {n : ℕ} (hn : 7 ≤ n) {s : Finset (Pt n)}
    (hs : q11 n s) {i j : ℕ}
    (hi1 : 1 ≤ i) (hi2 : i + 2 < n) (hj1 : 1 ≤ j) (hj2 : j + 1 < n)
    (hp0 : ((⟨i, by omega⟩, ⟨j, by omega⟩) : Pt n) ∉ s)
    (hall : ∀ q : Pt n, Adj (⟨i, by omega⟩, ⟨j, by omega⟩) q → q ∈ s) : False := by
  let pU : Pt n := (⟨i - 1, by omega⟩, ⟨j, by omega⟩)
  let pD : Pt n := (⟨i + 1, by omega⟩, ⟨j, by omega⟩)
  let pL : Pt n := (⟨i, by omega⟩, ⟨j - 1, by omega⟩)
  let pR : Pt n := (⟨i, by omega⟩, ⟨j + 1, by omega⟩)
  have hU : pU ∈ s := hall pU (Or.inr ⟨rfl, Or.inr (by simp [pU]; omega)⟩)
  have hD : pD ∈ s := hall pD (Or.inr ⟨rfl, Or.inl (by simp [pD])⟩)
  have hL : pL ∈ s := hall pL (Or.inl ⟨rfl, Or.inr (by simp [pL]; omega)⟩)
  have hR : pR ∈ s := hall pR (Or.inl ⟨rfl, Or.inl (by simp [pR])⟩)
  let r := min 3 (i - 1)
  let t := min 3 (j - 1)
  let four : Finset (Pt n) := {pU, pD, pL, pR}
  have hcard4 : four.card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton, pL, pR, Prod.ext_iff, Fin.ext_iff]; omega
    · simp only [mem_insert, mem_singleton, pD, pL, pR, Prod.ext_iff, Fin.ext_iff]; omega
    · simp only [mem_insert, mem_singleton, pU, pD, pL, pR, Prod.ext_iff, Fin.ext_iff]; omega
  have hsub : four ⊆ q17 n r t ∩ s := by
    intro x hx
    simp only [four, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, by assumption⟩ <;>
      simp only [pU, pD, pL, pR, r, t] <;> omega
  have heq : q17 n r t ∩ s = four :=
    (eq_of_subset_of_card_le hsub (by rw [hs.1 r (by omega) t (by omega), hcard4])).symm
  obtain ⟨q, hqs, hadj⟩ := hs.2.1 pD hD
  have hqp : q.1.val ≠ i ∨ q.2.val ≠ j := by
    by_contra hc; push Not at hc
    have : q = (⟨i, by omega⟩, ⟨j, by omega⟩) := by ext <;> [exact hc.1; exact hc.2]
    exact hp0 (this ▸ hqs)
  have hq_adj : (q.1.val = i + 1 ∧ (q.2.val + 1 = j ∨ j + 1 = q.2.val)) ∨
      (q.2.val = j ∧ (i + 1 + 1 = q.1.val ∨ q.1.val + 1 = i + 1)) := by
    rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
      simp only [pD, Fin.ext_iff] at h1 h2 <;> omega
  have hqw : q ∈ q17 n r t := by
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [r, t]; omega
  have hqf : q ∈ four := heq ▸ mem_inter.mpr ⟨hqw, hqs⟩
  simp only [four, mem_insert, mem_singleton] at hqf
  rcases hqf with rfl | rfl | rfl | rfl <;>
    simp only [pU, pD, pL, pR] at hqp hq_adj <;> omega

private lemma no_interior_iso_zero {n : ℕ} (hn : 7 ≤ n) {s : Finset (Pt n)}
    (hs : q11 n s) {p : Pt n}
    (hi : 0 < p.1.val ∧ p.1.val < n - 1) (hj : 0 < p.2.val ∧ p.2.val < n - 1)
    (hps : p ∉ s) (hall : ∀ q : Pt n, Adj p q → q ∈ s) : False := by
  have hp1 := p.1.isLt; have hp2 := p.2.isLt
  have hij : p.1.val + 1 < n ∧ p.2.val + 1 < n := by omega
  by_cases hi2 : p.1.val + 2 < n
  · exact no_interior_iso_zero_base hn hs (i := p.1.val) (j := p.2.val)
      hi.1 hi2 hj.1 hij.2 hps hall
  · have hs' := validOnesCorners_flipR (by omega) hs
    have hp0' : q15 p ∉ q8 (q38 n) s := by
      simpa [q8, q38, q15, q6] using hps
    have hall' : ∀ q : Pt n, Adj (q15 p) q → q ∈ q8 (q38 n) s := by
      intro q hadj
      have hadj0 : Adj p (q15 q) := by
        rw [← adj_flipR]; simpa [q15, q6] using hadj
      simpa [q8, q38, q15, q6] using hall (q15 q) hadj0
    exact no_interior_iso_zero_base hn hs'
      (i := n - 1 - p.1.val) (j := p.2.val)
      (by omega) (by omega) hj.1 hij.2
      (by simpa [q15, q61] using hp0')
      (by simpa [q15, q61] using hall')

private lemma no_top_edge_iso_zero_base {n : ℕ} (hn : 7 ≤ n) {s : Finset (Pt n)}
    (hs : q11 n s) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 2 < n)
    (hp0 : ((⟨0, by omega⟩, ⟨j, by omega⟩) : Pt n) ∉ s)
    (hall : ∀ q : Pt n, Adj (⟨0, by omega⟩, ⟨j, by omega⟩) q → q ∈ s) : False := by
  let qL : Pt n := (⟨0, by omega⟩, ⟨j - 1, by omega⟩)
  let qR : Pt n := (⟨0, by omega⟩, ⟨j + 1, by omega⟩)
  let qD : Pt n := (⟨1, by omega⟩, ⟨j, by omega⟩)
  have hL : qL ∈ s := hall qL (Or.inl ⟨rfl, Or.inr (by simp [qL]; omega)⟩)
  have hR : qR ∈ s := hall qR (Or.inl ⟨rfl, Or.inl (by simp [qR])⟩)
  have hD : qD ∈ s := hall qD (Or.inr ⟨rfl, Or.inl (by simp [qD])⟩)
  let t := min 3 (j - 1)
  obtain ⟨z, hzs, hadjR⟩ := hs.2.1 qR hR
  have hzp : z.1.val ≠ 0 ∨ z.2.val ≠ j := by
    by_contra hc; push Not at hc
    have : z = (⟨0, by omega⟩, ⟨j, by omega⟩) := by ext <;> [exact hc.1; exact hc.2]
    exact hp0 (this ▸ hzs)
  have hz_cases : (z.1.val = 0 ∧ z.2.val = j + 2) ∨ (z.1.val = 1 ∧ z.2.val = j + 1) := by
    rcases hadjR with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
      simp only [qR, Fin.ext_iff] at h1 h2 <;> omega
  let four : Finset (Pt n) := {qL, qR, qD, z}
  have hcard4 : four.card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton, qD, Prod.ext_iff, Fin.ext_iff]; omega
    · simp only [mem_insert, mem_singleton, qR, qD, Prod.ext_iff, Fin.ext_iff]; omega
    · simp only [mem_insert, mem_singleton, qL, qR, qD, Prod.ext_iff, Fin.ext_iff]; omega
  have hsub : four ⊆ q17 n 0 t ∩ s := by
    intro x hx
    simp only [four, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qL, t]; omega⟩, hL⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qR, t]; omega⟩, hR⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qD, t]; omega⟩, hD⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [t]; omega⟩, hzs⟩
  have heq : q17 n 0 t ∩ s = four :=
    (eq_of_subset_of_card_le hsub (by rw [hs.1 0 (by omega) t (by omega), hcard4])).symm
  rcases hz_cases with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · obtain ⟨w, hws, hadjD⟩ := hs.2.1 qD hD
    have hwp : w.1.val ≠ 0 ∨ w.2.val ≠ j := by
      by_contra hc; push Not at hc
      have : w = (⟨0, by omega⟩, ⟨j, by omega⟩) := by ext <;> [exact hc.1; exact hc.2]
      exact hp0 (this ▸ hws)
    have hw_adj : (w.1.val = 1 ∧ (w.2.val + 1 = j ∨ j + 1 = w.2.val)) ∨
        (w.2.val = j ∧ (1 + 1 = w.1.val ∨ w.1.val + 1 = 1)) := by
      rcases hadjD with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
        simp only [qD, Fin.ext_iff] at h1 h2 <;> omega
    have hww : w ∈ q17 n 0 t := mem_filter.mpr ⟨mem_univ _, by simp only [t]; omega⟩
    have hwf : w ∈ four := heq ▸ mem_inter.mpr ⟨hww, hws⟩
    simp only [four, mem_insert, mem_singleton] at hwf
    rcases hwf with rfl | rfl | rfl | rfl <;>
      (try simp only [qL, qR, qD] at hwp hw_adj) <;> omega
  · obtain ⟨w, hws, hadjL⟩ := hs.2.1 qL hL
    have hwp : w.1.val ≠ 0 ∨ w.2.val ≠ j := by
      by_contra hc; push Not at hc
      have : w = (⟨0, by omega⟩, ⟨j, by omega⟩) := by ext <;> [exact hc.1; exact hc.2]
      exact hp0 (this ▸ hws)
    have hw_adj : (w.1.val = 0 ∧ (w.2.val + 1 = j - 1 ∨ j - 1 + 1 = w.2.val)) ∨
        (w.2.val = j - 1 ∧ (0 + 1 = w.1.val ∨ w.1.val + 1 = 0)) := by
      rcases hadjL with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
        simp only [qL, Fin.ext_iff] at h1 h2 <;> omega
    by_cases hj_ge2 : 2 ≤ j
    · have hw_coord : w.1.val = 0 ∧ w.2.val = j - 2 := by
        by_contra hnot
        have hww : w ∈ q17 n 0 t := mem_filter.mpr ⟨mem_univ _, by simp only [t]; omega⟩
        have hwf : w ∈ four := heq ▸ mem_inter.mpr ⟨hww, hws⟩
        simp only [four, mem_insert, mem_singleton] at hwf
        rcases hwf with rfl | rfl | rfl | rfl <;>
          (try simp only [qL, qR, qD] at hwp hw_adj hnot) <;> omega
      let t2 := min 3 (j - 2)
      let five : Finset (Pt n) := insert w four
      have hw_not_four : w ∉ four := by
        simp only [four, mem_insert, mem_singleton, qL, qR, qD, Prod.ext_iff, Fin.ext_iff]
        omega
      have hcard5 : five.card = 5 := by rw [card_insert_of_notMem hw_not_four, hcard4]
      have hsub5 : five ⊆ q17 n 0 t2 ∩ s := by
        intro x hx
        simp only [five, four, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [t2]; omega⟩, hws⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qL, t2]; omega⟩, hL⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qR, t2]; omega⟩, hR⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [qD, t2]; omega⟩, hD⟩
        · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [t2]; omega⟩, hzs⟩
      have hle := card_le_card hsub5
      rw [hcard5, hs.1 0 (by omega) t2 (by omega)] at hle
      omega
    · have hww : w ∈ q17 n 0 t := mem_filter.mpr ⟨mem_univ _, by simp only [t]; omega⟩
      have hwf : w ∈ four := heq ▸ mem_inter.mpr ⟨hww, hws⟩
      simp only [four, mem_insert, mem_singleton] at hwf
      rcases hwf with rfl | rfl | rfl | rfl <;>
        (try simp only [qL, qR, qD] at hwp hw_adj) <;> omega

private lemma no_top_edge_iso_zero {n : ℕ} (hn : 7 ≤ n) {s : Finset (Pt n)}
    (hs : q11 n s) {p : Pt n}
    (hi0 : p.1.val = 0) (hj : 0 < p.2.val ∧ p.2.val < n - 1)
    (hps : p ∉ s) (hall : ∀ q : Pt n, Adj p q → q ∈ s) : False := by
  have hp2 := p.2.isLt
  have hp_eq : p = (⟨0, by omega⟩, ⟨p.2.val, hp2⟩) := by ext <;> simp [hi0]
  by_cases hj2 : p.2.val + 2 < n
  · exact no_top_edge_iso_zero_base hn hs (by omega) hj2
      (hp_eq ▸ hps) (fun q hq => hall q (hp_eq.symm ▸ hq))
  · have hs' := validOnesCorners_flipC (by omega) hs
    have hp0' : q27 p ∉ q8 (q54 n) s := by
      simpa [q8, q54, q27, q6] using hps
    have hall' : ∀ q : Pt n, Adj (q27 p) q → q ∈ q8 (q54 n) s := by
      intro q hadj
      have hadj0 : Adj p (q27 q) := by
        rw [← adj_flipC]; simpa [q27, q6] using hadj
      simpa [q8, q54, q27, q6] using hall (q27 q) hadj0
    have hfp : q27 p = (⟨0, by omega⟩, ⟨n - 1 - p.2.val, by omega⟩) := by
      ext <;> simp [q27, q61, hi0]
    exact no_top_edge_iso_zero_base hn hs'
      (j := n - 1 - p.2.val) (by omega) (by omega)
      (hfp ▸ hp0') (fun q hq => hall' q (hfp.symm ▸ hq))

private lemma no_horiz_edge_iso_zero {n : ℕ} (hn : 7 ≤ n) {s : Finset (Pt n)}
    (hs : q11 n s) {p : Pt n}
    (hi : p.1.val = 0 ∨ p.1.val = n - 1) (hj : 0 < p.2.val ∧ p.2.val < n - 1)
    (hps : p ∉ s) (hall : ∀ q : Pt n, Adj p q → q ∈ s) : False := by
  rcases hi with hi0 | hin1
  · exact no_top_edge_iso_zero hn hs hi0 hj hps hall
  · have hs' := validOnesCorners_flipR (by omega) hs
    have hp0' : q15 p ∉ q8 (q38 n) s := by
      simpa [q8, q38, q15, q6] using hps
    have hall' : ∀ q : Pt n, Adj (q15 p) q → q ∈ q8 (q38 n) s := by
      intro q hadj
      have hadj0 : Adj p (q15 q) := by
        rw [← adj_flipR]; simpa [q15, q6] using hadj
      simpa [q8, q38, q15, q6] using hall (q15 q) hadj0
    exact no_top_edge_iso_zero hn hs'
      (by simp [q15, q61, hin1]) (by simpa [q15] using hj) hp0' hall'

lemma validFull_iff_onesCorners {n : ℕ} (hn : 7 ≤ n) (s : Finset (Pt n)) :
    ValidFull n s ↔ q11 n s := by
  constructor
  · rintro ⟨hw, hg⟩
    refine ⟨hw, fun p hp => ?_, fun p _ hp => ?_⟩
    · obtain ⟨q, hadj, hiff⟩ := hg p; exact ⟨q, hiff.mpr hp, hadj⟩
    · obtain ⟨q, hadj, hiff⟩ := hg p; exact ⟨q, hadj, fun hq => hp (hiff.mp hq)⟩
  · rintro hs
    refine ⟨hs.1, fun p => ?_⟩
    by_cases hps : p ∈ s
    · obtain ⟨q, hqs, hadj⟩ := hs.2.1 p hps
      exact ⟨q, hadj, iff_of_true hqs hps⟩
    · by_cases hcor : q99 n p
      · obtain ⟨q, hadj, hq⟩ := hs.2.2 p hcor hps
        exact ⟨q, hadj, iff_of_false hq hps⟩
      · by_contra hno
        have hall : ∀ q : Pt n, Adj p q → q ∈ s := by
          intro q hadj; by_contra hq; exact hno ⟨q, hadj, iff_of_false hq hps⟩
        have hp1 := p.1.isLt; have hp2 := p.2.isLt
        by_cases hi_in : 0 < p.1.val ∧ p.1.val < n - 1
        · by_cases hj_in : 0 < p.2.val ∧ p.2.val < n - 1
          · exact no_interior_iso_zero hn hs hi_in hj_in hps hall
          · have hs' := q80 hs
            have hp0' : q47 p ∉ q8 (q31 n) s := by
              simpa [q8, q31, q47] using hps
            have hall' : ∀ q : Pt n, Adj (q47 p) q → q ∈ q8 (q31 n) s := by
              intro q hadj
              have hadj0 : Adj p (q47 q) := adj_swap.mp (by simpa [q47] using hadj)
              simpa [q8, q31, q47] using hall (q47 q) hadj0
            exact no_horiz_edge_iso_zero hn hs'
              (by simp [q47]; omega) (by simpa [q47] using hi_in) hp0' hall'
        · have hj_in : 0 < p.2.val ∧ p.2.val < n - 1 := by
            simp only [q99] at hcor; omega
          exact no_horiz_edge_iso_zero hn hs (by omega) hj_in hps hall

/-! ### Active middle row/column bound `k + l ≤ 8` -/

def q21 (n : ℕ) (s : Finset (Pt n)) : Finset (Fin (n - 6)) :=
  univ.filter fun u : Fin (n - 6) => ∃ j : Fin n, (⟨3 + u.val, by omega⟩, j) ∈ s

def q22 (n : ℕ) (s : Finset (Pt n)) : Finset (Fin (n - 6)) :=
  univ.filter fun v : Fin (n - 6) => ∃ i : Fin n, (i, ⟨3 + v.val, by omega⟩) ∈ s

lemma active_sum_le_eight {n : ℕ} (hn : 6 ≤ n) {s : Finset (Pt n)}
    (hw : ∀ r ≤ 3, ∀ t ≤ 3, (q17 n r t ∩ s).card = 4) :
    (q21 n s).card + (q22 n s).card ≤ 8 := by
  let wtR (i : Fin n) : ℕ := if 3 ≤ i.val ∧ i.val < n - 3 then 2 else 1
  let wtC (j : Fin n) : ℕ := if 3 ≤ j.val ∧ j.val < n - 3 then 2 else 1
  have hwt_sum : ∑ p ∈ s, wtR p.1 * wtC p.2 = 16 := by
    have h00 := hw 0 (by omega) 0 (by omega)
    have h03 := hw 0 (by omega) 3 (by omega)
    have h30 := hw 3 (by omega) 0 (by omega)
    have h33 := hw 3 (by omega) 3 (by omega)
    have hcard_ind (r t : ℕ) : (q17 n r t ∩ s).card =
        ∑ p ∈ s, if p ∈ q17 n r t then 1 else 0 := by
      rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
    rw [hcard_ind] at h00 h03 h30 h33
    have hpt (p : Pt n) : wtR p.1 * wtC p.2 =
        (if p ∈ q17 n 0 0 then 1 else 0) + (if p ∈ q17 n 0 3 then 1 else 0) +
        (if p ∈ q17 n 3 0 then 1 else 0) + (if p ∈ q17 n 3 3 then 1 else 0) := by
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      simp only [wtR, wtC, q17, mem_filter, mem_univ, true_and]
      by_cases hr1 : p.1.val < n - 3 <;> by_cases hr2 : 3 ≤ p.1.val <;>
        by_cases hc1 : p.2.val < n - 3 <;> by_cases hc2 : 3 ≤ p.2.val <;>
        simp [hr1, hr2, hc1, hc2, show 3 + (n - 3) = n by omega] <;> omega
    calc ∑ p ∈ s, wtR p.1 * wtC p.2
      _ = ∑ p ∈ s, ((if p ∈ q17 n 0 0 then 1 else 0) + (if p ∈ q17 n 0 3 then 1 else 0) +
            (if p ∈ q17 n 3 0 then 1 else 0) + (if p ∈ q17 n 3 3 then 1 else 0)) :=
          sum_congr rfl fun p _ => hpt p
      _ = (∑ p ∈ s, if p ∈ q17 n 0 0 then 1 else 0) +
          (∑ p ∈ s, if p ∈ q17 n 0 3 then 1 else 0) +
          (∑ p ∈ s, if p ∈ q17 n 3 0 then 1 else 0) +
          (∑ p ∈ s, if p ∈ q17 n 3 3 then 1 else 0) := by
          simp only [sum_add_distrib]
      _ = 16 := by omega
  let sMidR := s.filter fun p => 3 ≤ p.1.val ∧ p.1.val < n - 3
  let sMidC := s.filter fun p => 3 ≤ p.2.val ∧ p.2.val < n - 3
  have hcardR : (q21 n s).card ≤ sMidR.card := by
    by_cases hm6 : n = 6
    · subst hm6; simp [q21]
    · let f : Pt n → Fin (n - 6) := fun p =>
        if _ : 3 ≤ p.1.val ∧ p.1.val < n - 3 then ⟨p.1.val - 3, by omega⟩ else ⟨0, by omega⟩
      have f_surj : q21 n s ⊆ sMidR.image f := by
        intro u hu
        have hu_lt := u.isLt
        simp only [q21, mem_filter, mem_univ, true_and] at hu
        obtain ⟨j, hj⟩ := hu
        refine mem_image.mpr ⟨(⟨3 + u.val, by omega⟩, j), ?_, ?_⟩
        · simp only [sMidR, mem_filter]; exact ⟨hj, by omega, by omega⟩
        · ext; simp [f, show 3 ≤ 3 + u.val ∧ 3 + u.val < n - 3 by omega]
      exact (card_le_card f_surj).trans card_image_le
  have hcardC : (q22 n s).card ≤ sMidC.card := by
    by_cases hm6 : n = 6
    · subst hm6; simp [q22]
    · let f : Pt n → Fin (n - 6) := fun p =>
        if _ : 3 ≤ p.2.val ∧ p.2.val < n - 3 then ⟨p.2.val - 3, by omega⟩ else ⟨0, by omega⟩
      have f_surj : q22 n s ⊆ sMidC.image f := by
        intro v hv
        have hv_lt := v.isLt
        simp only [q22, mem_filter, mem_univ, true_and] at hv
        obtain ⟨i, hi⟩ := hv
        refine mem_image.mpr ⟨(i, ⟨3 + v.val, by omega⟩), ?_, ?_⟩
        · simp only [sMidC, mem_filter]; exact ⟨hi, by omega, by omega⟩
        · ext; simp [f, show 3 ≤ 3 + v.val ∧ 3 + v.val < n - 3 by omega]
      exact (card_le_card f_surj).trans card_image_le
  have hineq : 2 * sMidR.card + 2 * sMidC.card ≤ ∑ p ∈ s, wtR p.1 * wtC p.2 := by
    have h1 : 2 * sMidR.card = ∑ p ∈ s, if 3 ≤ p.1.val ∧ p.1.val < n - 3 then 2 else 0 := by
      simp only [sMidR, card_eq_sum_ones, sum_filter, mul_sum, mul_ite, mul_one, mul_zero]
    have h2 : 2 * sMidC.card = ∑ p ∈ s, if 3 ≤ p.2.val ∧ p.2.val < n - 3 then 2 else 0 := by
      simp only [sMidC, card_eq_sum_ones, sum_filter, mul_sum, mul_ite, mul_one, mul_zero]
    rw [h1, h2, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    simp only [wtR, wtC]
    split_ifs <;> omega
  omega


/-! ### Axis lifting via `q10 : ℕ → ℕ` and gap vectors -/

def q10 (n k : ℕ) (e : Fin k ↪o Fin (n - 6)) (x : ℕ) : ℕ :=
  if hx1 : x < 3 then x
  else if hx2 : x < 3 + k then 3 + (e ⟨x - 3, by omega⟩).val
  else n - 3 + (x - (3 + k))

lemma liftVal_lt {n k : ℕ} (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6)) {x : ℕ} (hx : x < 6 + k) :
    q10 n k e x < n := by
  unfold q10
  split_ifs with h1 h2
  · omega
  · have := (e ⟨x - 3, by omega⟩).isLt; omega
  · omega

def q84 (n k : ℕ) (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6)) (x : Fin (6 + k)) : Fin n :=
  ⟨q10 n k e x.val, liftVal_lt hn e x.isLt⟩

lemma q74 {n k : ℕ} (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6))
    {a b : ℕ} (hab : a < b) (hb : b < 6 + k) :
    q10 n k e a < q10 n k e b := by
  unfold q10
  split_ifs with ha1 hb1 hb2 ha2
  · omega
  · omega
  · omega
  · omega
  · have hlt : (⟨a - 3, by omega⟩ : Fin k) < ⟨b - 3, by omega⟩ := by
      simp [Fin.lt_def]; omega
    have := e.strictMono hlt
    simp only [Fin.lt_def] at this; omega
  · have := (e ⟨a - 3, by omega⟩).isLt; omega
  · omega
  · omega
  · omega

lemma q82 {n k : ℕ} (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6)) :
    StrictMono (q84 n k hn e) :=
  fun _ b hab => q74 hn e hab b.isLt

def q14 (n k : ℕ) (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6)) : Fin (6 + k) ↪o Fin n :=
  OrderEmbedding.ofStrictMono (q84 n k hn e) (q82 hn e)

def q66 (m k : ℕ) (e : Fin k ↪o Fin m) (g : ℕ) : ℕ :=
  (if h : g < k then (e ⟨g, h⟩).val else m) -
  (if _ : g = 0 then 0 else if h1 : g - 1 < k then (e ⟨g - 1, h1⟩).val + 1 else 0)

def q34 (m k : ℕ) (e : Fin k ↪o Fin m) (g : Fin (k + 1)) : ℕ :=
  q66 m k e g.val

lemma q63 {n k : ℕ} (hn : 6 ≤ n) (e : Fin k ↪o Fin (n - 6))
    (x y : Fin (6 + k)) :
    (q84 n k hn e x).val + 1 = (q84 n k hn e y).val ↔
      x.val + 1 = y.val ∧
        (∀ g : Fin (k + 1), x.val = 2 + g.val → q34 (n - 6) k e g = 0) := by
  have hx := x.isLt; have hy := y.isLt
  simp only [q84]
  constructor
  · intro hcon
    have hxy : x.val < y.val := by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
      · rw [heq] at hcon; omega
      · have := q74 hn e hlt hx; omega
    have hxy1 : x.val + 1 = y.val := by
      by_contra hne
      have h1 := q74 hn e (show x.val < x.val + 1 by omega) (by omega)
      have h2 := q74 hn e (show x.val + 1 < y.val by omega) hy
      omega
    refine ⟨hxy1, fun g hxg => ?_⟩
    have hg := g.isLt
    simp only [q34, q66]
    by_cases hg0 : g.val = 0
    · by_cases hgk : g.val < k
      · have hy_val : q10 n k e y.val = 3 + (e ⟨g.val, hgk⟩).val := by
          unfold q10
          rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
        have hx_val : q10 n k e x.val = 2 := by
          unfold q10; rw [dif_pos (by omega)]; omega
        rw [hx_val, hy_val] at hcon
        rw [dif_pos hgk, dif_pos hg0]
        omega
      · have hy_val : q10 n k e y.val = n - 3 := by
          unfold q10; rw [dif_neg (by omega), dif_neg (by omega)]; omega
        have hx_val : q10 n k e x.val = 2 := by
          unfold q10; rw [dif_pos (by omega)]; omega
        rw [hx_val, hy_val] at hcon
        rw [dif_neg hgk, dif_pos hg0]
        omega
    · have hg1k : g.val - 1 < k := by omega
      have hx_val : q10 n k e x.val = 3 + (e ⟨g.val - 1, hg1k⟩).val := by
        unfold q10; rw [dif_neg (by omega), dif_pos (by omega)]
        exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
      by_cases hgk : g.val < k
      · have hy_val : q10 n k e y.val = 3 + (e ⟨g.val, hgk⟩).val := by
          unfold q10; rw [dif_neg (by omega), dif_pos (by omega)]
          exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
        rw [hx_val, hy_val] at hcon
        rw [dif_pos hgk, dif_neg hg0, dif_pos hg1k]
        omega
      · have hy_val : q10 n k e y.val = n - 3 := by
          unfold q10; rw [dif_neg (by omega), dif_neg (by omega)]; omega
        rw [hx_val, hy_val] at hcon
        rw [dif_neg hgk, dif_neg hg0, dif_pos hg1k]
        omega
  · rintro ⟨hxy1, hgap⟩
    by_cases hx01 : x.val < 2
    · unfold q10; rw [dif_pos (by omega), dif_pos (by omega)]; omega
    · by_cases hx_hi : 3 + k ≤ x.val
      · unfold q10
        rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; omega
      · let g : Fin (k + 1) := ⟨x.val - 2, by omega⟩
        have hg0_eq := hgap g (by simp [g]; omega)
        simp only [q34, q66, g] at hg0_eq
        by_cases hg0 : x.val - 2 = 0
        · have hx_val : q10 n k e x.val = 2 := by
            unfold q10; rw [dif_pos (by omega)]; omega
          rw [hx_val]
          by_cases hgk : x.val - 2 < k
          · rw [dif_pos hgk, dif_pos hg0] at hg0_eq
            have hy_val : q10 n k e y.val = 3 + (e ⟨x.val - 2, hgk⟩).val := by
              unfold q10; rw [dif_neg (by omega), dif_pos (by omega)]
              exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
            rw [hy_val]; omega
          · rw [dif_neg hgk, dif_pos hg0] at hg0_eq
            have hy_val : q10 n k e y.val = n - 3 := by
              unfold q10; rw [dif_neg (by omega), dif_neg (by omega)]; omega
            rw [hy_val]; omega
        · have hg1k : x.val - 2 - 1 < k := by omega
          have hx_val : q10 n k e x.val = 3 + (e ⟨x.val - 2 - 1, hg1k⟩).val := by
            unfold q10; rw [dif_neg (by omega), dif_pos (by omega)]
            exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
          rw [hx_val]
          by_cases hgk : x.val - 2 < k
          · rw [dif_pos hgk, dif_neg hg0, dif_pos hg1k] at hg0_eq
            have hmono : (e ⟨x.val - 2 - 1, hg1k⟩).val < (e ⟨x.val - 2, hgk⟩).val :=
              e.strictMono (by simp [Fin.lt_def]; omega)
            have hy_val : q10 n k e y.val = 3 + (e ⟨x.val - 2, hgk⟩).val := by
              unfold q10; rw [dif_neg (by omega), dif_pos (by omega)]
              exact congrArg (fun u => 3 + (e u).val) (Fin.ext (by dsimp; omega))
            rw [hy_val]; omega
          · rw [dif_neg hgk, dif_neg hg0, dif_pos hg1k] at hg0_eq
            have he_lt := (e ⟨x.val - 2 - 1, hg1k⟩).isLt
            have hy_val : q10 n k e y.val = n - 3 := by
              unfold q10; rw [dif_neg (by omega), dif_neg (by omega)]; omega
            rw [hy_val]; omega

/-! ### Bijection between `Fin k ↪o Fin m` and gap vectors -/

def q44 {k : ℕ} (g : Fin (k + 1) → ℕ) (u : ℕ) : ℕ :=
  u + ∑ i : Fin (k + 1), if i.val ≤ u then g i else 0

lemma gapCoordVal_lt {m k : ℕ} (_hkm : k ≤ m) (g : Fin (k + 1) → ℕ)
    (hg : ∑ i, g i = m - k) {u : ℕ} (hu : u < k) :
    q44 g u < m := by
  unfold q44
  have hsub : ∑ i : Fin (k + 1), (if i.val ≤ u then g i else 0) ≤ ∑ i, g i :=
    sum_le_sum fun i _ => by split_ifs <;> omega
  omega

lemma gapCoordVal_strictMono {k : ℕ} (g : Fin (k + 1) → ℕ) {a b : ℕ} (hab : a < b) :
    q44 g a < q44 g b := by
  unfold q44
  have hle : ∑ i : Fin (k + 1), (if i.val ≤ a then g i else 0) ≤
      ∑ i : Fin (k + 1), (if i.val ≤ b then g i else 0) :=
    sum_le_sum fun i _ => by split_ifs <;> omega
  omega

def q122 {m k : ℕ} (hkm : k ≤ m) (g : Fin (k + 1) → ℕ) (hg : ∑ i, g i = m - k) :
    Fin k ↪o Fin m :=
  OrderEmbedding.ofStrictMono
    (fun u : Fin k => ⟨q44 g u.val, gapCoordVal_lt hkm g hg u.isLt⟩)
    (fun _ _ hab => gapCoordVal_strictMono g hab)

@[simp] lemma embOfGaps_val {m k : ℕ} (hkm : k ≤ m) (g : Fin (k + 1) → ℕ)
    (hg : ∑ i, g i = m - k) (u : Fin k) :
    (q122 hkm g hg u).val = q44 g u.val := rfl

private lemma emb_id_le {m k : ℕ} (e : Fin k ↪o Fin m) :
    ∀ r (hr : r < k), r ≤ (e ⟨r, hr⟩).val := by
  intro r
  induction r with
  | zero => intro _; omega
  | succ r ih =>
    intro hr
    have h1 := ih (by omega)
    have h2 : (e ⟨r, by omega⟩).val < (e ⟨r + 1, hr⟩).val :=
      e.strictMono (by simp [Fin.lt_def])
    omega

lemma seamGap_sum {m k : ℕ} (e : Fin k ↪o Fin m) :
    ∑ i : Fin (k + 1), q34 m k e i = m - k := by
  have hkm : k ≤ m := by
    have := Fintype.card_le_of_injective e e.injective; simpa using this
  unfold q34
  rw [Fin.sum_univ_eq_sum_range (q66 m k e)]
  suffices htel : ∀ r ≤ k,
      (∑ t ∈ range (r + 1), q66 m k e t) =
        (if hr : r < k then (e ⟨r, hr⟩).val else m) - r by
    simpa [Nat.lt_irrefl] using htel k le_rfl
  intro r hr
  induction r with
  | zero =>
    simp [q66]
  | succ r ih =>
    rw [sum_range_succ, ih (by omega)]
    have hrk : r < k := by omega
    have hle_r : r ≤ (e ⟨r, hrk⟩).val := emb_id_le e r hrk
    rw [dif_pos hrk]
    unfold q66
    simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, hrk]
    by_cases hr1k : r + 1 < k
    · rw [dif_pos hr1k]
      have hlt : (e ⟨r, hrk⟩).val < (e ⟨r + 1, hr1k⟩).val :=
        e.strictMono (by simp [Fin.lt_def])
      omega
    · rw [dif_neg hr1k]
      have hlt := (e ⟨r, hrk⟩).isLt
      omega

lemma seamGap_embOfGaps {m k : ℕ} (hkm : k ≤ m) (g : Fin (k + 1) → ℕ)
    (hg : ∑ i, g i = m - k) :
    q34 m k (q122 hkm g hg) = g := by
  ext x
  have hx := x.isLt
  simp only [q34, q66, embOfGaps_val]
  by_cases hx0 : x.val = 0
  · by_cases hxk : x.val < k
    · rw [dif_pos hxk, dif_pos hx0, tsub_zero]
      simp only [q44, hx0, zero_add]
      have hsum0 : (∑ i : Fin (k + 1), if i.val ≤ 0 then g i else 0) = g ⟨0, by omega⟩ := by
        rw [← sum_filter]
        have hf : univ.filter (fun i : Fin (k + 1) => i.val ≤ 0) = {⟨0, by omega⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hf, sum_singleton]
      rw [hsum0]; exact congrArg g (Fin.ext hx0.symm)
    · rw [dif_neg hxk, dif_pos hx0, tsub_zero]
      have hk0 : k = 0 := by omega
      subst hk0
      have hsum0 : g ⟨0, by omega⟩ = m := by simpa [Fin.sum_univ_one] using hg
      rw [← hsum0]; exact congrArg g (Fin.ext hx0.symm)
  · have hx1k : x.val - 1 < k := by omega
    by_cases hxk : x.val < k
    · rw [dif_pos hxk, dif_neg hx0, dif_pos hx1k]
      simp only [q44]
      have hdiff : (∑ i : Fin (k + 1), if i.val ≤ x.val then g i else 0) =
          (∑ i : Fin (k + 1), if i.val ≤ x.val - 1 then g i else 0) + g x := by
        have hpt : ∀ i : Fin (k + 1),
            (if i.val ≤ x.val then g i else 0) =
              (if i.val ≤ x.val - 1 then g i else 0) + (if i = x then g x else 0) := by
          intro i
          by_cases hix : i = x
          · subst hix; simp [show ¬ i.val ≤ i.val - 1 by omega]
          · have hne_v : i.val ≠ x.val := fun h => hix (Fin.ext h)
            simp [hix]; split_ifs <;> omega
        simp_rw [hpt]; rw [sum_add_distrib, sum_ite_eq' univ x]; simp
      rw [hdiff]; omega
    · rw [dif_neg hxk, dif_neg hx0, dif_pos hx1k]
      simp only [q44]
      have hall : (∑ i : Fin (k + 1), if i.val ≤ x.val - 1 then g i else 0) + g x = m - k := by
        rw [← hg]
        have hpt : ∀ i : Fin (k + 1),
            g i = (if i.val ≤ x.val - 1 then g i else 0) + (if i = x then g x else 0) := by
          intro i
          by_cases hix : i = x
          · subst hix; simp [show ¬ i.val ≤ i.val - 1 by omega]
          · have hi_lt := i.isLt
            have hne_v : i.val ≠ x.val := fun h => hix (Fin.ext h)
            simp [hix, show i.val ≤ x.val - 1 by omega]
        conv_rhs => rw [sum_congr rfl fun i _ => hpt i]
        rw [sum_add_distrib, sum_ite_eq' univ x]; simp
      omega

lemma embOfGaps_seamGap {m k : ℕ} (hkm : k ≤ m) (e : Fin k ↪o Fin m) :
    q122 hkm (q34 m k e) (seamGap_sum e) = e := by
  ext u
  rw [embOfGaps_val]
  suffices hpref : ∀ r (hr : r < k), q44 (q34 m k e) r = (e ⟨r, hr⟩).val from
    hpref u.val u.isLt
  intro r hr
  unfold q44
  induction r with
  | zero =>
    have hsum0 : (∑ i : Fin (k + 1), if i.val ≤ 0 then q34 m k e i else 0) =
        q34 m k e ⟨0, by omega⟩ := by
      rw [← sum_filter]
      have hf : univ.filter (fun i : Fin (k + 1) => i.val ≤ 0) = {⟨0, by omega⟩} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
      rw [hf, sum_singleton]
    rw [hsum0]
    simp [q34, q66, hr]
  | succ r ih =>
    let idx1 : Fin (k + 1) := ⟨r + 1, by omega⟩
    have hsplit : (∑ i : Fin (k + 1), if i.val ≤ r + 1 then q34 m k e i else 0) =
        (∑ i : Fin (k + 1), if i.val ≤ r then q34 m k e i else 0) +
          q34 m k e idx1 := by
      have hpt : ∀ i : Fin (k + 1),
          (if i.val ≤ r + 1 then q34 m k e i else 0) =
            (if i.val ≤ r then q34 m k e i else 0) +
              (if i = idx1 then q34 m k e idx1 else 0) := by
        intro i
        by_cases hix : i = idx1
        · subst hix; simp [idx1]
        · have hne : i.val ≠ r + 1 := fun h => hix (Fin.ext h)
          simp [hix]; split_ifs <;> omega
      simp_rw [hpt]; rw [sum_add_distrib, sum_ite_eq' univ idx1]; simp
    rw [hsplit]
    have ih0 := ih (by omega)
    have hlt : (e ⟨r, by omega⟩).val < (e ⟨r + 1, hr⟩).val :=
      e.strictMono (by simp [Fin.lt_def])
    have hsg : q34 m k e idx1 = (e ⟨r + 1, hr⟩).val - ((e ⟨r, by omega⟩).val + 1) := by
      simp [q34, q66, idx1, hr, show r < k by omega]
    rw [hsg]; omega

/-! ### Stars-and-bars count `q45` via bounded vectors `Fin r → Fin (B + 1)` -/

def binom : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private lemma binom_lt : ∀ {n k : ℕ}, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, _ + 1, h => by
    rw [binom, binom_lt (by omega), binom_lt (by omega)]

private lemma binom_self : ∀ n : ℕ, binom n n = 1
  | 0 => rfl
  | n + 1 => by simp [binom, binom_self n, binom_lt (Nat.lt_succ_self n)]

def q45 (S z : ℕ) : ℕ :=
  match z with
  | 0 => if S = 0 then 1 else 0
  | zp + 1 => if S < zp + 1 then 0 else binom (S - 1) zp

private lemma filter_succ_card {r : ℕ} (P : Fin (r + 1) → Bool) :
    (univ.filter fun i : Fin (r + 1) => P i = true).card =
      (if P 0 = true then 1 else 0) + (univ.filter fun i : Fin r => P i.succ = true).card := by
  rw [card_eq_sum_ones, card_eq_sum_ones, sum_filter, sum_filter, Fin.sum_univ_succ]

lemma posVec_card (r S : ℕ) (P : Fin r → Bool) :
    Nat.card { g : Fin r → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P i } =
      q45 S (univ.filter fun i => P i = true).card := by
  -- First note every such subtype is Finite via embedding into Fin r → Fin (S + 1)
  have mkFin : ∀ {n T : ℕ} (Q : Fin n → Bool),
      Finite { g : Fin n → ℕ // (∑ i, g i = T) ∧ ∀ i, decide (0 < g i) = Q i } := by
    intro n T Q
    refine Finite.of_injective
      (f := fun (x : { g : Fin n → ℕ // (∑ i, g i = T) ∧ ∀ i, decide (0 < g i) = Q i })
          (i : Fin n) => (⟨x.1 i, by
            have := single_le_sum (f := x.1) (fun _ _ => Nat.zero_le _) (mem_univ i)
            omega⟩ : Fin (T + 1))) ?_
    intro x y hxy
    ext i
    exact congrArg Fin.val (congrFun hxy i)
  suffices hind : ∀ tot r S (h : r + S ≤ tot) (P : Fin r → Bool),
      Nat.card { g : Fin r → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P i } =
        q45 S (univ.filter fun i => P i = true).card from
    hind (r + S) r S le_rfl P
  intro tot
  induction tot with
  | zero =>
    intro r S h P
    have hr0 : r = 0 := by omega
    have hS0 : S = 0 := by omega
    subst hr0 hS0
    simp only [q45, filter_eq_empty_iff.mpr (fun i _ => Fin.elim0 i), card_empty, ↓reduceIte]
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨Fin.elim0, by simp, fun i => Fin.elim0 i⟩, fun ⟨g, _⟩ => Subtype.ext ?_⟩
    ext i; exact Fin.elim0 i
  | succ tot ih =>
    intro r S h P
    cases r with
    | zero =>
      simp only [q45, filter_eq_empty_iff.mpr (fun i _ => Fin.elim0 i), card_empty]
      split_ifs with hS0
      · subst hS0
        rw [Nat.card_eq_one_iff_exists]
        refine ⟨⟨Fin.elim0, by simp, fun i => Fin.elim0 i⟩, fun ⟨g, _⟩ => Subtype.ext ?_⟩
        ext i; exact Fin.elim0 i
      · rw [Nat.card_eq_zero]
        refine Or.inl ⟨fun ⟨g, hg, _⟩ => hS0 ?_⟩
        simpa using hg.symm
    | succ r =>
      let P' : Fin r → Bool := fun i => P i.succ
      have hcard_base := filter_succ_card P
      by_cases hP0 : P 0 = true
      · have hcardP : (univ.filter fun i : Fin (r + 1) => P i = true).card =
            (univ.filter fun i : Fin r => P' i = true).card + 1 := by
          rw [hcard_base, if_pos hP0, add_comm]
        cases S with
        | zero =>
          rw [hcardP]
          set z' := (univ.filter fun i : Fin r => P' i = true).card
          have hwf : q45 0 (z' + 1) = 0 := by simp [q45]
          rw [hwf, Nat.card_eq_zero]
          refine Or.inl ⟨fun ⟨g, hg, hp⟩ => ?_⟩
          have hg0 : 0 < g 0 := of_decide_eq_true ((hp 0).trans hP0)
          have hle : g 0 ≤ ∑ i : Fin (r + 1), g i :=
            single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0)
          omega
        | succ S =>
          let T := { g : Fin (r + 1) → ℕ // (∑ i, g i = S + 1) ∧ ∀ i, decide (0 < g i) = P i }
          let T1 := { g : Fin r → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P' i }
          let T2 := { g : Fin (r + 1) → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P i }
          have : Finite T1 := mkFin P'
          have : Finite T2 := mkFin P
          have hequiv : T ≃ T1 ⊕ T2 :=
            { toFun := fun ⟨g, hsum, hp⟩ =>
                if hg1 : g 0 = 1 then
                  Sum.inl ⟨fun i => g i.succ, by
                    rw [Fin.sum_univ_succ, hg1] at hsum
                    change ∑ i : Fin r, g i.succ = S; omega,
                    fun i => hp i.succ⟩
                else
                  Sum.inr ⟨Fin.cons (g 0 - 1) (fun i => g i.succ), by
                    have hg0_pos : 0 < g 0 := of_decide_eq_true ((hp 0).trans hP0)
                    rw [Fin.sum_univ_succ] at hsum ⊢
                    simp only [Fin.cons_zero, Fin.cons_succ]
                    change g 0 - 1 + ∑ i : Fin r, g i.succ = S; omega,
                    fun i => by
                      have hg0_pos : 0 < g 0 := of_decide_eq_true ((hp 0).trans hP0)
                      cases i using Fin.cases with
                      | zero => simp [Fin.cons_zero, hP0]; omega
                      | succ j => simpa [Fin.cons_succ] using hp j.succ⟩
              invFun := fun s => match s with
                | Sum.inl ⟨g', hsum', hp'⟩ =>
                  ⟨Fin.cons 1 g', by rw [Fin.sum_univ_succ]; simp [hsum']; omega, fun i => by
                    cases i using Fin.cases with
                    | zero => simp [hP0]
                    | succ j => simpa using hp' j⟩
                | Sum.inr ⟨g'', hsum'', hp''⟩ =>
                  ⟨Fin.cons (g'' 0 + 1) (fun i => g'' i.succ), by
                    rw [Fin.sum_univ_succ] at hsum'' ⊢
                    simp only [Fin.cons_zero, Fin.cons_succ]
                    change g'' 0 + 1 + ∑ i : Fin r, g'' i.succ = S + 1; omega, fun i => by
                    cases i using Fin.cases with
                    | zero => simp [hP0]
                    | succ j => simpa using hp'' j.succ⟩
              left_inv := fun ⟨g, hsum, hp⟩ => by
                have hg0_pos : 0 < g 0 := of_decide_eq_true ((hp 0).trans hP0)
                dsimp only
                split_ifs with hg1
                · ext i; cases i using Fin.cases <;> simp [hg1]
                · ext i; cases i using Fin.cases <;> simp; omega
              right_inv := fun s => by
                rcases s with ⟨g', hsum', hp'⟩ | ⟨g'', hsum'', hp''⟩
                · dsimp only
                  simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceDIte]
                · have hg0_pos : 0 < g'' 0 := of_decide_eq_true ((hp'' 0).trans hP0)
                  have hne1 : g'' 0 + 1 ≠ 1 := by omega
                  dsimp only
                  simp only [Fin.cons_zero, Fin.cons_succ]
                  rw [dif_neg hne1]
                  congr 1; ext i; cases i using Fin.cases <;> simp }
          have hcard_sum : Nat.card T = Nat.card T1 + Nat.card T2 := by
            rw [Nat.card_congr hequiv, Nat.card_sum]
          change Nat.card T = _
          rw [hcard_sum, ih r S (by omega) P', ih (r + 1) S (by omega) P, hcardP]
          set z' := (univ.filter fun i : Fin r => P' i = true).card
          cases z' with
          | zero =>
            cases S with
            | zero => simp [q45, binom]
            | succ S' => simp [q45, binom]
          | succ zp =>
            cases S with
            | zero => simp [q45]
            | succ S' =>
              simp only [q45, Nat.add_sub_cancel]
              by_cases h1 : S' + 1 < zp + 1
              · rw [if_pos h1, if_pos (by omega), if_pos (by omega)]
              · by_cases h2 : S' = zp
                · subst h2
                  simp only [lt_self_iff_false, ↓reduceIte, Nat.lt_add_one, add_zero, binom_self]
                · rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
                  simp [binom]
      · have hP0_f : P 0 = false := eq_false_of_ne_true hP0
        have hcardP : (univ.filter fun i : Fin (r + 1) => P i = true).card =
            (univ.filter fun i : Fin r => P' i = true).card := by
          rw [hcard_base, if_neg hP0, zero_add]
        let T := { g : Fin (r + 1) → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P i }
        let T1 := { g : Fin r → ℕ // (∑ i, g i = S) ∧ ∀ i, decide (0 < g i) = P' i }
        have hequiv : T ≃ T1 :=
          { toFun := fun ⟨g, hsum, hp⟩ =>
              ⟨fun i => g i.succ, by
                have hg0 : g 0 = 0 := by have := (hp 0).trans hP0_f; simpa using this
                rw [Fin.sum_univ_succ, hg0, zero_add] at hsum; exact hsum,
                fun i => hp i.succ⟩
            invFun := fun ⟨g', hsum', hp'⟩ =>
              ⟨Fin.cons 0 g', by rw [Fin.sum_univ_succ]; simp [hsum'], fun i => by
                cases i using Fin.cases with
                | zero => simp [hP0_f]
                | succ j => simpa using hp' j⟩
            left_inv := fun ⟨g, hsum, hp⟩ => by
              have hg0 : g 0 = 0 := by have := (hp 0).trans hP0_f; simpa using this
              ext i; cases i using Fin.cases <;> simp [hg0]
            right_inv := fun ⟨g', _, _⟩ => by ext i; simp }
        change Nat.card T = _
        rw [Nat.card_congr hequiv, ih r S (by omega) P', hcardP]


def M8 : Nat := 0x8888888888888888
def M3 : Nat := 0x3333333333333333
def q93 : Nat := 0x4444444444444444
def MASK64 : Nat := 0xFFFFFFFFFFFFFFFF

def q32 {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | p + 1 => k (p + 1)

def q85 : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc =>
    match x with
    | 0 => q85 xs (0 :: acc)
    | p + 1 => q85 xs ((p + 1) :: acc)

def withNatList {α : Type} (xs : List Nat) (k : List Nat → α) : α :=
  match q85 (q85 xs []) [] with
  | [] => k []
  | h :: t => k (h :: t)

def q94 : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | (a, b) :: xs, acc =>
    q32 a fun a1 =>
    q32 b fun b1 =>
    q94 xs ((a1, b1) :: acc)

def q100 {α : Type} (xs : List (Nat × Nat)) (k : List (Nat × Nat) → α) : α :=
  match q94 (q94 xs []) [] with
  | [] => k []
  | h :: t => k (h :: t)

def pop64 (x : Nat) : Nat :=
  q32 (x - ((x >>> 1) &&& 0x5555555555555555)) fun x1 =>
  q32 ((x1 &&& 0x3333333333333333) + ((x1 >>> 2) &&& 0x3333333333333333)) fun x2 =>
  q32 ((x2 + (x2 >>> 4)) &&& 0x0F0F0F0F0F0F0F0F) fun x3 =>
  ((x3 * 0x0101010101010101) >>> 56) &&& 0xFF

def q75 (x : Nat) : Nat :=
  q32 (x >>> 64) fun hi =>
  match Nat.beq hi 0 with
  | true => pop64 x
  | false =>
    q32 (x &&& MASK64) fun lo =>
    match Nat.beq lo 0 with
    | true => pop64 hi
    | false => pop64 lo + pop64 hi

def ctz8 (x : Nat) : Nat :=
  match Nat.beq (x &&& 0xF) 0 with
  | true =>
    match Nat.beq (x &&& 0x30) 0 with
    | true => match Nat.beq (x &&& 0x40) 0 with | true => 7 | false => 6
    | false => match Nat.beq (x &&& 0x10) 0 with | true => 5 | false => 4
  | false =>
    match Nat.beq (x &&& 0x3) 0 with
    | true => match Nat.beq (x &&& 0x4) 0 with | true => 3 | false => 2
    | false => match Nat.beq (x &&& 0x1) 0 with | true => 1 | false => 0

def ctz16 (x base : Nat) : Nat :=
  match Nat.beq (x &&& 0xFF) 0 with
  | true => q32 (x >>> 8) fun hi => base + 8 + ctz8 hi
  | false => base + ctz8 x

def ctz64 (x : Nat) : Nat :=
  match Nat.beq (x &&& 0xFFFFFFFF) 0 with
  | true =>
    q32 (x >>> 32) fun hi =>
    match Nat.beq (hi &&& 0xFFFF) 0 with
    | true => q32 (hi >>> 16) fun h2 => ctz16 h2 48
    | false => ctz16 hi 32
  | false =>
    match Nat.beq (x &&& 0xFFFF) 0 with
    | true => q32 (x >>> 16) fun h2 => ctz16 h2 16
    | false => ctz16 x 0

def ctz128 (x : Nat) : Nat :=
  q32 (x &&& MASK64) fun lo =>
  match Nat.beq lo 0 with
  | false => ctz64 lo
  | true => q32 (x >>> 64) fun hi => 64 + ctz64 hi

inductive q23 (α : Type) where
  | leaf : α → q23 α
  | node : q23 α → q23 α → q23 α

def q23.get {α : Type} (dflt : α) : Nat → q23 α → Nat → α
  | _, .leaf v, _ => v
  | 0, .node _ _, _ => dflt
  | d + 1, .node l r, idx =>
    match Nat.beq (idx &&& 1) 0 with
    | true => q32 (idx >>> 1) fun idx1 => q23.get dflt d l idx1
    | false => q32 (idx >>> 1) fun idx1 => q23.get dflt d r idx1

def q59 {α : Type} (f : Nat → α) : Nat → Nat → Nat → q23 α
  | 0, base, _ => .leaf (f base)
  | d + 1, base, stride =>
    .node (q59 f d base (stride * 2)) (q59 f d (base + stride) (stride * 2))

def q79 {v : Type} (dflt : v) (fv : v → Bool × v) : q23 v → Bool × q23 v
  | .leaf val =>
    match fv val with
    | (true, val1) => (true, .leaf val1)
    | (false, _) => (false, .leaf dflt)
  | .node l r =>
    match q79 dflt fv l with
    | (false, _) => (false, .leaf dflt)
    | (true, l1) =>
      match q79 dflt fv r with
      | (false, _) => (false, .leaf dflt)
      | (true, r1) => (true, .node l1 r1)

def q53 {v α : Type} (dflt : v) (fv : v → Bool × v) (t : q23 v) (k : q23 v → α) : α :=
  match q79 dflt fv t with
  | (true, t1) => k t1
  | (false, _) => k (.leaf dflt)

def fvNat (x : Nat) : Bool × Nat :=
  match x with | 0 => (true, 0) | p + 1 => (true, p + 1)

def fvPair (p : Nat × Nat) : Bool × (Nat × Nat) :=
  match p with
  | (a, b) =>
    q32 a fun a1 =>
    q32 b fun b1 =>
    (true, (a1, b1))

@[simp] lemma withNat_eq {α : Type} (x : Nat) (k : Nat → α) : q32 x k = k x := by
  cases x <;> rfl

lemma revForceNats_eq (xs acc : List Nat) : q85 xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [q85, ih]

@[simp] lemma withNatList_eq {α : Type} (xs : List Nat) (k : List Nat → α) :
    withNatList xs k = k xs := by
  unfold withNatList; rw [revForceNats_eq, revForceNats_eq]; simp; cases xs <;> rfl

lemma revForcePairs_eq (xs acc : List (Nat × Nat)) : q94 xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p xs ih => rcases p with ⟨a, b⟩; simp [q94, ih]

@[simp] lemma withPairList_eq {α : Type} (xs : List (Nat × Nat)) (k : List (Nat × Nat) → α) :
    q100 xs k = k xs := by
  unfold q100; rw [revForcePairs_eq, revForcePairs_eq]; simp; cases xs <;> rfl

lemma strictArrTree_id {v : Type} (dflt : v) (fv : v → Bool × v)
    (hfv : ∀ x, fv x = (true, x)) (t : q23 v) :
    q79 dflt fv t = (true, t) := by
  induction t with
  | leaf val => simp [q79, hfv]
  | node l r ihl ihr => simp [q79, ihl, ihr]

@[simp] lemma fvNat_eq (x : Nat) : fvNat x = (true, x) := by cases x <;> rfl
@[simp] lemma fvPair_eq (p : Nat × Nat) : fvPair p = (true, p) := by rcases p with ⟨a, b⟩; simp [fvPair]

@[simp] lemma withStrictArrTree_nat {α : Type} (t : q23 Nat) (k : q23 Nat → α) :
    q53 0 fvNat t k = k t := by
  simp [q53, strictArrTree_id 0 fvNat fvNat_eq]

@[simp] lemma withStrictArrTree_pair {α : Type} (t : q23 (Nat × Nat)) (k : q23 (Nat × Nat) → α) :
    q53 (0, 0) fvPair t k = k t := by
  simp [q53, strictArrTree_id (0, 0) fvPair fvPair_eq]

lemma q23.get_buildArrTree {α : Type} (dflt : α) (f : Nat → α) (d base stride idx : Nat)
    (hidx : idx < 2 ^ d) :
    q23.get dflt d (q59 f d base stride) idx = f (base + idx * stride) := by
  induction d generalizing base stride idx with
  | zero =>
    have hi0 : idx = 0 := by omega
    subst hi0; simp [q59, q23.get]
  | succ d ih =>
    simp only [q59, q23.get, withNat_eq]
    have hdiv : idx / 2 < 2 ^ d := by rw [Nat.pow_succ] at hidx; omega
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow _ 1]
    by_cases hm0 : idx % 2 = 0
    · have hidx_eq : idx = 2 * (idx / 2) := by omega
      simp only [hm0, show Nat.beq 0 0 = true from rfl]
      rw [ih base (stride * 2) (idx / 2) hdiv]; congr 1
      conv_rhs => rw [hidx_eq]
      ring
    · have hm1 : idx % 2 = 1 := by omega
      have hidx_eq : idx = 2 * (idx / 2) + 1 := by omega
      simp only [hm1, show Nat.beq 1 0 = false from rfl]
      rw [ih (base + stride) (stride * 2) (idx / 2) hdiv]; congr 1
      conv_rhs => rw [hidx_eq]
      ring

/-! ### Bitwise lemmas: `testBit` of `lo + 2^k * hi`, `q110`, and `pop128_eq` -/

lemma q30 {lo hi k : ℕ} (hlo : lo < 2 ^ k) (j : ℕ) :
    (lo + 2 ^ k * hi).testBit j = if j < k then lo.testBit j else hi.testBit (j - k) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hjk : j < k
  · rw [if_pos hjk]
    have hpow : 2 ^ k * hi = 2 ^ j * (2 ^ (k - j) * hi) := by
      rw [← mul_assoc, ← pow_add, show j + (k - j) = k by omega]
    rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
    have hmod : (lo / 2 ^ j + 2 ^ (k - j) * hi) % 2 = (lo / 2 ^ j) % 2 := by
      have hk1 : 2 ^ (k - j) * hi = 2 * (2 ^ (k - j - 1) * hi) := by
        conv_lhs => rw [show k - j = (k - j - 1) + 1 by omega, pow_succ', mul_assoc]
      rw [hk1, Nat.add_mul_mod_self_left]
    rw [hmod]
  · rw [if_neg hjk]
    have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add, show k + (j - k) = j by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hlo, zero_add]

lemma ctz128_two_pow : ∀ q : Fin 128, ctz128 (1 <<< q.val) = q.val := by
  decide +kernel

private lemma exists_two_pow_mul_odd : ∀ x : ℕ, x ≠ 0 → ∃ q m : ℕ, x = 2 ^ q * (2 * m + 1) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx0
    by_cases hm : x % 2 = 1
    · exact ⟨0, x / 2, by omega⟩
    · have hdiv0 : x / 2 ≠ 0 := by omega
      have hdiv_lt : x / 2 < x := by omega
      obtain ⟨q, m, hqm⟩ := ih (x / 2) hdiv_lt hdiv0
      refine ⟨q + 1, m, ?_⟩
      calc x = 2 * (x / 2) := by omega
        _ = 2 * (2 ^ q * (2 * m + 1)) := by rw [hqm]
        _ = 2 ^ (q + 1) * (2 * m + 1) := by ring

lemma q110 {av : ℕ} (hav0 : av ≠ 0) (hav : av < 2 ^ 128) :
    let prev := av &&& (av - 1)
    let lsb := av - prev
    let q := ctz128 lsb
    q < 128 ∧ lsb = 1 <<< q ∧ av.testBit q = true ∧ prev = av ^^^ (1 <<< q) ∧ prev < av := by
  obtain ⟨q, m, hqm⟩ := exists_two_pow_mul_odd av hav0
  have hq128 : q < 128 := by
    by_contra hge
    have hpow : 2 ^ 128 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    have hle : 2 ^ q * 1 ≤ 2 ^ q * (2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    linarith
  have hpow_pos : 0 < 2 ^ q := Nat.two_pow_pos q
  have hav_split : av = 2 ^ q + 2 ^ (q + 1) * m := by rw [hqm, Nat.pow_succ]; ring
  have hav1_split : av - 1 = (2 ^ q - 1) + 2 ^ (q + 1) * m := by omega
  have hprev_eq : av &&& (av - 1) = 2 ^ (q + 1) * m := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, hav1_split, hav_split,
      q30 (by rw [Nat.pow_succ]; omega),
      q30 (by rw [Nat.pow_succ]; omega),
      show 2 ^ (q + 1) * m = 0 + 2 ^ (q + 1) * m by omega,
      q30 (Nat.two_pow_pos (q + 1))]
    by_cases hj : j < q + 1
    · simp only [hj, ↓reduceIte, Nat.zero_testBit]
      by_cases hjq : j = q
      · subst hjq; rw [Nat.testBit_lt_two_pow (by omega : 2 ^ j - 1 < 2 ^ j), Bool.and_false]
      · have h2j : (2 ^ q).testBit j = false := by
          rw [← Nat.one_shiftLeft, Nat.testBit_shiftLeft]; simp [show ¬ q ≤ j by omega]
        rw [h2j, Bool.false_and]
    · simp [hj]
  have hlsb_eq : av - (av &&& (av - 1)) = 1 <<< q := by
    rw [hprev_eq, Nat.one_shiftLeft]; omega
  have hctz : ctz128 (av - (av &&& (av - 1))) = q := by
    rw [hlsb_eq]; exact ctz128_two_pow ⟨q, hq128⟩
  have htb_q : av.testBit q = true := by
    rw [hav_split, q30 (by rw [Nat.pow_succ]; omega)]
    simp [Nat.testBit_two_pow_self]
  have hxor : 2 ^ (q + 1) * m = av ^^^ (1 <<< q) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_xor, hav_split,
      q30 (by rw [Nat.pow_succ]; omega),
      show 2 ^ (q + 1) * m = 0 + 2 ^ (q + 1) * m by omega,
      q30 (Nat.two_pow_pos (q + 1)),
      Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hj : j < q + 1
    · simp only [hj, ↓reduceIte, Nat.zero_testBit]
      by_cases hjq : j = q <;> simp [hjq]
    · have hne : q ≠ j := by omega
      simp [hj, hne]
  dsimp only
  rw [hctz, hlsb_eq, hprev_eq, ← hxor]
  exact ⟨hq128, rfl, htb_q, rfl, by omega⟩

/-! ### `pop64` and `q75` via fast byte decomposition (`linarith` + `ring`) -/

def q3 (N x : ℕ) : ℕ :=
  ((range N).filter fun i => x.testBit i = true).card

lemma q50 {N1 N2 x : ℕ} :
    q3 (N1 + N2) x = q3 N1 (x % 2 ^ N1) + q3 N2 (x / 2 ^ N1) := by
  unfold q3
  have hsplit : range (N1 + N2) = range N1 ∪ (range N2).map (addLeftEmbedding N1) := by
    ext i; simp only [mem_range, mem_union, mem_map, addLeftEmbedding_apply]
    exact ⟨fun hi => if h1 : i < N1 then Or.inl h1 else Or.inr ⟨i - N1, by omega, by omega⟩,
      by rintro (h1 | ⟨j, hj, rfl⟩) <;> omega⟩
  have hdisj : Disjoint (range N1) ((range N2).map (addLeftEmbedding N1)) := by
    rw [disjoint_left]; intro i hi1 hi2
    simp only [mem_range, mem_map, addLeftEmbedding_apply] at hi1 hi2
    obtain ⟨j, _, rfl⟩ := hi2; omega
  rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
  congr 1
  · congr 1; ext i; simp only [mem_filter, mem_range, and_congr_right_iff]
    intro hi; rw [Nat.testBit_mod_two_pow]; simp [hi]
  · rw [filter_map, card_map]; congr 1; ext j
    simp only [mem_filter, mem_range, Function.comp_apply, addLeftEmbedding_apply, and_congr_right_iff]
    intro _; rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, add_comm]

private def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) : ℕ :=
  b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7))))))

private def goB : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => f 0 + 256 * goB n (fun i => f (i + 1))

private lemma testBit_goB : ∀ (n : ℕ) (f : ℕ → ℕ),
    (∀ i, i < n → f i < 256) → ∀ j, n ≤ 8 →
      (goB n f).testBit j =
        if j < 8 * n then (f (j / 8)).testBit (j % 8) else false
  | 0, _, _, j, _ => by
      simp [goB, show ¬ j < 0 by omega]
  | n + 1, f, hf, j, hn => by
      have hf0 : f 0 < 256 := hf 0 (by omega)
      rw [goB, show (256 : ℕ) = 2 ^ 8 by decide, q30 hf0]
      have ih := testBit_goB n (fun i => f (i + 1)) (fun i hi => hf (i + 1) (by omega))
      by_cases hj : j < 8
      · have hlt : j < 8 * (n + 1) := by omega
        simp [hj, hlt, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
      · rw [if_neg hj, ih (j - 8) (by omega)]
        by_cases hlt : j < 8 * (n + 1)
        · have hlt' : j - 8 < 8 * n := by omega
          rw [if_pos hlt, if_pos hlt']
          have hdiv : (j - 8) / 8 + 1 = j / 8 := by omega
          have hmod : (j - 8) % 8 = j % 8 := by omega
          simp [hdiv, hmod]
        · rw [if_neg hlt, if_neg (show ¬ j - 8 < 8 * n by omega)]

private def nth8 (b0 b1 b2 b3 b4 b5 b6 b7 q : ℕ) : ℕ :=
  match q with
  | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7

private lemma pack8_eq_go (b0 b1 b2 b3 b4 b5 b6 b7 : ℕ) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 = goB 8 (nth8 b0 b1 b2 b3 b4 b5 b6 b7) := by
  simp [pack8, goB, nth8]

private lemma nth8_lt {b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256)
    {i : ℕ} (hi : i < 8) : nth8 b0 b1 b2 b3 b4 b5 b6 b7 i < 256 := by
  interval_cases i <;> simp [nth8, h0, h1, h2, h3, h4, h5, h6, h7]

private lemma q124 {b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) (j : ℕ) :
    (pack8 b0 b1 b2 b3 b4 b5 b6 b7).testBit j =
      if j < 64 then (nth8 b0 b1 b2 b3 b4 b5 b6 b7 (j / 8)).testBit (j % 8) else false := by
  rw [pack8_eq_go]
  simpa using testBit_goB 8 (nth8 b0 b1 b2 b3 b4 b5 b6 b7)
    (fun i hi => nth8_lt h0 h1 h2 h3 h4 h5 h6 h7 hi) j (by omega)

private lemma nth8_hom (φ : ℕ → ℕ) (b0 b1 b2 b3 b4 b5 b6 b7 q : ℕ) :
    nth8 (φ b0) (φ b1) (φ b2) (φ b3) (φ b4) (φ b5) (φ b6) (φ b7) q =
      φ (nth8 b0 b1 b2 b3 b4 b5 b6 b7 q) := by
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => rfl

private lemma nth8_const (m q : ℕ) : nth8 m m m m m m m m q = m := by
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => rfl

private lemma q108 {s m b0 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (hs : s ≤ 4) (hm : m < 2 ^ (8 - s))
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    ((pack8 b0 b1 b2 b3 b4 b5 b6 b7) >>> s) &&& pack8 m m m m m m m m =
      pack8 ((b0 >>> s) &&& m) ((b1 >>> s) &&& m) ((b2 >>> s) &&& m) ((b3 >>> s) &&& m)
            ((b4 >>> s) &&& m) ((b5 >>> s) &&& m) ((b6 >>> s) &&& m) ((b7 >>> s) &&& m) := by
  have hm256 : m < 256 := lt_of_lt_of_le hm (by
    have := Nat.pow_le_pow_right (n := 2) (by omega) (show 8 - s ≤ 8 by omega)
    norm_num at this; exact this)
  have hc (b : ℕ) (_hb : b < 256) : (b >>> s) &&& m < 256 :=
    lt_of_le_of_lt Nat.and_le_right hm256
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight,
    q124 h0 h1 h2 h3 h4 h5 h6 h7 (s + j),
    q124 hm256 hm256 hm256 hm256 hm256 hm256 hm256 hm256 j,
    q124 (hc b0 h0) (hc b1 h1) (hc b2 h2) (hc b3 h3)
      (hc b4 h4) (hc b5 h5) (hc b6 h6) (hc b7 h7) j]
  have hm_hi (k : ℕ) (hk : 8 - s ≤ k) : m.testBit k = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) hk))
  by_cases hj : j < 64
  · have hsj : s + j < 72 := by omega
    by_cases hsj64 : s + j < 64
    · rw [if_pos hsj64, if_pos hj, if_pos hj]
      have hsame : (s + j) / 8 = j / 8 ∨ 8 - s ≤ j % 8 := by omega
      rcases hsame with hdiv | htop
      · have hmod : (s + j) % 8 = j % 8 + s := by omega
        rw [hdiv, hmod, nth8_const, nth8_hom (fun b => (b >>> s) &&& m)]
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_comm]
      · rw [nth8_const, nth8_hom (fun b => (b >>> s) &&& m), Nat.testBit_and,
          Nat.testBit_shiftRight, hm_hi _ htop, Bool.and_false, Bool.and_false]
    · have htop : 8 - s ≤ j % 8 := by omega
      rw [if_neg hsj64, if_pos hj, if_pos hj, nth8_hom (fun b => (b >>> s) &&& m),
        Nat.testBit_and, Nat.testBit_shiftRight, hm_hi _ htop, Bool.and_false, Bool.false_and]
  · have hsj : ¬ s + j < 64 := by omega
    rw [if_neg hj, if_neg hsj, if_neg hj, Bool.false_and]


private def q101 (b : ℕ) : ℕ :=
  let d := b - ((b >>> 1) &&& 0x55)
  (d &&& 0x33) + ((d >>> 2) &&& 0x33)

private lemma q51 : ∀ b : Fin 256,
    let c := (b.val >>> 1) &&& 0x55
    let d := b.val - c
    let e := q101 b.val
    c ≤ b.val ∧ d < 256 ∧ e < 256 ∧ e / 16 ≤ 4 ∧ e % 16 ≤ 4 ∧
      ((e &&& 0x0F) + ((e >>> 4) &&& 0x0F)) = q3 8 b.val ∧ q3 8 b.val ≤ 8 := by
  decide +kernel

private lemma q72 : ∀ (b : Fin 256) (eh_lo : Fin 5),
    let e := q101 b.val
    let v := e + (e / 16) + eh_lo.val * 16
    v < 256 ∧ (v &&& 0x0F) = (e &&& 0x0F) + ((e >>> 4) &&& 0x0F) := by
  decide +kernel

private lemma pack8_decomp (x : ℕ) (hx : x < 2 ^ 64) :
    x = pack8 (x % 256) ((x / 256) % 256) ((x / 256 ^ 2) % 256) ((x / 256 ^ 3) % 256)
              ((x / 256 ^ 4) % 256) ((x / 256 ^ 5) % 256) ((x / 256 ^ 6) % 256) ((x / 256 ^ 7) % 256) := by
  have htop : x / 256 ^ 7 < 256 := Nat.div_lt_of_lt_mul (by norm_num at hx ⊢; exact hx)
  have h0 := (Nat.mod_add_div x 256).symm
  have h1 := (Nat.mod_add_div (x / 256) 256).symm
  have h2 := (Nat.mod_add_div (x / 256 ^ 2) 256).symm
  have h3 := (Nat.mod_add_div (x / 256 ^ 3) 256).symm
  have h4 := (Nat.mod_add_div (x / 256 ^ 4) 256).symm
  have h5 := (Nat.mod_add_div (x / 256 ^ 5) 256).symm
  have h6 := (Nat.mod_add_div (x / 256 ^ 6) 256).symm
  simp only [Nat.div_div_eq_div_mul] at h1 h2 h3 h4 h5 h6
  unfold pack8
  rw [Nat.mod_eq_of_lt htop]
  norm_num at h1 h2 h3 h4 h5 h6 ⊢
  linarith

private lemma pack8_sub {b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 : ℕ}
    (h0 : c0 ≤ b0) (h1 : c1 ≤ b1) (h2 : c2 ≤ b2) (h3 : c3 ≤ b3)
    (h4 : c4 ≤ b4) (h5 : c5 ≤ b5) (h6 : c6 ≤ b6) (h7 : c7 ≤ b7) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 - pack8 c0 c1 c2 c3 c4 c5 c6 c7 =
      pack8 (b0 - c0) (b1 - c1) (b2 - c2) (b3 - c3) (b4 - c4) (b5 - c5) (b6 - c6) (b7 - c7) := by
  apply Nat.sub_eq_of_eq_add
  unfold pack8
  zify [h0, h1, h2, h3, h4, h5, h6, h7]
  ring

private lemma pack8_shr4 {e0 e1 e2 e3 e4 e5 e6 e7 : ℕ} :
    (pack8 e0 e1 e2 e3 e4 e5 e6 e7) >>> 4 =
      pack8 (e0 / 16 + (e1 % 16) * 16) (e1 / 16 + (e2 % 16) * 16)
            (e2 / 16 + (e3 % 16) * 16) (e3 / 16 + (e4 % 16) * 16)
            (e4 / 16 + (e5 % 16) * 16) (e5 / 16 + (e6 % 16) * 16)
            (e6 / 16 + (e7 % 16) * 16) (e7 / 16) := by
  rw [Nat.shiftRight_eq_div_pow]
  have e_split (e : ℕ) : e = e % 16 + 16 * (e / 16) := (Nat.mod_add_div e 16).symm
  have hlt16 : e0 % 16 < 2 ^ 4 := Nat.mod_lt _ (by decide)
  have hrew : pack8 e0 e1 e2 e3 e4 e5 e6 e7 =
      e0 % 16 + 2 ^ 4 * pack8 (e0 / 16 + (e1 % 16) * 16) (e1 / 16 + (e2 % 16) * 16)
        (e2 / 16 + (e3 % 16) * 16) (e3 / 16 + (e4 % 16) * 16)
        (e4 / 16 + (e5 % 16) * 16) (e5 / 16 + (e6 % 16) * 16)
        (e6 / 16 + (e7 % 16) * 16) (e7 / 16) := by
    unfold pack8
    have := e_split e0; have := e_split e1; have := e_split e2; have := e_split e3
    have := e_split e4; have := e_split e5; have := e_split e6; have := e_split e7
    linarith
  rw [hrew, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt16, zero_add]

private lemma pack8_mul_sum {p0 p1 p2 p3 p4 p5 p6 p7 : ℕ}
    (h0 : p0 ≤ 8) (h1 : p1 ≤ 8) (h2 : p2 ≤ 8) (h3 : p3 ≤ 8)
    (h4 : p4 ≤ 8) (h5 : p5 ≤ 8) (h6 : p6 ≤ 8) (h7 : p7 ≤ 8) :
    (((pack8 p0 p1 p2 p3 p4 p5 p6 p7) * 0x0101010101010101) >>> 56) &&& 0xFF =
      p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 := by
  rw [Nat.shiftRight_eq_div_pow, show (0xFF : ℕ) = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  let S := p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7
  let rem := p0 + 256 * (p0 + p1) + 256 ^ 2 * (p0 + p1 + p2) +
    256 ^ 3 * (p0 + p1 + p2 + p3) + 256 ^ 4 * (p0 + p1 + p2 + p3 + p4) +
    256 ^ 5 * (p0 + p1 + p2 + p3 + p4 + p5) + 256 ^ 6 * (p0 + p1 + p2 + p3 + p4 + p5 + p6)
  let hi := (p1 + p2 + p3 + p4 + p5 + p6 + p7) + 256 * (p2 + p3 + p4 + p5 + p6 + p7) +
    256 ^ 2 * (p3 + p4 + p5 + p6 + p7) + 256 ^ 3 * (p4 + p5 + p6 + p7) +
    256 ^ 4 * (p5 + p6 + p7) + 256 ^ 5 * (p6 + p7) + 256 ^ 6 * p7
  have hprod : (pack8 p0 p1 p2 p3 p4 p5 p6 p7) * 0x0101010101010101 =
      rem + 2 ^ 56 * (S + 256 * hi) := by
    unfold pack8 rem S hi; ring
  have hrem_lt : rem < 2 ^ 56 := by unfold rem; linarith
  have hS_lt : S < 2 ^ 8 := by unfold S; linarith
  rw [hprod, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hrem_lt, zero_add,
    show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hS_lt]

lemma pop64_eq {x : ℕ} (hx : x < 2 ^ 64) : pop64 x = q3 64 x := by
  let b0 := x % 256; let b1 := (x / 256) % 256
  let b2 := (x / 256 ^ 2) % 256; let b3 := (x / 256 ^ 3) % 256
  let b4 := (x / 256 ^ 4) % 256; let b5 := (x / 256 ^ 5) % 256
  let b6 := (x / 256 ^ 6) % 256; let b7 := (x / 256 ^ 7) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by decide)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by decide)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by decide)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by decide)
  have hb4 : b4 < 256 := Nat.mod_lt _ (by decide)
  have hb5 : b5 < 256 := Nat.mod_lt _ (by decide)
  have hb6 : b6 < 256 := Nat.mod_lt _ (by decide)
  have hb7 : b7 < 256 := Nat.mod_lt _ (by decide)
  have hx_pack : x = pack8 b0 b1 b2 b3 b4 b5 b6 b7 := pack8_decomp x hx
  have s0 := q51 ⟨b0, hb0⟩; have s1 := q51 ⟨b1, hb1⟩
  have s2 := q51 ⟨b2, hb2⟩; have s3 := q51 ⟨b3, hb3⟩
  have s4 := q51 ⟨b4, hb4⟩; have s5 := q51 ⟨b5, hb5⟩
  have s6 := q51 ⟨b6, hb6⟩; have s7 := q51 ⟨b7, hb7⟩
  dsimp only at s0 s1 s2 s3 s4 s5 s6 s7
  unfold pop64
  simp only [withNat_eq]
  have hm55 : (0x5555555555555555 : ℕ) = pack8 0x55 0x55 0x55 0x55 0x55 0x55 0x55 0x55 := by decide
  have hm33 : (0x3333333333333333 : ℕ) = pack8 0x33 0x33 0x33 0x33 0x33 0x33 0x33 0x33 := by decide
  have hm0F : (0x0F0F0F0F0F0F0F0F : ℕ) = pack8 0x0F 0x0F 0x0F 0x0F 0x0F 0x0F 0x0F 0x0F := by decide
  have step1 : (x >>> 1) &&& 0x5555555555555555 =
      pack8 ((b0 >>> 1) &&& 0x55) ((b1 >>> 1) &&& 0x55) ((b2 >>> 1) &&& 0x55) ((b3 >>> 1) &&& 0x55)
            ((b4 >>> 1) &&& 0x55) ((b5 >>> 1) &&& 0x55) ((b6 >>> 1) &&& 0x55) ((b7 >>> 1) &&& 0x55) := by
    rw [hx_pack, hm55]
    exact q108 (by decide) (by decide) hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  let d0 := b0 - ((b0 >>> 1) &&& 0x55); let d1 := b1 - ((b1 >>> 1) &&& 0x55)
  let d2 := b2 - ((b2 >>> 1) &&& 0x55); let d3 := b3 - ((b3 >>> 1) &&& 0x55)
  let d4 := b4 - ((b4 >>> 1) &&& 0x55); let d5 := b5 - ((b5 >>> 1) &&& 0x55)
  let d6 := b6 - ((b6 >>> 1) &&& 0x55); let d7 := b7 - ((b7 >>> 1) &&& 0x55)
  have hx1 : x - ((x >>> 1) &&& 0x5555555555555555) = pack8 d0 d1 d2 d3 d4 d5 d6 d7 := by
    rw [step1, hx_pack]
    exact pack8_sub s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1
  have step2a : (pack8 d0 d1 d2 d3 d4 d5 d6 d7) &&& 0x3333333333333333 =
      pack8 (d0 &&& 0x33) (d1 &&& 0x33) (d2 &&& 0x33) (d3 &&& 0x33)
            (d4 &&& 0x33) (d5 &&& 0x33) (d6 &&& 0x33) (d7 &&& 0x33) := by
    rw [hm33]
    have h := q108 (s := 0) (m := 0x33) (by decide) (by decide)
      s0.2.1 s1.2.1 s2.2.1 s3.2.1 s4.2.1 s5.2.1 s6.2.1 s7.2.1
    simpa [Nat.shiftRight_zero] using h
  have step2b : ((pack8 d0 d1 d2 d3 d4 d5 d6 d7) >>> 2) &&& 0x3333333333333333 =
      pack8 ((d0 >>> 2) &&& 0x33) ((d1 >>> 2) &&& 0x33) ((d2 >>> 2) &&& 0x33) ((d3 >>> 2) &&& 0x33)
            ((d4 >>> 2) &&& 0x33) ((d5 >>> 2) &&& 0x33) ((d6 >>> 2) &&& 0x33) ((d7 >>> 2) &&& 0x33) := by
    rw [hm33]
    exact q108 (by decide) (by decide)
      s0.2.1 s1.2.1 s2.2.1 s3.2.1 s4.2.1 s5.2.1 s6.2.1 s7.2.1
  let e0 := q101 b0; let e1 := q101 b1; let e2 := q101 b2; let e3 := q101 b3
  let e4 := q101 b4; let e5 := q101 b5; let e6 := q101 b6; let e7 := q101 b7
  have hx2 : ((x - ((x >>> 1) &&& 0x5555555555555555)) &&& 0x3333333333333333) +
      (((x - ((x >>> 1) &&& 0x5555555555555555)) >>> 2) &&& 0x3333333333333333) =
      pack8 e0 e1 e2 e3 e4 e5 e6 e7 := by
    rw [hx1, step2a, step2b]
    unfold pack8 e0 e1 e2 e3 e4 e5 e6 e7 q101 d0 d1 d2 d3 d4 d5 d6 d7; ring
  have hshr4 : (pack8 e0 e1 e2 e3 e4 e5 e6 e7) >>> 4 = _ := pack8_shr4
  have n0 := q72 ⟨b0, hb0⟩ ⟨e1 % 16, Nat.lt_succ_of_le s1.2.2.2.2.1⟩
  have n1 := q72 ⟨b1, hb1⟩ ⟨e2 % 16, Nat.lt_succ_of_le s2.2.2.2.2.1⟩
  have n2 := q72 ⟨b2, hb2⟩ ⟨e3 % 16, Nat.lt_succ_of_le s3.2.2.2.2.1⟩
  have n3 := q72 ⟨b3, hb3⟩ ⟨e4 % 16, Nat.lt_succ_of_le s4.2.2.2.2.1⟩
  have n4 := q72 ⟨b4, hb4⟩ ⟨e5 % 16, Nat.lt_succ_of_le s5.2.2.2.2.1⟩
  have n5 := q72 ⟨b5, hb5⟩ ⟨e6 % 16, Nat.lt_succ_of_le s6.2.2.2.2.1⟩
  have n6 := q72 ⟨b6, hb6⟩ ⟨e7 % 16, Nat.lt_succ_of_le s7.2.2.2.2.1⟩
  have n7 := q72 ⟨b7, hb7⟩ ⟨0, by decide⟩
  dsimp only at n0 n1 n2 n3 n4 n5 n6 n7
  rw [zero_mul, add_zero] at n7
  let v0 := e0 + e0 / 16 + (e1 % 16) * 16
  let v1 := e1 + e1 / 16 + (e2 % 16) * 16
  let v2 := e2 + e2 / 16 + (e3 % 16) * 16
  let v3 := e3 + e3 / 16 + (e4 % 16) * 16
  let v4 := e4 + e4 / 16 + (e5 % 16) * 16
  let v5 := e5 + e5 / 16 + (e6 % 16) * 16
  let v6 := e6 + e6 / 16 + (e7 % 16) * 16
  let v7 := e7 + e7 / 16
  have hx2_sum : pack8 e0 e1 e2 e3 e4 e5 e6 e7 + ((pack8 e0 e1 e2 e3 e4 e5 e6 e7) >>> 4) =
      pack8 v0 v1 v2 v3 v4 v5 v6 v7 := by
    rw [hshr4]; unfold pack8 v0 v1 v2 v3 v4 v5 v6 v7; ring
  have hx3 : (pack8 v0 v1 v2 v3 v4 v5 v6 v7) &&& 0x0F0F0F0F0F0F0F0F =
      pack8 (q3 8 b0) (q3 8 b1) (q3 8 b2) (q3 8 b3)
            (q3 8 b4) (q3 8 b5) (q3 8 b6) (q3 8 b7) := by
    rw [hm0F]
    have h := q108 (s := 0) (m := 0x0F) (by decide) (by decide)
      n0.1 n1.1 n2.1 n3.1 n4.1 n5.1 n6.1 n7.1
    simp only [Nat.shiftRight_zero] at h
    rw [h, n0.2, n1.2, n2.2, n3.2, n4.2, n5.2, n6.2, n7.2,
      s0.2.2.2.2.2.1, s1.2.2.2.2.2.1, s2.2.2.2.2.2.1, s3.2.2.2.2.2.1,
      s4.2.2.2.2.2.1, s5.2.2.2.2.2.1, s6.2.2.2.2.2.1, s7.2.2.2.2.2.1]
  have hbit64 : q3 64 x =
      q3 8 b0 + q3 8 b1 + q3 8 b2 + q3 8 b3 +
      q3 8 b4 + q3 8 b5 + q3 8 b6 + q3 8 b7 := by
    rw [show (64 : ℕ) = 8 + 56 by rfl, q50,
      show (56 : ℕ) = 8 + 48 by rfl, q50,
      show (48 : ℕ) = 8 + 40 by rfl, q50,
      show (40 : ℕ) = 8 + 32 by rfl, q50,
      show (32 : ℕ) = 8 + 24 by rfl, q50,
      show (24 : ℕ) = 8 + 16 by rfl, q50,
      show (16 : ℕ) = 8 + 8 by rfl, q50]
    have e_b0 : x % 2 ^ 8 = b0 := rfl
    have e_b1 : (x / 2 ^ 8) % 2 ^ 8 = b1 := rfl
    have e_b2 : ((x / 2 ^ 8) / 2 ^ 8) % 2 ^ 8 = b2 := by simp [b2, Nat.div_div_eq_div_mul]
    have e_b3 : (((x / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) % 2 ^ 8 = b3 := by simp [b3, Nat.div_div_eq_div_mul]
    have e_b4 : ((((x / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) % 2 ^ 8 = b4 := by simp [b4, Nat.div_div_eq_div_mul]
    have e_b5 : (((((x / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) % 2 ^ 8 = b5 := by simp [b5, Nat.div_div_eq_div_mul]
    have e_b6 : ((((((x / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) % 2 ^ 8 = b6 := by simp [b6, Nat.div_div_eq_div_mul]
    have e_b7 : ((((((x / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8) / 2 ^ 8 = b7 := by
      simp only [b7, Nat.div_div_eq_div_mul]
      have htop : x / 256 ^ 7 < 256 := Nat.div_lt_of_lt_mul (by norm_num at hx ⊢; exact hx)
      rw [show ((((((2 ^ 8 * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8) * 2 ^ 8 : ℕ) = 256 ^ 7 by norm_num,
        Nat.mod_eq_of_lt htop]
    rw [e_b0, e_b1, e_b2, e_b3, e_b4, e_b5, e_b6, e_b7]
    ac_rfl
  rw [hx2, hx2_sum, hx3, hbit64]
  exact pack8_mul_sum s0.2.2.2.2.2.2 s1.2.2.2.2.2.2 s2.2.2.2.2.2.2 s3.2.2.2.2.2.2
    s4.2.2.2.2.2.2 s5.2.2.2.2.2.2 s6.2.2.2.2.2.2 s7.2.2.2.2.2.2

lemma pop128_eq {N x : ℕ} (hN : N ≤ 128) (hx : x < 2 ^ N) :
    q75 x = q3 N x := by
  have hx128 : x < 2 ^ 128 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hN)
  have hcard128 : q3 128 x = q3 N x := by
    have hsplit : 128 = N + (128 - N) := by omega
    rw [hsplit, q50, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx]
    have hz : q3 (128 - N) 0 = 0 := by simp [q3]
    omega
  rw [← hcard128, show (128 : ℕ) = 64 + 64 by rfl, q50]
  unfold q75
  simp only [withNat_eq]
  have hsh : x >>> 64 = x / 2 ^ 64 := Nat.shiftRight_eq_div_pow x 64
  have hlo : x &&& MASK64 = x % 2 ^ 64 := by
    rw [show MASK64 = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  cases hbeq : Nat.beq (x >>> 64) 0 with
  | true =>
    have hdiv0 : x / 2 ^ 64 = 0 := by rw [← hsh]; exact Nat.eq_of_beq_eq_true hbeq
    have hx64 : x < 2 ^ 64 := by
      by_contra hge
      have := Nat.div_pos (not_lt.mp hge) (Nat.two_pow_pos 64)
      omega
    dsimp only
    rw [pop64_eq hx64, Nat.mod_eq_of_lt hx64, hdiv0]
    have hz : q3 64 0 = 0 := by simp [q3]
    omega
  | false =>
    have hdiv_lt : x / 2 ^ 64 < 2 ^ 64 :=
      Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hx128)
    dsimp only
    cases hlo0 : Nat.beq (x &&& MASK64) 0 with
    | true =>
      have hxlo0 : x % 2 ^ 64 = 0 := by rw [← hlo]; exact Nat.eq_of_beq_eq_true hlo0
      dsimp only
      rw [hsh, hxlo0, pop64_eq hdiv_lt]
      have hz : q3 64 0 = 0 := by simp [q3]
      omega
    | false =>
      dsimp only
      rw [hlo, hsh, pop64_eq (Nat.mod_lt x (by positivity)), pop64_eq hdiv_lt]


def q86 : Nat := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF

/-! ### Grid mask builders and SWAR search definitions -/

def q46 (w row : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | c + 1, j, acc => q46 w row c (j + 1) (acc ||| (1 <<< (row * w + j)))

def q60 (w col : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | r + 1, i, acc => q60 w col r (i + 1) (acc ||| (1 <<< (i * w + col)))

def q62 (w r0 c0 cLen : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rk + 1, i, acc =>
    let rowBits := q46 w i cLen c0 0
    q62 w r0 c0 cLen rk (i + 1) (acc ||| rowBits)

def q111 (k l i j r0 : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | ck + 1, c0, acc =>
    let acc1 := match Nat.ble c0 j && Nat.blt j (c0 + 3 + l) with
      | true => acc ||| (1 <<< ((r0 * 4 + c0) * 4))
      | false => acc
    q111 k l i j r0 ck (c0 + 1) acc1

def q97 (k l i j : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | rk + 1, r0, acc =>
    let acc1 := match Nat.ble r0 i && Nat.blt i (r0 + 3 + k) with
      | true => q111 k l i j r0 4 0 acc
      | false => acc
    q97 k l i j rk (r0 + 1) acc1

def q42 (l k q : Nat) : Nat × Nat :=
  let h := 6 + k
  let w := 6 + l
  match Nat.blt q (h * w) with
  | false => (0, 0)
  | true =>
    let i := q / w
    let j := q % w
    let wq := q97 k l i j 4 0 0
    let bU := match Nat.blt 0 i with | true => 1 <<< ((i - 1) * w + j) | false => 0
    let bD := match Nat.blt (i + 1) h with | true => 1 <<< ((i + 1) * w + j) | false => 0
    let bL := match Nat.blt 0 j with | true => 1 <<< (i * w + (j - 1)) | false => 0
    let bR := match Nat.blt (j + 1) w with | true => 1 <<< (i * w + (j + 1)) | false => 0
    (wq, bU ||| bD ||| bL ||| bR)

def q18 (h w : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => q18 h w i (acc ||| q46 w i (w - 1) 0 0)

def q33 (h w allM rgap : Nat) : Nat → Nat → Nat → Nat
  | 0, _, cut => allM ^^^ cut
  | gk + 1, g, cut =>
    let cut1 := match Nat.beq ((rgap >>> g) &&& 1) 1 with
      | true => cut ||| q46 w (2 + g) w 0 0
      | false => cut
    q33 h w allM rgap gk (g + 1) cut1

def q55 (h w k allM : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | rg + 1, acc =>
    let zr := pop64 rg
    let ad := q33 h w allM rg (k + 1) 0 0
    q55 h w k allM rg ((zr, ad) :: acc)

def q29 (h w notR cgap : Nat) : Nat → Nat → Nat → Nat
  | 0, _, cut => notR &&& (notR ^^^ (notR &&& cut))
  | gk + 1, g, cut =>
    let cut1 := match Nat.beq ((cgap >>> g) &&& 1) 1 with
      | true => cut ||| q60 w (2 + g) h 0 0
      | false => cut
    q29 h w notR cgap gk (g + 1) cut1

def q49 (h w l notR : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | cg + 1, acc =>
    let zc := pop64 cg
    let ar := q29 h w notR cg (l + 1) 0 0
    q49 h w l notR cg ((zc, ar) :: acc)

def q87 (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | rk + 1, i => q46 w i w 0 0 :: q87 w rk (i + 1)

def q88 (h w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | ck + 1, j => q60 w j h 0 0 :: q88 h w ck (j + 1)

def appendL {α : Type} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: appendL xs ys

def q98 (w k l : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | wk + 1, wi =>
    let r0 := wi / 4
    let c0 := wi % 4
    q62 w r0 c0 (3 + l) (3 + k) r0 0 :: q98 w k l wk (wi + 1)

structure SWARCtx where
  h : Nat
  w : Nat
  allMask : Nat
  notRight6 : Nat
  mode6 : Bool
  cellTree : q23 (Nat × Nat)
  winTree : q23 Nat
  winList : List Nat
  reqMasks : List Nat
  allowR : List (Nat × Nat)
  allowD : List (Nat × Nat)

def q112 {α : Type} (l k : Nat) (mode6 : Bool) (cont : SWARCtx → α) : α :=
  q32 (6 + k) fun h =>
  q32 (6 + l) fun w =>
  q32 ((1 <<< (h * w)) - 1) fun allM =>
  q32 (q18 h w h 0) fun notR =>
  q53 (0, 0) fvPair (q59 (q42 l k) 7 0 1) fun cTree =>
  let winFn := fun wi => q62 w (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0
  q53 0 fvNat (q59 winFn 4 0 1) fun wTree =>
  withNatList (q98 w k l 16 0) fun wList =>
  withNatList (appendL (q87 w k 3) (q88 h w l 3)) fun rList =>
  q100 (q49 h w l notR (1 <<< (l + 1)) []) fun arList =>
  cont {
    h := h, w := w, allMask := allM, notRight6 := notR, mode6 := mode6,
    cellTree := cTree, winTree := wTree, winList := wList, reqMasks := rList,
    allowR := arList, allowD := []
  }

def q106 : Nat → Nat → q23 Nat → Nat → Nat
  | 0, _, _, nf => nf
  | fuel + 1, hit4, winTree, nf =>
    match Nat.beq hit4 0 with
    | true => nf
    | false =>
      q32 (hit4 &&& (hit4 - 1)) fun prev =>
      q32 (ctz64 (hit4 - prev) >>> 2) fun wi =>
      q32 (nf ||| q23.get 0 4 winTree wi) fun nf1 =>
      q106 fuel prev winTree nf1

def addCell {α : Type} (ctx : SWARCtx) (chosen forb wsum isoMask q lsb : Nat)
    (cont : Nat → Nat → Nat → Nat → Bool → α) : α :=
  match q23.get (0, 0) 7 ctx.cellTree q with
  | (wq, nbm_q) =>
    q32 (wsum + wq) fun nw =>
    q32 (nw &&& q93 &&& (q93 ^^^ (wsum &&& q93))) fun hit4 =>
    q32 (q106 16 hit4 ctx.winTree (forb ||| lsb)) fun nf =>
    match Nat.beq (chosen &&& nbm_q) 0 with
    | true =>
      match Nat.beq (nbm_q &&& (ctx.allMask ^^^ nf)) 0 with
      | true => cont 0 0 0 0 false
      | false =>
        q32 ((isoMask &&& (ctx.allMask ^^^ nbm_q)) ||| lsb) fun niso =>
        q32 (chosen ||| lsb) fun nc =>
        cont nc nf nw niso true
    | false =>
      q32 (isoMask &&& (ctx.allMask ^^^ nbm_q)) fun niso =>
      q32 (chosen ||| lsb) fun nc =>
      cont nc nf nw niso true

def q64 (ctx : SWARCtx) (notForb : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, bestAv, bestLen => (bestAv, bestLen)
  | fuel + 1, tmp, bestAv, bestLen =>
    match Nat.beq tmp 0 with
    | true => (bestAv, bestLen)
    | false =>
      q32 (tmp &&& (tmp - 1)) fun prev =>
      q32 (ctz128 (tmp - prev)) fun p =>
      match q23.get (0, 0) 7 ctx.cellTree p with
      | (_, nbm_p) =>
        q32 (nbm_p &&& notForb) fun av =>
        match Nat.beq av 0 with
        | true => (0, 0)
        | false =>
          match Nat.beq (av &&& (av - 1)) 0 with
          | true => (av, 1)
          | false =>
            q32 (q75 av) fun c =>
            match Nat.blt c bestLen with
            | true => q64 ctx notForb fuel prev av c
            | false => q64 ctx notForb fuel prev bestAv bestLen

def q73 (chosen notForb : Nat) : List Nat → Nat → Nat → Nat × Nat
  | [], bestAv, bestTake => (bestAv, bestTake)
  | rm :: rest, bestAv, bestTake =>
    match Nat.beq (chosen &&& rm) 0 with
    | false => q73 chosen notForb rest bestAv bestTake
    | true =>
      q32 (rm &&& notForb) fun av =>
      match Nat.beq av 0 with
      | true => (0, 0)
      | false =>
        match Nat.beq (av &&& (av - 1)) 0 with
        | true => (av, 1)
        | false =>
          q32 (q75 av) fun c =>
          match Nat.blt c bestTake with
          | true => q73 chosen notForb rest av c
          | false => q73 chosen notForb rest bestAv bestTake

def q65 (notForb : Nat) : Nat → List Nat → Nat → Nat → Nat × Nat
  | _, [], bestAv, bestTake => (bestAv, bestTake)
  | ws, wm :: rest, bestAv, bestTake =>
    match Nat.beq (ws &&& 4) 0 with
    | false => q32 (ws >>> 4) fun ws1 => q65 notForb ws1 rest bestAv bestTake
    | true =>
      q32 (4 - (ws &&& 3)) fun need =>
      q32 (wm &&& notForb) fun av =>
      match Nat.beq av 0 with
      | true => (0, 0)
      | false =>
        match Nat.beq (av &&& (av - 1)) 0 with
        | true =>
          match Nat.beq need 1 with
          | true => (av, 1)
          | false => (0, 0)
        | false =>
          q32 (q75 av) fun c =>
          match Nat.blt c need with
          | true => (0, 0)
          | false =>
            q32 (c - need + 1) fun tk =>
            match Nat.beq tk 1 with
            | true => (av, 1)
            | false =>
              match Nat.blt tk bestTake with
              | true => q32 (ws >>> 4) fun ws1 => q65 notForb ws1 rest av tk
              | false => q32 (ws >>> 4) fun ws1 => q65 notForb ws1 rest bestAv bestTake

def q83 (chosen : Nat) : List Nat → Bool
  | [] => true
  | rm :: rest =>
    match Nat.beq (chosen &&& rm) 0 with
    | true => false
    | false => q83 chosen rest

def q89 (h w chosen : Nat) : Bool :=
  let c0 := !(Nat.beq (chosen &&& 1) 0 && Nat.beq ((chosen >>> 1) &&& 1) 1 && Nat.beq ((chosen >>> w) &&& 1) 1)
  let c1 := !(Nat.beq ((chosen >>> (w - 1)) &&& 1) 0 && Nat.beq ((chosen >>> (w - 2)) &&& 1) 1 && Nat.beq ((chosen >>> (2 * w - 1)) &&& 1) 1)
  let c2 := !(Nat.beq ((chosen >>> ((h - 1) * w)) &&& 1) 0 && Nat.beq ((chosen >>> ((h - 1) * w + 1)) &&& 1) 1 && Nat.beq ((chosen >>> ((h - 2) * w)) &&& 1) 1)
  let c3 := !(Nat.beq ((chosen >>> (h * w - 1)) &&& 1) 0 && Nat.beq ((chosen >>> (h * w - 2)) &&& 1) 1 && Nat.beq ((chosen >>> ((h - 1) * w - 1)) &&& 1) 1)
  c0 && c1 && c2 && c3

def rowDpLoop (w rowMask : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, dp0, dp1 => dp0 + dp1
  | g + 1, d, u, b, dp0, dp1 =>
    q32 (dp0 + dp1) fun ndp0 =>
    q32 (d >>> w) fun d1 =>
    q32 (u >>> w) fun u1 =>
    q32 (b >>> w) fun b1 =>
    match Nat.beq ((d ||| u) &&& rowMask) 0 with
    | false => rowDpLoop w rowMask g d1 u1 b1 ndp0 0
    | true =>
      match Nat.beq (b &&& rowMask) 0 with
      | false => q32 (dp0 <<< 768) fun ndp1 => rowDpLoop w rowMask g d1 u1 b1 ndp0 ndp1
      | true => q32 (ndp0 <<< 768) fun ndp1 => rowDpLoop w rowMask g d1 u1 b1 ndp0 ndp1

def rowDp (k1 w rowMask w2 w3 vpBase up allV needV : Nat) : Nat :=
  match Nat.beq (needV &&& allV) needV with
  | false => 0
  | true =>
    q32 (needV &&& (needV ^^^ (needV &&& up))) fun onlyDn =>
    q32 (needV &&& (needV ^^^ (needV &&& vpBase))) fun onlyUp =>
    q32 (needV &&& up &&& vpBase) fun bothUD =>
    q32 (onlyDn >>> w2) fun d0 =>
    q32 (onlyUp >>> w3) fun u0 =>
    q32 (bothUD >>> w2) fun b0 =>
    rowDpLoop w rowMask k1 d0 u0 b0 1 0

def q36 (k1 w rowMask w2 w3 chosen vpBase up allV hpBase : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (zc, ar) :: rest, acc =>
    q32 (hpBase &&& ar) fun hp =>
    q32 (hp ||| (hp <<< 1)) fun hasH =>
    q32 (chosen &&& (chosen ^^^ (chosen &&& hasH))) fun needV =>
    q32 (rowDp k1 w rowMask w2 w3 vpBase up allV needV) fun poly =>
    match Nat.beq poly 0 with
    | true => q36 k1 w rowMask w2 w3 chosen vpBase up allV hpBase rest acc
    | false =>
      q32 (acc + (poly <<< (128 * zc))) fun acc1 =>
      q36 k1 w rowMask w2 w3 chosen vpBase up allV hpBase rest acc1

def q37 (ctx : SWARCtx) (chosen acc : Nat) : Nat :=
  match ctx.mode6 with
  | true =>
    q32 (ctx.allMask ^^^ chosen) fun comp =>
    q32 (comp &&& (comp >>> 6)) fun vp =>
    q32 (comp &&& (comp >>> 1) &&& ctx.notRight6) fun hp =>
    q32 (vp ||| (vp <<< 6) ||| hp ||| (hp <<< 1)) fun hasNb =>
    match Nat.beq (comp &&& (comp ^^^ (comp &&& hasNb))) 0 with
    | true => match acc + 1 with | 0 => 0 | p + 1 => p + 1
    | false => acc
  | false =>
    q32 (chosen &&& (chosen >>> ctx.w)) fun vpBase =>
    q32 (vpBase <<< ctx.w) fun up =>
    q32 (up ||| vpBase) fun allV =>
    q32 (chosen &&& (chosen >>> 1)) fun hpBase =>
    q32 (ctx.h - 5) fun k1 =>
    q32 ((1 <<< ctx.w) - 1) fun rowMask =>
    q32 (2 * ctx.w) fun w2 =>
    q32 (3 * ctx.w) fun w3 =>
    q36 k1 ctx.w rowMask w2 w3 chosen vpBase up allV hpBase ctx.allowR acc

def q76 (ctx : SWARCtx) (step : Nat → Nat → Nat → Nat → Nat → Nat)
    (chosen wsum isoMask : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, av, fcur, acc =>
    match Nat.beq av 0 with
    | true => acc
    | false =>
      q32 (av &&& (av - 1)) fun prev =>
      q32 (av - prev) fun lsb =>
      q32 (ctz128 lsb) fun q =>
      addCell ctx chosen fcur wsum isoMask q lsb fun nc nf nw niso ok =>
      match ok with
      | false =>
        q32 (fcur ||| lsb) fun nfcur =>
        q76 ctx step chosen wsum isoMask k prev nfcur acc
      | true =>
        q32 (step nc nf nw niso acc) fun acc1 =>
        q32 (fcur ||| lsb) fun nfcur =>
        q76 ctx step chosen wsum isoMask k prev nfcur acc1

def q56 (ctx : SWARCtx) : Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _, acc => acc
  | fuel + 1, chosen, forb, wsum, isoMask, acc =>
    q32 (ctx.allMask ^^^ forb) fun notForb =>
    match Nat.beq isoMask 0 with
    | false =>
      match q64 ctx notForb 16 isoMask 0 999 with
      | (_, 0) => acc
      | (bAv, bLen) => q76 ctx (q56 ctx fuel) chosen wsum isoMask bLen bAv forb acc
    | true =>
      match Nat.beq wsum q93 with
      | true =>
        match q83 chosen ctx.reqMasks && q89 ctx.h ctx.w chosen with
        | true => q37 ctx chosen acc
        | false => acc
      | false =>
        match q73 chosen notForb ctx.reqMasks 0 999 with
        | (_, 0) => acc
        | (av1, 1) => q76 ctx (q56 ctx fuel) chosen wsum isoMask 1 av1 forb acc
        | (avR, tkR) =>
          match q65 notForb wsum ctx.winList avR tkR with
          | (_, 0) => acc
          | (bAv, bTk) => q76 ctx (q56 ctx fuel) chosen wsum isoMask bTk bAv forb acc

def q117 : Nat :=
  q112 0 0 true fun ctx =>
  q56 ctx 128 0 0 0 0 0

def q7 (l k : Nat) : Nat :=
  q112 l k false fun ctx =>
  q56 ctx 128 0 0 0 0 0

/-! ### Generic slot packing `q12 W M f` -/

def q12 (W M : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ m ∈ range M, f m * 2 ^ (W * m)

lemma packSlots_zero (W M : ℕ) : q12 W M (fun _ => 0) = 0 := by
  simp [q12]

lemma packSlots_add (W M : ℕ) (f g : ℕ → ℕ) :
    q12 W M f + q12 W M g = q12 W M (fun m => f m + g m) := by
  simp only [q12, ← sum_add_distrib, add_mul]

lemma q121 {ι : Type*} (W M : ℕ) (s : Finset ι) (g : ι → ℕ → ℕ) :
    (∑ x ∈ s, q12 W M (g x)) = q12 W M (fun m => ∑ x ∈ s, g x m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q12]
  | insert a s ha ih =>
    rw [sum_insert ha, ih, packSlots_add]
    congr 1; ext m; rw [sum_insert ha]

lemma q116 {W M : ℕ} {f : ℕ → ℕ} (hf : ∀ m < M, f m < 2 ^ W) :
    q12 W M f < 2 ^ (W * M) := by
  induction M with
  | zero => simp [q12]
  | succ M ih =>
    rw [q12, sum_range_succ, mul_add, mul_one, pow_add]
    have ih0 := ih (fun m hm => hf m (by omega))
    have hfM := hf M (Nat.lt_succ_self M)
    calc q12 W M f + f M * 2 ^ (W * M)
      _ < 2 ^ (W * M) + f M * 2 ^ (W * M) := by omega
      _ = (1 + f M) * 2 ^ (W * M) := by ring
      _ ≤ 2 ^ W * 2 ^ (W * M) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ (W * M) * 2 ^ W := mul_comm _ _

lemma q39 {W M : ℕ} {f : ℕ → ℕ} (hf : ∀ m < M, f m < 2 ^ W)
    {idx : ℕ} (hidx : idx < M) :
    ((q12 W M f >>> (W * idx)) &&& (2 ^ W - 1)) = f idx := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  induction M with
  | zero => omega
  | succ M ih =>
    have hlo : q12 W M f < 2 ^ (W * M) := q116 (fun m hm => hf m (by omega))
    rw [q12, sum_range_succ]
    change (q12 W M f + f M * 2 ^ (W * M)) / 2 ^ (W * idx) % 2 ^ W = f idx
    by_cases heq : idx = M
    · subst heq
      rw [mul_comm (f idx), Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hlo, zero_add, Nat.mod_eq_of_lt (hf idx hidx)]
    · have hlt : idx < M := by omega
      have hpow : f M * 2 ^ (W * M) = 2 ^ (W * idx) * (2 ^ W * (2 ^ (W * (M - idx - 1)) * f M)) := by
        have hexp : W * idx + (W + W * (M - idx - 1)) = W * M := by
          have : idx + 1 + (M - idx - 1) = M := by omega
          calc W * idx + (W + W * (M - idx - 1))
            _ = W * (idx + 1 + (M - idx - 1)) := by ring
            _ = W * M := by rw [this]
        calc f M * 2 ^ (W * M)
          _ = f M * 2 ^ (W * idx + (W + W * (M - idx - 1))) := by rw [hexp]
          _ = 2 ^ (W * idx) * (2 ^ W * (2 ^ (W * (M - idx - 1)) * f M)) := by
              simp only [pow_add]; ring
      rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
      exact ih (fun m hm => hf m (by omega)) hlt

lemma q77 {f : ℕ → ℕ} (hf : ∀ m < 16, f m < 16) (b : ℕ) :
    (q12 4 16 f).testBit b = (decide (b < 64) && (f (b / 4)).testBit (b % 4)) := by
  by_cases hb : b < 64
  · have hlt16 : b / 4 < 16 := by omega
    have hr4 : b % 4 < 4 := Nat.mod_lt _ (by decide)
    have hb_eq : b = 4 * (b / 4) + b % 4 := by omega
    have hex := q39 (W := 4) (M := 16) (by simpa using hf) hlt16
    rw [decide_eq_true hb, Bool.true_and, ← hex]
    conv_lhs => rw [hb_eq, ← Nat.testBit_shiftRight]
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, decide_eq_true hr4, Bool.true_and]
  · rw [decide_eq_false hb, Bool.false_and]
    have hlt64 : q12 4 16 f < 2 ^ 64 := by
      simpa using q116 (W := 4) (M := 16) (by simpa using hf)
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by omega) (by omega)))

lemma q81 : q93 = q12 4 16 (fun _ => 4) := by decide

@[simp] lemma nat_blt_eq (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  cases h : Nat.blt a b
  · symm; exact decide_eq_false (fun hlt => by rw [Nat.blt_eq.mpr hlt] at h; cases h)
  · symm; exact decide_eq_true (Nat.blt_eq.mp h)

@[simp] lemma nat_ble_eq (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := by
  cases h : Nat.ble a b
  · symm; exact decide_eq_false (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
  · symm; exact decide_eq_true (Nat.ble_eq.mp h)

/-! ### BitCard helper lemmas -/

lemma q118 (N x : ℕ) : q3 N x ≤ N :=
  (card_filter_le _ _).trans (by simp)

lemma q78 (N : ℕ) : q3 N 0 = 0 := by simp [q3]

lemma q95 {N x q : ℕ} (hq : q < N) (hxq : x.testBit q = true) :
    q3 N x = q3 N (x ^^^ (1 <<< q)) + 1 := by
  unfold q3
  have hmem : q ∈ (range N).filter (fun i => x.testBit i = true) :=
    mem_filter.mpr ⟨mem_range.mpr hq, hxq⟩
  have herase : ((range N).filter fun i => (x ^^^ (1 <<< q)).testBit i = true) =
      ((range N).filter fun i => x.testBit i = true).erase q := by
    ext i
    simp only [mem_filter, mem_erase, mem_range, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hiq : i = q
    · subst hiq; simp [hq, hxq]
    · have hqi : q ≠ i := fun h => hiq h.symm
      simp [hiq, hqi]
  rw [herase, card_erase_of_mem hmem]
  have hpos : 0 < ((range N).filter fun i => x.testBit i = true).card := card_pos.mpr ⟨q, hmem⟩
  omega

lemma q119 {N x q : ℕ} (hq : q < N) (hxq : x.testBit q = false) :
    q3 N (x ||| (1 <<< q)) = q3 N x + 1 := by
  have htop : (x ||| (1 <<< q)).testBit q = true := by
    simp [Nat.testBit_or, Nat.one_shiftLeft]
  have hxor : (x ||| (1 <<< q)) ^^^ (1 <<< q) = x := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hiq : q = i
    · subst hiq; simp [hxq]
    · simp [hiq]
  rw [q95 hq htop, hxor]

lemma bitCard_disjoint_or {N a b : ℕ} (hab : a &&& b = 0) :
    q3 N (a ||| b) = q3 N a + q3 N b := by
  unfold q3
  have hdisj : Disjoint ((range N).filter fun i => a.testBit i = true)
      ((range N).filter fun i => b.testBit i = true) := by
    rw [disjoint_left]; intro i ha hb
    simp only [mem_filter] at ha hb
    have h0 : (a &&& b).testBit i = false := by rw [hab]; simp
    rw [Nat.testBit_and, ha.2, hb.2] at h0; cases h0
  rw [← card_union_of_disjoint hdisj]
  congr 1; ext i
  simp only [mem_filter, mem_union, mem_range, Nat.testBit_or, Bool.or_eq_true]
  tauto

lemma bitCard_mono {N a b : ℕ} (hsub : ∀ i < N, a.testBit i = true → b.testBit i = true) :
    q3 N a ≤ q3 N b := by
  apply card_le_card
  intro i hi
  simp only [mem_filter, mem_range] at hi ⊢
  exact ⟨hi.1, hsub i hi.1 hi.2⟩

lemma eq_of_submask_of_bitCard_eq {N a b : ℕ} (ha : a < 2 ^ N) (hb : b < 2 ^ N)
    (hsub : ∀ i < N, a.testBit i = true → b.testBit i = true)
    (hcard : q3 N b ≤ q3 N a) : a = b := by
  have hfsub : ((range N).filter fun i => a.testBit i = true) ⊆
      ((range N).filter fun i => b.testBit i = true) := by
    intro i hi; simp only [mem_filter, mem_range] at hi ⊢; exact ⟨hi.1, hsub i hi.1 hi.2⟩
  have hfeq := eq_of_subset_of_card_le hfsub hcard
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < N
  · have hiff := Finset.ext_iff.mp hfeq i
    simp only [mem_filter, mem_range, hi, true_and] at hiff
    cases ha_i : a.testBit i <;> cases hb_i : b.testBit i <;> simp_all
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

lemma q16 {N x : ℕ} (h : ∀ i, N ≤ i → x.testBit i = false) : x < 2 ^ N := by
  by_contra hge
  have hpos : 0 < 2 ^ N := Nat.two_pow_pos N
  have hx0 : x ≠ 0 := by omega
  have hlog : N ≤ Nat.log2 x := (Nat.le_log2 hx0).mpr (not_lt.mp hge)
  have htb := Nat.testBit_log2 hx0
  rw [h (Nat.log2 x) hlog] at htb
  cases htb

/-! ### Grid mask `testBit` characterizations -/

lemma q68 (w row c j acc p : ℕ) :
    (q46 w row c j acc).testBit p =
      (acc.testBit p || decide (row * w + j ≤ p ∧ p < row * w + j + c)) := by
  induction c generalizing j acc with
  | zero => simp [q46]
  | succ c ih =>
    simp only [q46, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_assoc]
    congr 1
    rw [← Bool.decide_or]
    exact decide_eq_decide.mpr (by omega)

lemma testBit_mkColMaskGo (w col r i acc p : ℕ) :
    (q60 w col r i acc).testBit p = true ↔
      acc.testBit p = true ∨ ∃ u, i ≤ u ∧ u < i + r ∧ p = u * w + col := by
  induction r generalizing i acc with
  | zero =>
    simp only [q60]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (by rintro ⟨u, _, _, _⟩; omega)⟩
  | succ r ih =>
    simp only [q60, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (h | ⟨u, hu1, hu2, rfl⟩)
      · exact ⟨i, le_rfl, by omega, h.symm⟩
      · exact ⟨u, by omega, by omega, rfl⟩
    · rintro ⟨u, hu1, hu2, rfl⟩
      by_cases hui : u = i
      · subst hui; exact Or.inl rfl
      · exact Or.inr ⟨u, by omega, by omega, rfl⟩

lemma testBit_mkWinMaskR (w r0 c0 cLen rk i acc p : ℕ) :
    (q62 w r0 c0 cLen rk i acc).testBit p = true ↔
      acc.testBit p = true ∨
        ∃ u, i ≤ u ∧ u < i + rk ∧ u * w + c0 ≤ p ∧ p < u * w + c0 + cLen := by
  induction rk generalizing i acc with
  | zero =>
    simp only [q62]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (by rintro ⟨u, _, _, _⟩; omega)⟩
  | succ rk ih =>
    simp only [q62, ih, Nat.testBit_or, q68, Nat.zero_testBit,
      Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨u, hu1, hu2, h1, h2⟩)
      · exact ⟨i, le_rfl, by omega, h1, h2⟩
      · exact ⟨u, by omega, by omega, h1, h2⟩
    · rintro ⟨u, hu1, hu2, h1, h2⟩
      by_cases hui : u = i
      · subst hui; exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨u, by omega, by omega, h1, h2⟩

def q40 (k l wi i j : ℕ) : Prop :=
  wi / 4 ≤ i ∧ i < wi / 4 + 3 + k ∧ wi % 4 ≤ j ∧ j < wi % 4 + 3 + l

instance (k l wi i j : ℕ) : Decidable (q40 k l wi i j) := by
  unfold q40; infer_instance

lemma q57 {k l wi p : ℕ} (_hwi : wi < 16) :
    let w := 6 + l
    let h := 6 + k
    (q62 w (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0).testBit p =
      decide (p < h * w ∧ q40 k l wi (p / w) (p % w)) := by
  intro w h
  rw [Bool.eq_iff_iff, testBit_mkWinMaskR, decide_eq_true_iff]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu1, hu2, hp1, hp2⟩
    have hc_le : wi % 4 + (3 + l) ≤ w := by omega
    have hw_pos : 0 < w := by omega
    have hdiv : p / w = u := by
      have h1 : u * w ≤ p := by omega
      have h2 : p < w * (u + 1) := by
        have : p < (u + 1) * w := by rw [add_mul, one_mul]; omega
        linarith
      exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul h2))
        ((Nat.le_div_iff_mul_le hw_pos).mpr h1)
    have hmod : p % w = p - u * w := by have := Nat.div_add_mod p w; rw [hdiv, mul_comm w u] at this; omega
    have hu_h : u < h := by omega
    rw [hdiv, hmod]
    refine ⟨?_, hu1, by omega, by omega, by omega⟩
    have : (u + 1) * w ≤ h * w := Nat.mul_le_mul_right w hu_h
    rw [add_mul, one_mul] at this; omega
  · rintro ⟨hp_lt, hr1, hr2, hc1, hc2⟩
    refine ⟨p / w, hr1, by omega, ?_, ?_⟩
    · have := Nat.div_add_mod p w; linarith
    · have := Nat.div_add_mod p w; linarith

lemma winMask_lt {k l wi : ℕ} (hwi : wi < 16) :
    q62 (6 + l) (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0 < 2 ^ ((6 + k) * (6 + l)) := by
  apply q16; intro p hp
  rw [q57 hwi]
  exact decide_eq_false (by omega)

private lemma testBit_cellWincGoC (k l i j r0 ck c0 acc b : ℕ) :
    (q111 k l i j r0 ck c0 acc).testBit b = true ↔
      acc.testBit b = true ∨
        ∃ c, c0 ≤ c ∧ c < c0 + ck ∧ c ≤ j ∧ j < c + 3 + l ∧ b = (r0 * 4 + c) * 4 := by
  induction ck generalizing c0 acc with
  | zero =>
    simp only [q111]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (by rintro ⟨c, _, _, _⟩; omega)⟩
  | succ ck ih =>
    unfold q111
    simp only [nat_ble_eq, nat_blt_eq, ← Bool.decide_and]
    by_cases hj : c0 ≤ j ∧ j < c0 + 3 + l
    · simp only [decide_eq_true hj, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (h | ⟨c, hc1, hc2, hc3, hc4, rfl⟩)
        · exact ⟨c0, le_rfl, by omega, hj.1, hj.2, h.symm⟩
        · exact ⟨c, by omega, by omega, hc3, hc4, rfl⟩
      · rintro ⟨c, hc1, hc2, hc3, hc4, rfl⟩
        by_cases hcc0 : c = c0
        · subst hcc0; exact Or.inl rfl
        · exact Or.inr ⟨c, by omega, by omega, hc3, hc4, rfl⟩
    · simp only [decide_eq_false hj, ih]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨c, hc1, hc2, hc3, hc4, rfl⟩; exact ⟨c, by omega, by omega, hc3, hc4, rfl⟩
      · rintro ⟨c, hc1, hc2, hc3, hc4, rfl⟩
        have hne : c ≠ c0 := fun h => hj (h ▸ ⟨hc3, hc4⟩)
        exact ⟨c, by omega, by omega, hc3, hc4, rfl⟩

private lemma testBit_cellWincGoR (k l i j rk r0 acc b : ℕ) :
    (q97 k l i j rk r0 acc).testBit b = true ↔
      acc.testBit b = true ∨
        ∃ r c, r0 ≤ r ∧ r < r0 + rk ∧ r ≤ i ∧ i < r + 3 + k ∧
          c < 4 ∧ c ≤ j ∧ j < c + 3 + l ∧ b = (r * 4 + c) * 4 := by
  induction rk generalizing r0 acc with
  | zero =>
    simp only [q97]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (by rintro ⟨r, _, _, _, _⟩; omega)⟩
  | succ rk ih =>
    unfold q97
    simp only [nat_ble_eq, nat_blt_eq, ← Bool.decide_and]
    by_cases hi : r0 ≤ i ∧ i < r0 + 3 + k
    · simp only [decide_eq_true hi, ih, testBit_cellWincGoC, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (⟨c, _, hc2, hc3, hc4, rfl⟩ | ⟨r, c, hr1, hr2, hr3, hr4, hc2, hc3, hc4, rfl⟩)
        · exact ⟨r0, c, le_rfl, by omega, hi.1, hi.2, by omega, hc3, hc4, rfl⟩
        · exact ⟨r, c, by omega, by omega, hr3, hr4, hc2, hc3, hc4, rfl⟩
      · rintro ⟨r, c, hr1, hr2, hr3, hr4, hc2, hc3, hc4, rfl⟩
        by_cases hrr0 : r = r0
        · subst hrr0; exact Or.inl ⟨c, Nat.zero_le _, by omega, hc3, hc4, rfl⟩
        · exact Or.inr ⟨r, c, by omega, by omega, hr3, hr4, hc2, hc3, hc4, rfl⟩
    · simp only [decide_eq_false hi, ih]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨r, c, hr1, hr2, hr3, hr4, hc2, hc3, hc4, rfl⟩
        exact ⟨r, c, by omega, by omega, hr3, hr4, hc2, hc3, hc4, rfl⟩
      · rintro ⟨r, c, hr1, hr2, hr3, hr4, hc2, hc3, hc4, rfl⟩
        have hne : r ≠ r0 := fun h => hi (h ▸ ⟨hr3, hr4⟩)
        exact ⟨r, c, by omega, by omega, hr3, hr4, hc2, hc3, hc4, rfl⟩

lemma cellWinc_eq_packSlots (k l i j : ℕ) :
    q97 k l i j 4 0 0 =
      q12 4 16 (fun wi => if q40 k l wi i j then 1 else 0) := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Bool.eq_iff_iff, testBit_cellWincGoR, q77 (fun m _ => by split_ifs <;> omega)]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hb : b < 64
  · by_cases hmod : b % 4 = 0
    · have h1 : (if q40 k l (b / 4) i j then 1 else 0).testBit (b % 4) =
          decide (q40 k l (b / 4) i j) := by
        rw [hmod]; split_ifs with h <;> simp [h]
      rw [h1, decide_eq_true_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, c, _, hr2, hr3, hr4, hc2, hc3, hc4, rfl⟩
        have hdiv : (r * 4 + c) * 4 / 4 = r * 4 + c := by omega
        rw [hdiv]
        exact ⟨by omega, by omega, by omega, by omega, by omega⟩
      · rintro ⟨_, hw⟩
        exact ⟨b / 4 / 4, b / 4 % 4, Nat.zero_le _, by omega, hw.1, hw.2.1, by omega, hw.2.2.1, hw.2.2.2, by omega⟩
    · have h0 : (if q40 k l (b / 4) i j then 1 else 0).testBit (b % 4) = false := by
        have hr : b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
        rcases hr with h | h | h <;> rw [h] <;> split_ifs <;> decide
      simp only [h0, Bool.false_eq_true, and_false, iff_false]
      rintro ⟨r, c, _, _, _, _, _, _, _, rfl⟩; omega
  · simp only [hb, false_and, iff_false]
    rintro ⟨r, c, _, hr2, _, _, hc2, _, _, rfl⟩; omega

def q35 (w q p : ℕ) : Prop :=
  (q / w = p / w ∧ (q % w + 1 = p % w ∨ p % w + 1 = q % w)) ∨
  (q % w = p % w ∧ (q / w + 1 = p / w ∨ p / w + 1 = q / w))

instance (w q p : ℕ) : Decidable (q35 w q p) := by unfold q35; infer_instance

lemma GridAdj_symm {w q p : ℕ} : q35 w q p ↔ q35 w p q := by
  unfold q35; tauto

lemma GridAdj_irrefl (w q : ℕ) : ¬ q35 w q q := by
  unfold q35; omega

lemma q102 {l k q : ℕ} (hq : q < (6 + k) * (6 + l)) :
    let h := 6 + k
    let w := 6 + l
    (q42 l k q).1 = q12 4 16 (fun wi => if q40 k l wi (q / w) (q % w) then 1 else 0) ∧
    (q42 l k q).2 < 2 ^ (h * w) ∧
    ∀ p, ((q42 l k q).2).testBit p = decide (p < h * w ∧ q35 w q p) := by
  intro h w
  unfold q42
  dsimp only
  have hlt_b : Nat.blt q ((6 + k) * (6 + l)) = true := Nat.blt_eq.mpr hq
  rw [hlt_b]
  dsimp only
  have htb : ∀ p, ((match Nat.blt 0 (q / w) with | true => 1 <<< ((q / w - 1) * w + q % w) | false => 0) |||
      (match Nat.blt (q / w + 1) h with | true => 1 <<< ((q / w + 1) * w + q % w) | false => 0) |||
      (match Nat.blt 0 (q % w) with | true => 1 <<< (q / w * w + (q % w - 1)) | false => 0) |||
      (match Nat.blt (q % w + 1) w with | true => 1 <<< (q / w * w + (q % w + 1)) | false => 0)).testBit p =
      decide (p < h * w ∧ q35 w q p) := by
    intro p
    have hw_pos : 0 < w := by omega
    have hqw_lt : q / w < h := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)
    have hqm_lt : q % w < w := Nat.mod_lt q hw_pos
    simp only [nat_blt_eq, Nat.testBit_or]
    have b1 : (match decide (0 < q / w) with | true => 1 <<< ((q / w - 1) * w + q % w) | false => 0).testBit p =
        decide (0 < q / w ∧ p = (q / w - 1) * w + q % w) := by
      by_cases h1 : 0 < q / w <;> simp [h1, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
    have b2 : (match decide (q / w + 1 < h) with | true => 1 <<< ((q / w + 1) * w + q % w) | false => 0).testBit p =
        decide (q / w + 1 < h ∧ p = (q / w + 1) * w + q % w) := by
      by_cases h2 : q / w + 1 < h <;> simp [h2, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
    have b3 : (match decide (0 < q % w) with | true => 1 <<< (q / w * w + (q % w - 1)) | false => 0).testBit p =
        decide (0 < q % w ∧ p = q / w * w + (q % w - 1)) := by
      by_cases h3 : 0 < q % w <;> simp [h3, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
    have b4 : (match decide (q % w + 1 < w) with | true => 1 <<< (q / w * w + (q % w + 1)) | false => 0).testBit p =
        decide (q % w + 1 < w ∧ p = q / w * w + (q % w + 1)) := by
      by_cases h4 : q % w + 1 < w <;> simp [h4, Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
    rw [b1, b2, b3, b4]
    simp only [← Bool.decide_or]
    refine decide_eq_decide.mpr ⟨?_, ?_⟩
    · have coord (u v : ℕ) (hv : v < w) : (u * w + v) / w = u ∧ (u * w + v) % w = v :=
        ⟨by rw [mul_comm, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hv, add_zero],
         by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]⟩
      rintro (((⟨h1, rfl⟩ | ⟨h2, rfl⟩) | ⟨h3, rfl⟩) | ⟨h4, rfl⟩)
      · obtain ⟨hd, hm⟩ := coord (q / w - 1) (q % w) hqm_lt
        refine ⟨?_, Or.inr ⟨hm.symm, Or.inr (by omega)⟩⟩
        have : (q / w - 1 + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
        rw [add_mul, one_mul] at this; omega
      · obtain ⟨hd, hm⟩ := coord (q / w + 1) (q % w) hqm_lt
        refine ⟨?_, Or.inr ⟨hm.symm, Or.inl (by omega)⟩⟩
        have : (q / w + 1 + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
        rw [add_mul, one_mul] at this; omega
      · obtain ⟨hd, hm⟩ := coord (q / w) (q % w - 1) (by omega)
        refine ⟨?_, Or.inl ⟨hd.symm, Or.inr (by omega)⟩⟩
        have : (q / w + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
        rw [add_mul, one_mul] at this; omega
      · obtain ⟨hd, hm⟩ := coord (q / w) (q % w + 1) h4
        refine ⟨?_, Or.inl ⟨hd.symm, Or.inl (by omega)⟩⟩
        have : (q / w + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
        rw [add_mul, one_mul] at this; omega
    · rintro ⟨hp_lt, hadj⟩
      have hp_eq : p = p / w * w + p % w := by have := Nat.div_add_mod p w; linarith
      have hpw_lt : p / w < h := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp_lt)
      have hpm_lt : p % w < w := Nat.mod_lt p hw_pos
      rcases hadj with ⟨hdr, hmc | hmc⟩ | ⟨hmc, hdr | hdr⟩
      · exact Or.inr ⟨by omega, by conv_lhs => rw [hp_eq, ← hdr, ← hmc]⟩
      · exact Or.inl (Or.inr ⟨by rw [← hmc]; exact Nat.succ_pos _, by rw [← hmc, Nat.add_sub_cancel, hdr, ← hp_eq]⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨by omega, by conv_lhs => rw [hp_eq, ← hdr, ← hmc]⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨by rw [← hdr]; exact Nat.succ_pos _, by rw [← hdr, Nat.add_sub_cancel, hmc, ← hp_eq]⟩))
  exact ⟨cellWinc_eq_packSlots k l (q / w) (q % w),
    q16 (fun p hp => by rw [htb p]; exact decide_eq_false (by omega)),
    htb⟩

/-! ### Pure `SWARCtx` and `swarSearch_sound` -/

def q19 (l k : Nat) (mode6 : Bool) : SWARCtx :=
  let h := 6 + k
  let w := 6 + l
  let allM := (1 <<< (h * w)) - 1
  let notR := q18 h w h 0
  let winFn := fun wi => q62 w (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0
  { h := h, w := w, allMask := allM, notRight6 := notR, mode6 := mode6,
    cellTree := q59 (q42 l k) 7 0 1,
    winTree := q59 winFn 4 0 1,
    winList := q98 w k l 16 0,
    reqMasks := appendL (q87 w k 3) (q88 h w l 3),
    allowR := q49 h w l notR (1 <<< (l + 1)) [],
    allowD := [] }

lemma withSWARCtx_eq {α : Type} (l k : Nat) (mode6 : Bool) (cont : SWARCtx → α) :
    q112 l k mode6 cont = cont (q19 l k mode6) := by
  simp [q112, q19]

def q4 (l k wi : ℕ) : ℕ :=
  q62 (6 + l) (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0

lemma testBit_winMaskOf {l k wi p : ℕ} (hwi : wi < 16) :
    (q4 l k wi).testBit p =
      decide (p < (6 + k) * (6 + l) ∧ q40 k l wi (p / (6 + l)) (p % (6 + l))) :=
  q57 (k := k) (l := l) hwi

def nbmOf (l k q : ℕ) : ℕ := (q42 l k q).2

def q90 (l k : ℕ) (mode6 : Bool) (S : ℕ) : Prop :=
  let ctx := q19 l k mode6
  let N := (6 + k) * (6 + l)
  S < 2 ^ N ∧
  (∀ wi < 16, q3 N (S &&& q4 l k wi) = 4) ∧
  (∀ q < N, S.testBit q = true → (S &&& nbmOf l k q) ≠ 0) ∧
  (∀ rm ∈ ctx.reqMasks, (S &&& rm) ≠ 0) ∧
  q89 (6 + k) (6 + l) S = true

open Classical in
noncomputable def ValidSet (l k : ℕ) (mode6 : Bool) (chosen forb : ℕ) : Finset ℕ :=
  (range (2 ^ ((6 + k) * (6 + l)))).filter fun S =>
    q90 l k mode6 S ∧ (S &&& forb) = chosen

private lemma subset_beq_eq (a b : ℕ) :
    Nat.beq (a &&& b) a = Nat.beq (a &&& (a ^^^ (a &&& b))) 0 := by
  by_cases h : a &&& b = a
  · have h0 : a &&& (a ^^^ (a &&& b)) = 0 := by rw [h, Nat.xor_self, Nat.and_zero]
    rw [h0, h, Nat.beq_refl]; rfl
  · have h0 : a &&& (a ^^^ (a &&& b)) ≠ 0 := by
      intro hz; apply h; apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun x => x.testBit i) hz
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hi ⊢
      cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hi ⊢
    cases hb1 : Nat.beq (a &&& b) a with
    | true => exact absurd (Nat.eq_of_beq_eq_true hb1) h
    | false =>
      cases hb2 : Nat.beq (a &&& (a ^^^ (a &&& b))) 0 with
      | true => exact absurd (Nat.eq_of_beq_eq_true hb2) h0
      | false => rfl

lemma evalAllowR_linear (k1 w rowMask w2 w3 chosen vpBase up allV hpBase : ℕ)
    (list : List (Nat × Nat)) (acc : ℕ) :
    q36 k1 w rowMask w2 w3 chosen vpBase up allV hpBase list acc =
      acc + q36 k1 w rowMask w2 w3 chosen vpBase up allV hpBase list 0 := by
  induction list generalizing acc with
  | nil => simp [q36]
  | cons hd tl ih =>
    rcases hd with ⟨zc, ar⟩
    simp only [q36, withNat_eq]
    cases Nat.beq (rowDp k1 w rowMask w2 w3 vpBase up allV _) 0 with
    | true => exact ih acc
    | false =>
      dsimp only
      rw [ih (acc + _), ih (0 + _)]
      omega

lemma evalLeaf_linear (ctx : SWARCtx) (chosen acc : ℕ) :
    q37 ctx chosen acc = acc + q37 ctx chosen 0 := by
  unfold q37
  cases ctx.mode6 with
  | true =>
    simp only [withNat_eq]
    generalize Nat.beq _ 0 = ok
    cases ok <;> simp
  | false =>
    simp only [withNat_eq]
    exact evalAllowR_linear _ _ _ _ _ _ _ _ _ _ _ acc

lemma ctz64_two_pow : ∀ b : Fin 64, ctz64 (1 <<< b.val) = b.val := by
  decide +kernel

private lemma forbidHit4_spec {fuel hit4 nf : ℕ} {winTree : q23 Nat}
    (hhit : hit4 < 2 ^ 64) (hcard : q3 64 hit4 ≤ fuel) (z : ℕ) :
    (q106 fuel hit4 winTree nf).testBit z = true ↔
      nf.testBit z = true ∨ ∃ b < 64, hit4.testBit b = true ∧
        (q23.get 0 4 winTree (b / 4)).testBit z = true := by
  induction fuel generalizing hit4 nf with
  | zero =>
    have h0 : hit4 = 0 := by
      by_contra hne
      obtain ⟨_, _, htb, _, _⟩ := q110 hne (lt_of_lt_of_le hhit (by decide))
      set b := ctz128 (hit4 - (hit4 &&& (hit4 - 1)))
      have hb64 : b < 64 := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hhit (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [this] at htb; cases htb
      have hpos : 0 < q3 64 hit4 := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_range.mpr hb64, htb⟩⟩
      omega
    subst h0; simp [q106]
  | succ fuel ih =>
    unfold q106
    cases hbeq : Nat.beq hit4 0 with
    | true =>
      have h0 := Nat.eq_of_beq_eq_true hbeq
      subst h0; simp
    | false =>
      have hne := Nat.ne_of_beq_eq_false hbeq
      obtain ⟨_, hlsb, htb0, hprev, hprev_lt⟩ := q110 hne (lt_of_lt_of_le hhit (by decide))
      set b0 := ctz128 (hit4 - (hit4 &&& (hit4 - 1))) with hb0_def
      have hb64 : b0 < 64 := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hhit (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [this] at htb0; cases htb0
      have hprev64 : hit4 &&& (hit4 - 1) < 2 ^ 64 := lt_of_lt_of_le hprev_lt hhit.le
      have hcard_prev : q3 64 (hit4 &&& (hit4 - 1)) ≤ fuel := by
        have := q95 hb64 htb0
        rw [← hprev] at this; omega
      have hwi : ctz64 (hit4 - (hit4 &&& (hit4 - 1))) >>> 2 = b0 / 4 := by
        rw [hlsb, ctz64_two_pow ⟨b0, hb64⟩, Nat.shiftRight_eq_div_pow]
      simp only [withNat_eq, hwi, ih hprev64 hcard_prev, Nat.testBit_or, Bool.or_eq_true, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro (ht | ⟨b, hb, hprev_b, ht⟩)
        · exact ⟨b0, hb64, htb0, ht⟩
        · refine ⟨b, hb, ?_, ht⟩
          rw [hprev, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hprev_b
          by_cases hbb0 : b0 = b
          · subst hbb0; exact htb0
          · rwa [decide_eq_false hbb0, Bool.xor_false] at hprev_b
      · rintro ⟨b, hb, hhit_b, ht⟩
        by_cases hbb0 : b = b0
        · subst hbb0; exact Or.inl ht
        · refine Or.inr ⟨b, hb, ?_, ht⟩
          have hne' : b0 ≠ b := fun h => hbb0 h.symm
          rw [hprev, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow,
            decide_eq_false hne', Bool.xor_false]
          exact hhit_b

def q52 (l k : ℕ) (chosen forb wsum isoMask : ℕ) : Prop :=
  let N := (6 + k) * (6 + l)
  chosen < 2 ^ N ∧
  forb < 2 ^ N ∧
  (chosen &&& forb) = chosen ∧
  (∀ wi < 16, q3 N (chosen &&& q4 l k wi) ≤ 4) ∧
  wsum = q12 4 16 (fun wi => q3 N (chosen &&& q4 l k wi)) ∧
  (∀ wi < 16, q3 N (chosen &&& q4 l k wi) = 4 →
    (q4 l k wi &&& forb) = q4 l k wi) ∧
  isoMask < 2 ^ N ∧
  (∀ p < N, isoMask.testBit p = decide (chosen.testBit p = true ∧ (chosen &&& nbmOf l k p) = 0))

lemma reqMasks_lt {l k : ℕ} {rm : ℕ} {mode6 : Bool} (hrm : rm ∈ (q19 l k mode6).reqMasks) :
    rm < 2 ^ ((6 + k) * (6 + l)) := by
  have appendL_eq {α : Type} (xs ys : List α) : appendL xs ys = xs ++ ys := by
    induction xs with | nil => rfl | cons x xs ih => simp [appendL, ih]
  simp only [q19, appendL_eq, List.mem_append] at hrm
  rcases hrm with hrow | hcol
  · have haux : ∀ rk i, i + rk ≤ 6 + k → rm ∈ q87 (6 + l) rk i → rm < 2 ^ ((6 + k) * (6 + l)) := by
      intro rk
      induction rk with
      | zero => simp [q87]
      | succ rk ih =>
        intro i hi hm; simp only [q87, List.mem_cons] at hm
        rcases hm with rfl | hm
        · apply q16; intro p hp
          rw [q68, Nat.zero_testBit, Bool.false_or]
          exact decide_eq_false (by
            have : (i + 1) * (6 + l) ≤ (6 + k) * (6 + l) := Nat.mul_le_mul_right _ (by omega)
            rw [add_mul, one_mul] at this; omega)
        · exact ih (i + 1) (by omega) hm
    exact haux k 3 (by omega) hrow
  · have haux : ∀ ck j, j + ck ≤ 6 + l → rm ∈ q88 (6 + k) (6 + l) ck j → rm < 2 ^ ((6 + k) * (6 + l)) := by
      intro ck
      induction ck with
      | zero => simp [q88]
      | succ ck ih =>
        intro j hj hm; simp only [q88, List.mem_cons] at hm
        rcases hm with rfl | hm
        · apply q16; intro p hp
          rw [Bool.eq_false_iff]
          intro htb
          rw [testBit_mkColMaskGo, Nat.zero_testBit] at htb
          rcases htb with h0 | ⟨u, _, hu2, rfl⟩
          · cases h0
          · have : (u + 1) * (6 + l) ≤ (6 + k) * (6 + l) := Nat.mul_le_mul_right _ (by omega)
            rw [add_mul, one_mul] at this; omega
        · exact ih (j + 1) (by omega) hm
    exact haux l 3 (by omega) hcol

lemma winList_spec (l k : ℕ) :
    ∀ wk wi, wi + wk = 16 →
      q98 (6 + l) k l wk wi =
        (List.range wk).map (fun t => q4 l k (wi + t)) := by
  intro wk
  induction wk with
  | zero => simp [q98]
  | succ wk ih =>
    intro wi hwi
    rw [q98, List.range_succ_eq_map, List.map_cons, List.map_map, ih (wi + 1) (by omega)]
    simp only [add_zero, q4]
    congr 1; apply List.map_congr_left
    intro t _; simp [Function.comp_apply, show wi + 1 + t = wi + (t + 1) by omega]

lemma addCell_spec {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) {mode6 : Bool}
    {chosen forb wsum isoMask q : ℕ}
    (hinv : q52 l k chosen forb wsum isoMask)
    (hq : q < (6 + k) * (6 + l))
    (hfq : forb.testBit q = false) :
    let ctx := q19 l k mode6
    addCell ctx chosen forb wsum isoMask q (1 <<< q) (fun nc nf nw niso ok =>
      if ok then
        q52 l k nc nf nw niso ∧
        q3 ((6 + k) * (6 + l)) nc = q3 ((6 + k) * (6 + l)) chosen + 1 ∧
        ValidSet l k mode6 nc nf =
          (ValidSet l k mode6 chosen forb).filter (fun S => S.testBit q = true)
      else
        (ValidSet l k mode6 chosen forb).filter (fun S => S.testBit q = true) = ∅) := by
  intro ctx
  unfold q52 at hinv
  dsimp only at hinv ⊢
  obtain ⟨hwq_eq, hnbm_lt, hnbm_tb⟩ := q102 (l := l) (k := k) hq
  set N := (6 + k) * (6 + l) with hN_def
  obtain ⟨hch_lt, hfb_lt, hsub_cf, hcnt_le, hwsum_eq, hwin4, hiso_lt, hiso_spec⟩ := hinv
  have hcq : chosen.testBit q = false := by
    by_contra hct; simp only [Bool.not_eq_false] at hct
    have : (chosen &&& forb).testBit q = true := by rw [hsub_cf]; exact hct
    rw [Nat.testBit_and, hfq, Bool.and_false] at this; cases this
  unfold addCell
  have hget_cell : q23.get (0, 0) 7 ctx.cellTree q = q42 l k q := by
    have := q23.get_buildArrTree (0, 0) (q42 l k) 7 0 1 q (by omega)
    simpa [ctx, q19] using this
  rw [hget_cell]
  have hcell_eta : q42 l k q = ((q42 l k q).1, (q42 l k q).2) := rfl
  rw [hcell_eta]
  dsimp only
  simp only [withNat_eq]
  let nc := chosen ||| (1 <<< q)
  have hnc_lt : nc < 2 ^ N := q16 fun i hi => by
    simp only [nc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hch_lt (Nat.pow_le_pow_right (by omega) hi)),
      Bool.false_or, decide_eq_false (show q ≠ i by omega)]
  have hnc_card : q3 N nc = q3 N chosen + 1 := q119 hq hcq
  -- Window count update
  have hwin_nc : ∀ wi < 16,
      q3 N (nc &&& q4 l k wi) =
        q3 N (chosen &&& q4 l k wi) +
          (if q40 k l wi (q / (6 + l)) (q % (6 + l)) then 1 else 0) ∧
      q3 N (nc &&& q4 l k wi) ≤ 4 := by
    intro wi hwi
    have htb_wm := q57 (k := k) (l := l) hwi (p := q)
    dsimp only at htb_wm
    rw [← hN_def] at htb_wm
    simp only [hq, true_and] at htb_wm
    by_cases hin : q40 k l wi (q / (6 + l)) (q % (6 + l))
    · have hwm_q : (q4 l k wi).testBit q = true := by
        unfold q4; rw [htb_wm, decide_eq_true hin]
      have hlt4 : q3 N (chosen &&& q4 l k wi) < 4 := by
        have hle := hcnt_le wi hwi
        by_contra hge
        have heq4 : q3 N (chosen &&& q4 l k wi) = 4 := by omega
        have hfb_wm := hwin4 wi hwi heq4
        have : (q4 l k wi &&& forb).testBit q = true := by rw [hfb_wm]; exact hwm_q
        rw [Nat.testBit_and, hfq, Bool.and_false] at this; cases this
      have hand_or : nc &&& q4 l k wi = (chosen &&& q4 l k wi) ||| (1 <<< q) := by
        apply Nat.eq_of_testBit_eq; intro j
        simp only [nc, Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hjq : q = j
        · subst hjq; simp [hwm_q]
        · simp [hjq]
      have hcw_q : (chosen &&& q4 l k wi).testBit q = false := by
        rw [Nat.testBit_and, hcq, Bool.false_and]
      rw [hand_or, q119 hq hcw_q, if_pos hin]
      exact ⟨rfl, by omega⟩
    · have hwm_q : (q4 l k wi).testBit q = false := by
        unfold q4; rw [htb_wm, decide_eq_false hin]
      have hand_eq : nc &&& q4 l k wi = chosen &&& q4 l k wi := by
        apply Nat.eq_of_testBit_eq; intro j
        simp only [nc, Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hjq : q = j
        · subst hjq; simp [hwm_q]
        · simp [hjq]
      rw [hand_eq, if_neg hin]
      exact ⟨by omega, hcnt_le wi hwi⟩
  have hnw_eq : wsum + (q42 l k q).1 =
      q12 4 16 (fun wi => q3 N (nc &&& q4 l k wi)) := by
    rw [hwsum_eq, hwq_eq, packSlots_add]
    unfold q12
    refine sum_congr rfl fun wi hwi => ?_
    dsimp only
    rw [(hwin_nc wi (mem_range.mp hwi)).1]
  -- Analyze hit4 and q106
  let nw := wsum + (q42 l k q).1
  let hit4 := nw &&& q93 &&& (q93 ^^^ (wsum &&& q93))
  have hhit_tb : ∀ b, hit4.testBit b =
      decide (b < 64 ∧ b % 4 = 2 ∧ q3 N (nc &&& q4 l k (b / 4)) = 4 ∧
        q3 N (chosen &&& q4 l k (b / 4)) < 4) := by
    intro b
    simp only [hit4, nw, hnw_eq, hwsum_eq, q81,
      Nat.testBit_and, Nat.testBit_xor]
    rw [q77 (fun m hm => lt_of_le_of_lt (hwin_nc m hm).2 (by omega)),
      q77 (fun _ _ => by omega),
      q77 (fun m hm => lt_of_le_of_lt (hcnt_le m hm) (by omega))]
    by_cases hb : b < 64
    · have hwi : b / 4 < 16 := by omega
      have hle_nc := (hwin_nc (b / 4) hwi).2
      have hle_ch := hcnt_le (b / 4) hwi
      have h4_tb : (4 : ℕ).testBit (b % 4) = decide (b % 4 = 2) := by
        have hr : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
        rcases hr with h | h | h | h <;> rw [h] <;> decide
      rw [decide_eq_true hb, Bool.true_and, h4_tb]
      by_cases hr2 : b % 4 = 2
      · have tb2 (v : ℕ) (hv : v ≤ 4) : v.testBit 2 = decide (v = 4) := by
          have hc : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hr2, tb2 _ hle_nc, tb2 _ hle_ch]
        simp only [hb, true_and, decide_true, Bool.and_true]
        by_cases hnc4 : q3 N (nc &&& q4 l k (b / 4)) = 4 <;>
          by_cases hch4 : q3 N (chosen &&& q4 l k (b / 4)) = 4 <;>
          simp [hnc4, hch4, show q3 N (chosen &&& q4 l k (b / 4)) < 4 ↔
            q3 N (chosen &&& q4 l k (b / 4)) ≠ 4 by omega]
      · simp [hb, hr2]
    · simp [hb]
  have hhit_lt : hit4 < 2 ^ 64 := q16 fun b hb => by
    rw [hhit_tb b]; exact decide_eq_false (by omega)
  have hhit_card : q3 64 hit4 ≤ 16 := by
    have hsub_map : ((range 64).filter fun b => hit4.testBit b = true) ⊆
        (range 16).image (fun wi => 4 * wi + 2) := by
      intro b hb
      simp only [mem_filter, mem_range, hhit_tb, decide_eq_true_eq] at hb
      exact mem_image.mpr ⟨b / 4, mem_range.mpr (by omega), by omega⟩
    exact (card_le_card hsub_map).trans (card_image_le.trans (by simp))
  let nf := q106 16 hit4 ctx.winTree (forb ||| (1 <<< q))
  have hget_win : ∀ wi < 16, q23.get 0 4 ctx.winTree wi = q4 l k wi := by
    intro wi hwi
    have := q23.get_buildArrTree 0
      (fun wi => q62 (6 + l) (wi / 4) (wi % 4) (3 + l) (3 + k) (wi / 4) 0) 4 0 1 wi hwi
    simpa [ctx, q19, q4] using this
  have hnf_tb : ∀ z, (nf.testBit z = true ↔ forb.testBit z = true ∨ q = z ∨
      ∃ wi < 16, q3 N (nc &&& q4 l k wi) = 4 ∧
        q3 N (chosen &&& q4 l k wi) < 4 ∧ (q4 l k wi).testBit z = true) := by
    intro z
    rw [forbidHit4_spec hhit_lt hhit_card z]
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    refine or_congr_right (or_congr_right ⟨?_, ?_⟩)
    · rintro ⟨b, hb, htb_b, htz⟩
      rw [hhit_tb, decide_eq_true_eq] at htb_b
      rw [hget_win (b / 4) (by omega)] at htz
      exact ⟨b / 4, by omega, htb_b.2.2.1, htb_b.2.2.2, htz⟩
    · rintro ⟨wi, hwi, hc1, hc2, htz⟩
      refine ⟨4 * wi + 2, by omega, ?_, ?_⟩
      · rw [hhit_tb, decide_eq_true_iff]
        refine ⟨by omega, by omega, ?_, ?_⟩ <;> simpa [show (4 * wi + 2) / 4 = wi by omega]
      · simpa [show (4 * wi + 2) / 4 = wi by omega, hget_win wi hwi] using htz
  have hnf_lt : nf < 2 ^ N := q16 fun z hz => by
    rw [Bool.eq_false_iff]; intro htz
    rw [hnf_tb z] at htz
    rcases htz with hfz | rfl | ⟨wi, hwi, _, _, hwm_z⟩
    · have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hfb_lt (Nat.pow_le_pow_right (by omega) hz))
      rw [this] at hfz; cases hfz
    · omega
    · have hwm_lt : q4 l k wi < 2 ^ N := by rw [hN_def]; exact winMask_lt hwi
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hwm_lt (Nat.pow_le_pow_right (by omega) hz))
      rw [this] at hwm_z; cases hwm_z
  have hsub_nc_nf : (nc &&& nf) = nc := by
    apply Nat.eq_of_testBit_eq; intro z
    rw [Nat.testBit_and]
    cases hnc_z : nc.testBit z with
    | false => simp
    | true =>
      simp only [Bool.true_and, hnf_tb z]
      simp only [nc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq] at hnc_z
      rcases hnc_z with hcz | rfl
      · left; have : (chosen &&& forb).testBit z = true := by rw [hsub_cf]; exact hcz
        rw [Nat.testBit_and] at this; exact (Bool.and_eq_true _ _).mp this |>.2
      · right; left; rfl
  have hwin4_nf : ∀ wi < 16, q3 N (nc &&& q4 l k wi) = 4 →
      (q4 l k wi &&& nf) = q4 l k wi := by
    intro wi hwi h4
    apply Nat.eq_of_testBit_eq; intro z
    rw [Nat.testBit_and]
    cases hwm_z : (q4 l k wi).testBit z with
    | false => simp
    | true =>
      simp only [Bool.true_and, hnf_tb z]
      by_cases hch4 : q3 N (chosen &&& q4 l k wi) = 4
      · left
        have := hwin4 wi hwi hch4
        have h1 : (q4 l k wi &&& forb).testBit z = true := by rw [this]; exact hwm_z
        rw [Nat.testBit_and] at h1; exact (Bool.and_eq_true _ _).mp h1 |>.2
      · right; right
        exact ⟨wi, hwi, h4, lt_of_le_of_ne (hcnt_le wi hwi) hch4, hwm_z⟩
  -- Analyze niso
  let nbm_q := (q42 l k q).2
  let addIso := match Nat.beq (chosen &&& nbm_q) 0 with | true => 1 <<< q | false => 0
  let niso := (isoMask &&& (ctx.allMask ^^^ nbm_q)) ||| addIso
  have hallM_tb : ∀ z, ctx.allMask.testBit z = decide (z < N) := by
    intro z
    simp only [ctx, q19, Nat.one_shiftLeft, ← hN_def]
    exact Nat.testBit_two_pow_sub_one N z
  have hniso_tb : ∀ p < N,
      niso.testBit p = decide (nc.testBit p = true ∧ (nc &&& nbmOf l k p) = 0) := by
    intro p hp
    simp only [niso, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hallM_tb p,
      decide_eq_true hp, Bool.true_xor]
    by_cases hpq : p = q
    · subst hpq
      have hiso_q : isoMask.testBit p = false := by rw [hiso_spec p hp]; simp [hcq]
      have hnbm_self : nbm_q.testBit p = false := by
        rw [hnbm_tb p]; exact decide_eq_false (fun h => GridAdj_irrefl _ _ h.2)
      have hnc_nbm : nc &&& nbmOf l k p = chosen &&& nbm_q := by
        apply Nat.eq_of_testBit_eq; intro z
        change ((chosen ||| (1 <<< p)) &&& nbm_q).testBit z = (chosen &&& nbm_q).testBit z
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
        by_cases hpz : p = z
        · subst hpz; simp [hnbm_self]
        · simp [hpz]
      have hnc_p : nc.testBit p = true := by
        simp [nc, Nat.testBit_or, Nat.one_shiftLeft]
      rw [hiso_q, Bool.false_and, Bool.false_or, hnc_p, hnc_nbm]
      simp only [true_and]
      unfold addIso
      cases hbeq : Nat.beq (chosen &&& nbm_q) 0 with
      | true =>
        simp [Nat.eq_of_beq_eq_true hbeq, Nat.one_shiftLeft]
      | false =>
        simp [Nat.ne_of_beq_eq_false hbeq]
    · have hadd_p : addIso.testBit p = false := by
        unfold addIso; cases Nat.beq (chosen &&& nbm_q) 0 <;>
          simp [Nat.one_shiftLeft, show q ≠ p from fun h => hpq h.symm]
      have hnc_p : nc.testBit p = chosen.testBit p := by
        simp [nc, Nat.testBit_or, Nat.one_shiftLeft, show q ≠ p from fun h => hpq h.symm]
      obtain ⟨_, _, hnbm_p_tb⟩ := q102 (l := l) (k := k) (by rw [← hN_def]; exact hp)
      rw [← hN_def] at hnbm_p_tb
      have hsym : nbm_q.testBit p = (nbmOf l k p).testBit q := by
        change (q42 l k q).2.testBit p = (q42 l k p).2.testBit q
        rw [hnbm_tb p, hnbm_p_tb q]
        exact decide_eq_decide.mpr ⟨fun h => ⟨hq, GridAdj_symm.mp h.2⟩,
          fun h => ⟨hp, GridAdj_symm.mp h.2⟩⟩
      rw [hadd_p, Bool.or_false, hiso_spec p hp, hnc_p]
      by_cases hadj : nbm_q.testBit p = true
      · rw [hadj, Bool.not_true, Bool.and_false]
        symm; refine decide_eq_false (fun h => ?_)
        have hnz : (nc &&& nbmOf l k p).testBit q = true := by
          rw [Nat.testBit_and, ← hsym, hadj]
          simp [nc, Nat.testBit_or, Nat.one_shiftLeft]
        rw [h.2] at hnz; simp at hnz
      · simp only [Bool.not_eq_true] at hadj
        rw [hadj, Bool.not_false, Bool.and_true]
        have hnc_nbm : nc &&& nbmOf l k p = chosen &&& nbmOf l k p := by
          apply Nat.eq_of_testBit_eq; intro z
          simp only [nc, Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
          by_cases hqz : q = z
          · subst hqz; rw [← hsym, hadj]; simp
          · simp [hqz]
        rw [hnc_nbm]
  have hniso_lt : niso < 2 ^ N := q16 fun z hz => by
    simp only [niso, Nat.testBit_or, Nat.testBit_and]
    have hi_z : isoMask.testBit z = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hiso_lt (Nat.pow_le_pow_right (by omega) hz))
    have ha_z : addIso.testBit z = false := by
      unfold addIso; cases Nat.beq (chosen &&& nbm_q) 0 <;>
        simp [Nat.one_shiftLeft, show q ≠ z by omega]
    simp [hi_z, ha_z]
  have hinv_nc : q52 l k nc nf nw niso := by
    unfold q52; dsimp only; rw [← hN_def]
    exact ⟨hnc_lt, hnf_lt, hsub_nc_nf, fun wi hwi => (hwin_nc wi hwi).2, hnw_eq, hwin4_nf,
      hniso_lt, hniso_tb⟩
  have hvalid_eq : ValidSet l k mode6 nc nf =
      (ValidSet l k mode6 chosen forb).filter (fun S => S.testBit q = true) := by
    ext S
    simp only [ValidSet, mem_filter, mem_range, ← hN_def]
    refine ⟨?_, ?_⟩
    · rintro ⟨hS_lt, hvalid, hS_nf⟩
      refine ⟨⟨hS_lt, hvalid, ?_⟩, ?_⟩
      · apply Nat.eq_of_testBit_eq; intro z
        by_cases hz : z < N
        · have hfb_nf : forb.testBit z = true → nf.testBit z = true := by
            intro h1; rw [hnf_tb z]; exact Or.inl h1
          by_cases hfz : forb.testBit z = true
          · have hz_ne_q : q ≠ z := fun h => by rw [← h, hfq] at hfz; cases hfz
            have h1 : (S &&& nf).testBit z = nc.testBit z := by rw [hS_nf]
            rw [Nat.testBit_and, hfb_nf hfz, Bool.and_true] at h1
            simp only [nc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
              decide_eq_false hz_ne_q, Bool.or_false] at h1
            rw [Nat.testBit_and, hfz, Bool.and_true, h1]
          · simp only [Bool.not_eq_true] at hfz
            have hcz : chosen.testBit z = false := by
              by_contra hct; simp only [Bool.not_eq_false] at hct
              have : (chosen &&& forb).testBit z = true := by rw [hsub_cf]; exact hct
              rw [Nat.testBit_and, hfz] at this; simp at this
            rw [Nat.testBit_and, hfz, Bool.and_false, hcz]
        · rw [Nat.testBit_and,
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hfb_lt (Nat.pow_le_pow_right (by omega) (by omega))),
            Bool.and_false,
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hch_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
      · have h1 : (S &&& nf).testBit q = nc.testBit q := by rw [hS_nf]
        have hnf_q : nf.testBit q = true := (hnf_tb q).mpr (Or.inr (Or.inl rfl))
        have hnc_q : nc.testBit q = true := by
          simp [nc, Nat.testBit_or, Nat.one_shiftLeft]
        rw [Nat.testBit_and, hnf_q, Bool.and_true, hnc_q] at h1; exact h1
    · rintro ⟨⟨hS_lt, hvalid, hS_fb⟩, hSq⟩
      refine ⟨hS_lt, hvalid, ?_⟩
      have hnc_sub_S : ∀ z < N, nc.testBit z = true → S.testBit z = true := by
        intro z _ hnc_z
        simp only [nc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq] at hnc_z
        rcases hnc_z with hcz | rfl
        · have h1 : (S &&& forb).testBit z = true := by rw [hS_fb]; exact hcz
          rw [Nat.testBit_and] at h1; exact (Bool.and_eq_true _ _).mp h1 |>.1
        · exact hSq
      apply Nat.eq_of_testBit_eq; intro z
      by_cases hz : z < N
      · rw [Nat.testBit_and]
        cases hnf_z : nf.testBit z with
        | false =>
          rw [Bool.and_false, eq_comm, Bool.eq_false_iff]
          intro hnc_z
          have : (nc &&& nf).testBit z = true := by rw [hsub_nc_nf]; exact hnc_z
          rw [Nat.testBit_and, hnf_z, Bool.and_false] at this; cases this
        | true =>
          simp only [Bool.and_true]
          rw [hnf_tb z] at hnf_z
          rcases hnf_z with hfz | rfl | ⟨wi, hwi, hnc4, _, hwm_z⟩
          · have h1 : (S &&& forb).testBit z = chosen.testBit z := by rw [hS_fb]
            rw [Nat.testBit_and, hfz, Bool.and_true] at h1
            have hzq : q ≠ z := fun h => by rw [← h, hfq] at hfz; cases hfz
            simp only [nc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
              decide_eq_false hzq, Bool.or_false]
            exact h1
          · simp [nc, Nat.testBit_or, Nat.one_shiftLeft, hSq]
          · have hSw4 : q3 N (S &&& q4 l k wi) = 4 := by
              have := hvalid.2.1 wi hwi; rwa [← hN_def] at this
            have heq_wm : nc &&& q4 l k wi = S &&& q4 l k wi := by
              apply eq_of_submask_of_bitCard_eq
                (lt_of_le_of_lt Nat.and_le_left hnc_lt)
                (lt_of_le_of_lt Nat.and_le_left hS_lt)
              · intro j hj hnj
                rw [Nat.testBit_and] at hnj ⊢
                obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hnj
                exact Bool.and_eq_true _ _ |>.mpr ⟨hnc_sub_S j hj h1, h2⟩
              · omega
            have h1 : (nc &&& q4 l k wi).testBit z = (S &&& q4 l k wi).testBit z := by
              rw [heq_wm]
            rw [Nat.testBit_and, Nat.testBit_and, hwm_z, Bool.and_true, Bool.and_true] at h1
            exact h1.symm
      · rw [Nat.testBit_and,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hnf_lt (Nat.pow_le_pow_right (by omega) (by omega))),
          Bool.and_false,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hnc_lt (Nat.pow_le_pow_right (by omega) (by omega)))]
  cases hch_nbm : Nat.beq (chosen &&& nbm_q) 0 with
  | false =>
    dsimp only
    have hniso_eq : isoMask &&& (ctx.allMask ^^^ nbm_q) = niso := by
      simp [niso, addIso, hch_nbm]
    rw [hniso_eq]
    exact ⟨hinv_nc, hnc_card, hvalid_eq⟩
  | true =>
    dsimp only
    cases hdead : Nat.beq (nbm_q &&& (ctx.allMask ^^^ nf)) 0 with
    | false =>
      dsimp only
      have hniso_eq : (isoMask &&& (ctx.allMask ^^^ nbm_q)) ||| (1 <<< q) = niso := by
        simp [niso, addIso, hch_nbm]
      rw [hniso_eq]
      exact ⟨hinv_nc, hnc_card, hvalid_eq⟩
    | true =>
      dsimp only
      rw [← hvalid_eq]
      have hch_nbm0 : chosen &&& nbm_q = 0 := Nat.eq_of_beq_eq_true hch_nbm
      have hdead0 : nbm_q &&& (ctx.allMask ^^^ nf) = 0 := Nat.eq_of_beq_eq_true hdead
      refine eq_empty_iff_forall_notMem.mpr fun S hS => ?_
      simp only [ValidSet, mem_filter, mem_range, ← hN_def] at hS
      obtain ⟨_, hvalid, hS_nf⟩ := hS
      have hSq : S.testBit q = true := by
        have h1 : (S &&& nf).testBit q = nc.testBit q := by rw [hS_nf]
        have hnf_q : nf.testBit q = true := (hnf_tb q).mpr (Or.inr (Or.inl rfl))
        have hnc_q : nc.testBit q = true := by simp [nc, Nat.testBit_or, Nat.one_shiftLeft]
        rw [Nat.testBit_and, hnf_q, Bool.and_true, hnc_q] at h1; exact h1
      have hne : (S &&& nbmOf l k q) ≠ 0 := hvalid.2.2.1 q (by rw [← hN_def]; exact hq) hSq
      apply hne
      apply Nat.eq_of_testBit_eq; intro z
      rw [Nat.zero_testBit]
      change (S &&& nbm_q).testBit z = false
      rw [Nat.testBit_and]
      cases hnbz : nbm_q.testBit z with
      | false => simp
      | true =>
        rw [Bool.and_true]
        have hzN : z < N := by
          have := hnbm_tb z; rw [hnbz] at this
          exact (of_decide_eq_true this.symm).1
        have hnfz : nf.testBit z = true := by
          by_contra hnf_f; simp only [Bool.not_eq_true] at hnf_f
          have h1 : (nbm_q &&& (ctx.allMask ^^^ nf)).testBit z = false := by rw [hdead0]; simp
          rw [Nat.testBit_and, Nat.testBit_xor, hnbz, hallM_tb z, decide_eq_true hzN, hnf_f] at h1
          simp at h1
        have hSz_eq : S.testBit z = nc.testBit z := by
          have h1 : (S &&& nf).testBit z = nc.testBit z := by rw [hS_nf]
          simpa [Nat.testBit_and, hnfz] using h1
        have hz_ne_q : q ≠ z := by
          intro heq; subst heq
          have hself : nbm_q.testBit q = false := by
            rw [hnbm_tb q]; exact decide_eq_false (fun h => GridAdj_irrefl _ _ h.2)
          rw [hself] at hnbz; cases hnbz
        have hcz : chosen.testBit z = false := by
          have h1 : (chosen &&& nbm_q).testBit z = false := by rw [hch_nbm0]; simp
          simpa [Nat.testBit_and, hnbz] using h1
        rw [hSz_eq]
        simp [nc, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, hz_ne_q, hcz]

/-! ### `q26` and `branchBits_spec` -/

def q26 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | tk + 1, av =>
    if av = 0 then 0
    else
      let prev := av &&& (av - 1)
      (av - prev) ||| q26 tk prev

lemma takeLsbs_spec {N tk av : ℕ} (hN : N ≤ 128) (hav : av < 2 ^ N) :
    q26 tk av < 2 ^ N ∧
    (∀ z, (q26 tk av).testBit z = true → av.testBit z = true) ∧
    q3 N (q26 tk av) = min tk (q3 N av) := by
  induction tk generalizing av with
  | zero =>
    simp [q26, q78]
  | succ tk ih =>
    unfold q26
    by_cases hav0 : av = 0
    · subst hav0; simp [q78]
    · rw [if_neg hav0]
      obtain ⟨_, hlsb, htb_q, hprev, hprev_lt⟩ :=
        q110 hav0 (lt_of_lt_of_le hav (Nat.pow_le_pow_right (by omega) hN))
      set q := ctz128 (av - (av &&& (av - 1)))
      have hqN : q < N := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [this] at htb_q; cases htb_q
      have hprev_ltN : av &&& (av - 1) < 2 ^ N := lt_of_lt_of_le hprev_lt hav.le
      obtain ⟨htl_lt, htl_sub, htl_card⟩ := ih hprev_ltN
      dsimp only
      rw [hlsb]
      have hprev_q : (av &&& (av - 1)).testBit q = false := by
        rw [hprev, Nat.testBit_xor, htb_q, Nat.one_shiftLeft, Nat.testBit_two_pow_self]; rfl
      have htl_q : (q26 tk (av &&& (av - 1))).testBit q = false := by
        by_contra hct; simp only [Bool.not_eq_false] at hct
        have := htl_sub q hct; rw [hprev_q] at this; cases this
      have hor_comm : (1 <<< q) ||| q26 tk (av &&& (av - 1)) =
          q26 tk (av &&& (av - 1)) ||| (1 <<< q) := Nat.lor_comm _ _
      refine ⟨q16 fun z hz => ?_, fun z hz => ?_, ?_⟩
      · rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          decide_eq_false (show q ≠ z by omega), Bool.false_or]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le htl_lt (Nat.pow_le_pow_right (by omega) hz))
      · simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow,
          Bool.or_eq_true, decide_eq_true_eq] at hz
        rcases hz with rfl | hz
        · exact htb_q
        · have hpz := htl_sub z hz
          rw [hprev, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hpz
          by_cases hqz : q = z
          · subst hqz; exact htb_q
          · rwa [decide_eq_false hqz, Bool.xor_false] at hpz
      · rw [hor_comm, q119 hqN htl_q, htl_card]
        have hav_card : q3 N av = q3 N (av &&& (av - 1)) + 1 := by
          rw [hprev]; exact q95 hqN htb_q
        omega

lemma branchBits_spec {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) {mode6 : Bool}
    {step : Nat → Nat → Nat → Nat → Nat → Nat}
    {chosen forb wsum isoMask tk av acc : ℕ}
    (hstep : ∀ nc nf nw niso acc0,
      q52 l k nc nf nw niso →
      q3 ((6 + k) * (6 + l)) nc = q3 ((6 + k) * (6 + l)) chosen + 1 →
      step nc nf nw niso acc0 =
        acc0 + ∑ S ∈ ValidSet l k mode6 nc nf, q37 (q19 l k mode6) S 0)
    (hinv : q52 l k chosen forb wsum isoMask)
    (hav_lt : av < 2 ^ ((6 + k) * (6 + l)))
    (hav_disj : av &&& forb = 0) :
    q76 (q19 l k mode6) step chosen wsum isoMask tk av forb acc =
      acc + ∑ S ∈ (ValidSet l k mode6 chosen forb).filter (fun S => (S &&& q26 tk av) ≠ 0),
        q37 (q19 l k mode6) S 0 := by
  set N := (6 + k) * (6 + l) with hN_def
  induction tk generalizing av forb acc with
  | zero =>
    simp [q76, q26]
  | succ tk ih =>
    unfold q76 q26
    cases hbeq : Nat.beq av 0 with
    | true =>
      have hav0 := Nat.eq_of_beq_eq_true hbeq
      subst hav0; simp
    | false =>
      have hav0 := Nat.ne_of_beq_eq_false hbeq
      rw [if_neg hav0]
      obtain ⟨_, hlsb, htb_q, hprev, hprev_lt⟩ :=
        q110 hav0 (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      set q := ctz128 (av - (av &&& (av - 1))) with hq_def
      have hqN : q < N := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [this] at htb_q; cases htb_q
      have hfq : forb.testBit q = false := by
        by_contra hft; simp only [Bool.not_eq_false] at hft
        have : (av &&& forb).testBit q = false := by rw [hav_disj]; simp
        rw [Nat.testBit_and, htb_q, hft] at this; cases this
      have hcq : chosen.testBit q = false := by
        by_contra hct; simp only [Bool.not_eq_false] at hct
        have : (chosen &&& forb).testBit q = true := by rw [hinv.2.2.1]; exact hct
        rw [Nat.testBit_and, hfq, Bool.and_false] at this; cases this
      dsimp only
      simp only [withNat_eq]
      conv_lhs => rw [← hq_def, hlsb]
      have hadd := addCell_spec (mode6 := mode6) (by rw [← hN_def]; exact hN) hinv
        (by rw [← hN_def]; exact hqN) hfq
      dsimp only at hadd
      rw [← hN_def] at hadd
      let ctx := q19 l k mode6
      have hadd_cont : ∀ (P : ℕ → ℕ → ℕ → ℕ → Bool → Prop) (f : ℕ → ℕ → ℕ → ℕ → Bool → ℕ),
          addCell ctx chosen forb wsum isoMask q (1 <<< q) P →
          (∀ nc nf nw niso ok, P nc nf nw niso ok → f nc nf nw niso ok =
            acc + (∑ S ∈ (ValidSet l k mode6 chosen forb).filter (fun S => S.testBit q = true),
              q37 ctx S 0) +
            (∑ S ∈ (ValidSet l k mode6 chosen (forb ||| (1 <<< q))).filter
              (fun S => (S &&& q26 tk (av &&& (av - 1))) ≠ 0), q37 ctx S 0)) →
          addCell ctx chosen forb wsum isoMask q (1 <<< q) f =
            acc + (∑ S ∈ (ValidSet l k mode6 chosen forb).filter (fun S => S.testBit q = true),
              q37 ctx S 0) +
            (∑ S ∈ (ValidSet l k mode6 chosen (forb ||| (1 <<< q))).filter
              (fun S => (S &&& q26 tk (av &&& (av - 1))) ≠ 0), q37 ctx S 0) := by
        intro P f hP hf
        unfold addCell at hP ⊢
        rcases hget : q23.get (0, 0) 7 ctx.cellTree q with ⟨wq, nbm_q⟩
        simp only [hget, withNat_eq] at hP ⊢
        cases h1 : Nat.beq (chosen &&& nbm_q) 0 <;> simp only [h1] at hP ⊢
        · exact hf _ _ _ _ _ hP
        · cases h2 : Nat.beq (nbm_q &&& (ctx.allMask ^^^ q106 16 _ ctx.winTree (forb ||| (1 <<< q)))) 0 <;>
            simp only [h2] at hP ⊢ <;> exact hf _ _ _ _ _ hP
      have hinv_nfcur : q52 l k chosen (forb ||| (1 <<< q)) wsum isoMask := by
        unfold q52 at hinv ⊢; dsimp only at hinv ⊢; rw [← hN_def] at hinv ⊢
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv
        refine ⟨h1, q16 fun z hz => ?_, ?_, h4, h5, fun wi hwi hw4 => ?_, h7, h8⟩
        · simp [Nat.testBit_or, Nat.one_shiftLeft,
            Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) hz)),
            show q ≠ z by omega]
        · apply Nat.eq_of_testBit_eq; intro z
          simp only [Nat.testBit_and, Nat.testBit_or]
          cases hcz : chosen.testBit z with
          | false => simp
          | true =>
            have hfz : (chosen &&& forb).testBit z = true := by rw [h3]; exact hcz
            rw [Nat.testBit_and, hcz, Bool.true_and] at hfz
            simp [hfz]
        · have hw_fb := h6 wi hwi hw4
          apply Nat.eq_of_testBit_eq; intro z
          simp only [Nat.testBit_and, Nat.testBit_or]
          cases hwz : (q4 l k wi).testBit z with
          | false => simp
          | true =>
            have hfz : (q4 l k wi &&& forb).testBit z = true := by rw [hw_fb]; exact hwz
            rw [Nat.testBit_and, hwz, Bool.true_and] at hfz
            simp [hfz]
      have hprev_ltN : av &&& (av - 1) < 2 ^ N := lt_of_lt_of_le hprev_lt hav_lt.le
      have hprev_disj : (av &&& (av - 1)) &&& (forb ||| (1 <<< q)) = 0 := by
        apply Nat.eq_of_testBit_eq; intro z
        rw [hprev]
        simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.one_shiftLeft,
          Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hqz : q = z
        · subst hqz; simp [htb_q]
        · simp only [decide_eq_false hqz, Bool.xor_false, Bool.or_false]
          have : (av &&& forb).testBit z = false := by rw [hav_disj]; simp
          rwa [Nat.testBit_and] at this
      rw [hadd_cont _ _ hadd]
      · have hv_nfcur : ValidSet l k mode6 chosen (forb ||| (1 <<< q)) =
            (ValidSet l k mode6 chosen forb).filter (fun S => S.testBit q = false) := by
          ext S
          simp only [ValidSet, mem_filter, mem_range]
          refine ⟨fun ⟨hS, hv, hS_nf⟩ => ⟨⟨hS, hv, ?_⟩, ?_⟩, fun ⟨⟨hS, hv, hS_fb⟩, hSq⟩ => ⟨hS, hv, ?_⟩⟩
          · apply Nat.eq_of_testBit_eq; intro z
            have h1 : (S &&& (forb ||| (1 <<< q))).testBit z = chosen.testBit z := by rw [hS_nf]
            by_cases hqz : q = z
            · subst hqz; simp [Nat.testBit_and, hfq, hcq]
            · simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, hqz] using h1
          · have h1 : (S &&& (forb ||| (1 <<< q))).testBit q = chosen.testBit q := by rw [hS_nf]
            simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, hcq] using h1
          · apply Nat.eq_of_testBit_eq; intro z
            by_cases hqz : q = z
            · subst hqz; simp [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, hSq, hcq]
            · have h1 : (S &&& forb).testBit z = chosen.testBit z := by rw [hS_fb]
              simpa [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, hqz] using h1
        rw [hv_nfcur, filter_filter, add_assoc]
        congr 1
        let V := ValidSet l k mode6 chosen forb
        let A := V.filter (fun S => S.testBit q = true)
        let B := V.filter (fun S => S.testBit q = false ∧ (S &&& q26 tk (av &&& (av - 1))) ≠ 0)
        have hdisj : Disjoint A B := by
          rw [disjoint_left]; intro S hA hB
          simp only [A, B, mem_filter] at hA hB
          rw [hA.2] at hB; exact Bool.false_ne_true hB.2.1.symm
        rw [← sum_union hdisj]
        congr 1; ext S
        simp only [A, B, mem_union, mem_filter]
        rw [hlsb]
        refine ⟨?_, ?_⟩
        · rintro (⟨hV, hSq⟩ | ⟨hV, _, hne⟩)
          · refine ⟨hV, fun h0 => ?_⟩
            have : (S &&& ((1 <<< q) ||| q26 tk (av &&& (av - 1)))).testBit q = true := by
              simp [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, hSq]
            rw [h0] at this; simp at this
          · refine ⟨hV, fun h0 => hne ?_⟩
            apply Nat.eq_of_testBit_eq; intro z
            have : (S &&& ((1 <<< q) ||| q26 tk (av &&& (av - 1)))).testBit z = false := by
              rw [h0]; simp
            simp only [Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_left, Bool.or_eq_false_iff] at this
            simpa [Nat.testBit_and] using this.2
        · rintro ⟨hV, hne⟩
          cases hSq : S.testBit q with
          | true => exact Or.inl ⟨hV, rfl⟩
          | false =>
            refine Or.inr ⟨hV, rfl, fun h0 => hne ?_⟩
            apply Nat.eq_of_testBit_eq; intro z
            simp only [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
            by_cases hqz : q = z
            · subst hqz; simp [hSq]
            · have : (S &&& q26 tk (av &&& (av - 1))).testBit z = false := by rw [h0]; simp
              rw [Nat.testBit_and] at this
              simp [hqz, this]
      · intro nc nf nw niso ok hok
        cases ok with
        | false =>
          dsimp only at hok ⊢
          rw [ih hinv_nfcur hprev_disj hprev_ltN, hok, sum_empty, add_zero]
        | true =>
          dsimp only at hok ⊢
          rcases hok with ⟨hinv1, hcard1, hv1⟩
          rw [ih hinv_nfcur hprev_disj hprev_ltN, hstep nc nf nw niso acc hinv1 hcard1, hv1]

/-! ### `q28` and MRV selector specifications -/

def q28 (l k : ℕ) (mode6 : Bool) (chosen forb bAv bTk : ℕ) : Prop :=
  0 < bTk ∧ bAv < 2 ^ ((6 + k) * (6 + l)) ∧ bAv &&& forb = 0 ∧
  ∀ S ∈ ValidSet l k mode6 chosen forb, (S &&& q26 bTk bAv) ≠ 0

private lemma q109 {N av tk : ℕ} (hN : N ≤ 128) (hav : av < 2 ^ N)
    (htk : q3 N av ≤ tk) : q26 tk av = av := by
  obtain ⟨hlt, hsub, hcard⟩ := takeLsbs_spec hN hav
  exact eq_of_submask_of_bitCard_eq hlt hav (fun z _ hz => hsub z hz) (by omega)

private lemma single_bit_card_one {N av : ℕ} (hN : N ≤ 128) (hav0 : av ≠ 0)
    (hav : av < 2 ^ N) (hprev0 : av &&& (av - 1) = 0) : q3 N av = 1 := by
  obtain ⟨_, _, htb_q, hprev, _⟩ :=
    q110 hav0 (lt_of_lt_of_le hav (Nat.pow_le_pow_right (by omega) hN))
  set q := ctz128 (av - (av &&& (av - 1)))
  have hqN : q < N := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
    rw [this] at htb_q; cases htb_q
  rw [q95 hqN htb_q, ← hprev, hprev0, q78]

private lemma mask_must_intersect_notForb {N chosen forb m : ℕ} {l k : ℕ} {mode6 : Bool}
    (hN_eq : N = (6 + k) * (6 + l))
    (hm_lt : m < 2 ^ N)
    (hcm : chosen &&& m = 0) :
    let notForb := ((q19 l k mode6).allMask ^^^ forb)
    (m &&& notForb) < 2 ^ N ∧
    (m &&& notForb) &&& forb = 0 ∧
    ∀ S ∈ ValidSet l k mode6 chosen forb, (S &&& m) ≠ 0 → (S &&& (m &&& notForb)) ≠ 0 := by
  intro notForb
  subst hN_eq
  set N := (6 + k) * (6 + l) with hN_def
  have hallM_tb : ∀ z, (q19 l k mode6).allMask.testBit z = decide (z < N) := by
    intro z; simp only [q19, Nat.one_shiftLeft, ← hN_def]
    exact Nat.testBit_two_pow_sub_one N z
  refine ⟨lt_of_le_of_lt Nat.and_le_left hm_lt, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro z
    by_cases hz : z < N
    · simp only [notForb, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
        hallM_tb z, decide_eq_true hz]
      cases forb.testBit z <;> cases m.testBit z <;> rfl
    · have hmz : m.testBit z = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [Nat.testBit_and, hmz]
  · intro S hS hSm h0
    simp only [ValidSet, mem_filter, mem_range, ← hN_def] at hS
    obtain ⟨hS_lt, _, hS_fb⟩ := hS
    apply hSm
    apply Nat.eq_of_testBit_eq; intro z
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hz : z < N
    · by_cases hfz : forb.testBit z = true
      · have hSz : S.testBit z = chosen.testBit z := by
          have h1 : (S &&& forb).testBit z = chosen.testBit z := by rw [hS_fb]
          simpa [Nat.testBit_and, hfz] using h1
        have hcm_z : (chosen &&& m).testBit z = false := by rw [hcm]; simp
        rw [Nat.testBit_and] at hcm_z
        rwa [hSz]
      · simp only [Bool.not_eq_true] at hfz
        have h1 : (S &&& (m &&& notForb)).testBit z = false := by rw [h0]; simp
        simpa [notForb, Nat.testBit_and, Nat.testBit_xor, hallM_tb z, hz, hfz] using h1
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hS_lt (Nat.pow_le_pow_right (by omega) (by omega))),
        Bool.false_and]

lemma findIsoSWAR_spec {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) {mode6 : Bool}
    {chosen forb wsum isoMask : ℕ}
    (hinv : q52 l k chosen forb wsum isoMask)
    (hiso_ne : isoMask ≠ 0) :
    let ctx := q19 l k mode6
    let notForb := ctx.allMask ^^^ forb
    let res := q64 ctx notForb 16 isoMask 0 999
    (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
      q28 l k mode6 chosen forb res.1 res.2 := by
  intro ctx notForb
  unfold q52 at hinv; dsimp only at hinv
  set N := (6 + k) * (6 + l) with hN_def
  suffices haux : ∀ fuel tmp bestAv bestLen,
      tmp < 2 ^ N →
      (∀ z, tmp.testBit z = true → isoMask.testBit z = true) →
      (q28 l k mode6 chosen forb bestAv bestLen ∨
        (bestLen = 999 ∧ tmp ≠ 0 ∧ 0 < fuel)) →
      let res := q64 ctx notForb fuel tmp bestAv bestLen
      (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
        q28 l k mode6 chosen forb res.1 res.2 from
    haux 16 isoMask 0 999 hinv.2.2.2.2.2.2.1 (fun _ h => h) (Or.inr ⟨rfl, hiso_ne, by omega⟩)
  intro fuel
  induction fuel with
  | zero =>
    intro tmp bestAv bestLen _ _ hpre
    rcases hpre with hgood | ⟨_, _, hpos⟩
    · exact Or.inr hgood
    · omega
  | succ fuel ih =>
    intro tmp bestAv bestLen htmp_lt htmp_sub hpre
    unfold q64
    cases hbeq : Nat.beq tmp 0 with
    | true =>
      have ht0 := Nat.eq_of_beq_eq_true hbeq
      rcases hpre with hgood | ⟨_, hne, _⟩
      · exact Or.inr hgood
      · exact absurd ht0 hne
    | false =>
      have ht_ne := Nat.ne_of_beq_eq_false hbeq
      obtain ⟨_, _, htb_p, hprev, hprev_lt⟩ :=
        q110 ht_ne (lt_of_lt_of_le htmp_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      set p := ctz128 (tmp - (tmp &&& (tmp - 1))) with hp_def
      have hpN : p < N := by
        by_contra hge
        have := Nat.testBit_lt_two_pow (lt_of_lt_of_le htmp_lt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
        rw [this] at htb_p; cases htb_p
      have hiso_p : isoMask.testBit p = true := htmp_sub p htb_p
      rw [hinv.2.2.2.2.2.2.2 p hpN, decide_eq_true_iff] at hiso_p
      obtain ⟨hcp, hcn0⟩ := hiso_p
      have hget_p : q23.get (0, 0) 7 ctx.cellTree p = q42 l k p := by
        have := q23.get_buildArrTree (0, 0) (q42 l k) 7 0 1 p (by omega)
        simpa [ctx, q19] using this
      dsimp only
      simp only [withNat_eq]
      rw [← hp_def, hget_p]
      obtain ⟨_, hnbm_lt, _⟩ := q102 (l := l) (k := k) (by rw [← hN_def]; exact hpN)
      rw [← hN_def] at hnbm_lt
      obtain ⟨hav_lt, hav_disj, hav_inter⟩ :=
        mask_must_intersect_notForb (chosen := chosen) (forb := forb) (m := nbmOf l k p)
          (l := l) (k := k) (mode6 := mode6) hN_def hnbm_lt hcn0
      have hS_nbm : ∀ S ∈ ValidSet l k mode6 chosen forb, (S &&& nbmOf l k p) ≠ 0 := by
        intro S hS
        simp only [ValidSet, mem_filter, mem_range] at hS
        have hSp : S.testBit p = true := by
          have h1 : (S &&& forb).testBit p = chosen.testBit p := by rw [hS.2.2]
          rw [hcp, Nat.testBit_and] at h1
          exact (Bool.and_eq_true _ _).mp h1 |>.1
        exact hS.2.1.2.2.1 p (by rw [← hN_def]; exact hpN) hSp
      set av := nbmOf l k p &&& notForb with hav_def
      change (let res := match Nat.beq av 0 with
        | true => (0, 0)
        | false =>
          match Nat.beq (av &&& (av - 1)) 0 with
          | true => (av, 1)
          | false =>
            match Nat.blt (q75 av) bestLen with
            | true => q64 ctx notForb fuel (tmp &&& (tmp - 1)) av (q75 av)
            | false => q64 ctx notForb fuel (tmp &&& (tmp - 1)) bestAv bestLen
        (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨ q28 l k mode6 chosen forb res.1 res.2)
      cases hav0_b : Nat.beq av 0 with
      | true =>
        dsimp only
        have hav0 := Nat.eq_of_beq_eq_true hav0_b
        refine Or.inl ⟨rfl, eq_empty_iff_forall_notMem.mpr fun S hS => ?_⟩
        apply hav_inter S hS (hS_nbm S hS)
        rw [hav0, Nat.and_zero]
      | false =>
        dsimp only
        have hav_ne := Nat.ne_of_beq_eq_false hav0_b
        have hprev_sub : ∀ z, (tmp &&& (tmp - 1)).testBit z = true → isoMask.testBit z = true := by
          intro z hz
          rw [hprev, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow] at hz
          by_cases hpz : p = z
          · subst hpz; exact htmp_sub p htb_p
          · simp only [decide_eq_false hpz, Bool.xor_false] at hz
            exact htmp_sub z hz
        cases h1_b : Nat.beq (av &&& (av - 1)) 0 with
        | true =>
          dsimp only
          have hcard1 := single_bit_card_one (N := N) (by omega) hav_ne hav_lt (Nat.eq_of_beq_eq_true h1_b)
          refine Or.inr ⟨by omega, by rw [← hN_def]; exact hav_lt, hav_disj, fun S hS => ?_⟩
          rw [q109 (N := N) (by omega) hav_lt (by omega)]
          exact hav_inter S hS (hS_nbm S hS)
        | false =>
          dsimp only
          have hpop : q75 av = q3 N av := pop128_eq (by omega) hav_lt
          have hgood_av : q28 l k mode6 chosen forb av (q75 av) := by
            have hpos : 0 < q3 N av := by
              obtain ⟨_, _, htb0, _, _⟩ :=
                q110 hav_ne (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (by omega)))
              set q0 := ctz128 (av - (av &&& (av - 1)))
              have hq0N : q0 < N := by
                by_contra hge
                have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
                rw [this] at htb0; cases htb0
              exact card_pos.mpr ⟨q0, mem_filter.mpr ⟨mem_range.mpr hq0N, htb0⟩⟩
            refine ⟨by omega, by rw [← hN_def]; exact hav_lt, hav_disj, fun S hS => ?_⟩
            rw [q109 (N := N) (by omega) hav_lt (by omega)]
            exact hav_inter S hS (hS_nbm S hS)
          cases hblt : Nat.blt (q75 av) bestLen with
          | true =>
            exact ih (tmp &&& (tmp - 1)) av (q75 av)
              (lt_of_lt_of_le hprev_lt htmp_lt.le) hprev_sub (Or.inl hgood_av)
          | false =>
            rcases hpre with hgood_best | ⟨hb999, _, _⟩
            · exact ih (tmp &&& (tmp - 1)) bestAv bestLen
                (lt_of_lt_of_le hprev_lt htmp_lt.le) hprev_sub (Or.inl hgood_best)
            · exfalso
              have hleN : q75 av ≤ 100 := by rw [hpop]; exact (q118 N av).trans hN
              rw [hb999, nat_blt_eq] at hblt
              simp only [decide_eq_false_iff_not] at hblt; omega

lemma findReqSWAR_spec {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) {mode6 : Bool}
    {chosen forb : ℕ} :
    let ctx := q19 l k mode6
    let notForb := ctx.allMask ^^^ forb
    let res := q73 chosen notForb ctx.reqMasks 0 999
    (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
      res.2 = 999 ∨
      q28 l k mode6 chosen forb res.1 res.2 := by
  intro ctx notForb
  set N := (6 + k) * (6 + l) with hN_def
  suffices haux : ∀ rlist bestAv bestTake,
      (∀ rm ∈ rlist, rm ∈ ctx.reqMasks) →
      (bestTake = 999 ∨ q28 l k mode6 chosen forb bestAv bestTake) →
      let res := q73 chosen notForb rlist bestAv bestTake
      (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
        res.2 = 999 ∨
        q28 l k mode6 chosen forb res.1 res.2 from
    haux ctx.reqMasks 0 999 (fun _ h => h) (Or.inl rfl)
  intro rlist
  induction rlist with
  | nil =>
    intro bestAv bestTake _ hpre
    rcases hpre with h999 | hgood
    · exact Or.inr (Or.inl h999)
    · exact Or.inr (Or.inr hgood)
  | cons rm rest ih =>
    intro bestAv bestTake hsub hpre
    unfold q73
    cases hcm_b : Nat.beq (chosen &&& rm) 0 with
    | false =>
      exact ih bestAv bestTake (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hpre
    | true =>
      simp only [withNat_eq]
      have hrm_mem : rm ∈ ctx.reqMasks := hsub rm List.mem_cons_self
      have hrm_lt : rm < 2 ^ N := by rw [hN_def]; exact reqMasks_lt hrm_mem
      obtain ⟨hav_lt, hav_disj, hav_inter⟩ :=
        mask_must_intersect_notForb (chosen := chosen) (forb := forb) (m := rm)
          (l := l) (k := k) (mode6 := mode6) hN_def hrm_lt (Nat.eq_of_beq_eq_true hcm_b)
      have hS_rm : ∀ S ∈ ValidSet l k mode6 chosen forb, (S &&& rm) ≠ 0 := by
        intro S hS
        simp only [ValidSet, mem_filter, mem_range] at hS
        exact hS.2.1.2.2.2.1 rm hrm_mem
      set av := rm &&& notForb with hav_def
      cases hav0_b : Nat.beq av 0 with
      | true =>
        dsimp only
        have hav0 := Nat.eq_of_beq_eq_true hav0_b
        refine Or.inl ⟨rfl, eq_empty_iff_forall_notMem.mpr fun S hS => ?_⟩
        apply hav_inter S hS (hS_rm S hS)
        rw [hav0, Nat.and_zero]
      | false =>
        dsimp only
        have hav_ne := Nat.ne_of_beq_eq_false hav0_b
        cases h1_b : Nat.beq (av &&& (av - 1)) 0 with
        | true =>
          dsimp only
          have hcard1 := single_bit_card_one (N := N) (by omega) hav_ne hav_lt (Nat.eq_of_beq_eq_true h1_b)
          refine Or.inr (Or.inr ⟨by omega, by rw [← hN_def]; exact hav_lt, hav_disj, fun S hS => ?_⟩)
          rw [q109 (N := N) (by omega) hav_lt (by omega)]
          exact hav_inter S hS (hS_rm S hS)
        | false =>
          dsimp only
          have hpop : q75 av = q3 N av := pop128_eq (by omega) hav_lt
          have hgood_av : q28 l k mode6 chosen forb av (q75 av) := by
            have hpos : 0 < q3 N av := by
              obtain ⟨_, _, htb0, _, _⟩ :=
                q110 hav_ne (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (by omega)))
              set q0 := ctz128 (av - (av &&& (av - 1)))
              have hq0N : q0 < N := by
                by_contra hge
                have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
                rw [this] at htb0; cases htb0
              exact card_pos.mpr ⟨q0, mem_filter.mpr ⟨mem_range.mpr hq0N, htb0⟩⟩
            refine ⟨by omega, by rw [← hN_def]; exact hav_lt, hav_disj, fun S hS => ?_⟩
            rw [q109 (N := N) (by omega) hav_lt (by omega)]
            exact hav_inter S hS (hS_rm S hS)
          cases Nat.blt (q75 av) bestTake with
          | true =>
            exact ih av (q75 av) (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (Or.inr hgood_av)
          | false =>
            exact ih bestAv bestTake (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hpre

lemma findWinSWAR_spec {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) {mode6 : Bool}
    {chosen forb wsum isoMask avR tkR : ℕ}
    (hinv : q52 l k chosen forb wsum isoMask)
    (hw_ne : wsum ≠ q93)
    (hpreR : tkR = 999 ∨ q28 l k mode6 chosen forb avR tkR) :
    let ctx := q19 l k mode6
    let notForb := ctx.allMask ^^^ forb
    let res := q65 notForb wsum ctx.winList avR tkR
    (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
      q28 l k mode6 chosen forb res.1 res.2 := by
  intro ctx notForb
  unfold q52 at hinv; dsimp only at hinv
  set N := (6 + k) * (6 + l) with hN_def
  have hex_lt4 : ∃ wi < 16, ((wsum >>> (wi * 4)) &&& 15) < 4 := by
    by_contra hall
    push Not at hall
    apply hw_ne
    rw [hinv.2.2.2.2.1, q81]
    unfold q12
    refine sum_congr rfl fun wi hwi => ?_
    dsimp only
    have hwi16 := mem_range.mp hwi
    have hex := q39 (W := 4) (M := 16)
      (f := fun m => q3 N (chosen &&& q4 l k m))
      (fun m hm => lt_of_le_of_lt (hinv.2.2.2.1 m hm) (by omega)) hwi16
    have hge4 := hall wi hwi16
    rw [hinv.2.2.2.2.1, mul_comm wi 4, show (15 : ℕ) = 2 ^ 4 - 1 by decide, hex] at hge4
    have hle4 := hinv.2.2.2.1 wi hwi16
    have : q3 N (chosen &&& q4 l k wi) = 4 := by omega
    rw [this]
  have hwlist_eq : ctx.winList = (List.range 16).map (fun wi => q4 l k wi) := by
    have := winList_spec l k 16 0 rfl
    simpa [ctx, q19] using this
  suffices haux : ∀ n wi0 bestAv bestTake, wi0 + n = 16 →
      (q28 l k mode6 chosen forb bestAv bestTake ∨
        (bestTake = 999 ∧ ∃ wi, wi0 ≤ wi ∧ wi < 16 ∧
          ((wsum >>> (wi * 4)) &&& 15) < 4)) →
      let res := q65 notForb (wsum >>> (wi0 * 4))
        ((List.range n).map (fun t => q4 l k (wi0 + t))) bestAv bestTake
      (res.2 = 0 ∧ ValidSet l k mode6 chosen forb = ∅) ∨
        q28 l k mode6 chosen forb res.1 res.2 by
    have h0 := haux 16 0 avR tkR rfl (by
      rcases hpreR with h999 | hgood
      · obtain ⟨wi, hwi, hlt4⟩ := hex_lt4
        exact Or.inr ⟨h999, wi, Nat.zero_le _, hwi, hlt4⟩
      · exact Or.inl hgood)
    simpa [hwlist_eq] using h0
  intro n
  induction n with
  | zero =>
    intro wi0 bestAv bestTake hsum hpre
    rcases hpre with hgood | ⟨_, wi, hge, hlt, _⟩
    · exact Or.inr hgood
    · omega
  | succ n ih =>
    intro wi0 bestAv bestTake hsum hpre
    have hwi : wi0 < 16 := by omega
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hrest_eq : ((List.range n).map ((fun t => q4 l k (wi0 + t)) ∘ Nat.succ)) =
        (List.range n).map (fun t => q4 l k (wi0 + 1 + t)) := by
      apply List.map_congr_left; intro t _
      simp [Function.comp_apply, show wi0 + (t + 1) = wi0 + 1 + t by omega]
    rw [hrest_eq, add_zero]
    unfold q65
    dsimp only
    simp only [withNat_eq]
    have hws_next : (wsum >>> (wi0 * 4)) >>> 4 = wsum >>> ((wi0 + 1) * 4) := by
      rw [← Nat.shiftRight_add]; congr 1; ring
    set wi := wi0
    set cnt := (wsum >>> (wi * 4)) &&& 15 with hcnt_def
    have hcnt_eq : cnt = q3 N (chosen &&& q4 l k wi) := by
      have hex := q39 (W := 4) (M := 16)
        (f := fun m => q3 N (chosen &&& q4 l k m))
        (fun m hm => lt_of_le_of_lt (hinv.2.2.2.1 m hm) (by omega)) hwi
      simpa [cnt, hinv.2.2.2.2.1, mul_comm 4 wi, show (2 ^ 4 - 1 : ℕ) = 15 by decide] using hex
    have hcnt_le4 : cnt ≤ 4 := by rw [hcnt_eq]; exact hinv.2.2.2.1 wi hwi
    have hbit2_iff : ((wsum >>> (wi * 4)) &&& 4 = 0) ↔ cnt < 4 := by
      have hcnt_tb2 : cnt.testBit 2 = (wsum >>> (wi * 4)).testBit 2 := by
        simp [cnt, Nat.testBit_and, show (15 : ℕ).testBit 2 = true by decide]
      have hlt4_tb2 : cnt < 4 ↔ cnt.testBit 2 = false := by
        have hcases : cnt = 0 ∨ cnt = 1 ∨ cnt = 2 ∨ cnt = 3 ∨ cnt = 4 := by omega
        rcases hcases with h | h | h | h | h <;> rw [h] <;> decide
      rw [hlt4_tb2, hcnt_tb2]
      constructor
      · intro h0
        have h1 : ((wsum >>> (wi * 4)) &&& 4).testBit 2 = false := by rw [h0]; simp
        simpa [Nat.testBit_and, show (4 : ℕ).testBit 2 = true by decide] using h1
      · intro hf
        apply Nat.eq_of_testBit_eq; intro z
        rw [Nat.testBit_and, Nat.zero_testBit]
        by_cases hz : z = 2
        · subst hz; simp [hf]
        · have h4f : (4 : ℕ).testBit z = false := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.testBit_two_pow]
            exact decide_eq_false (fun h => hz h.symm)
          simp [h4f]
    cases hbit4 : Nat.beq ((wsum >>> (wi * 4)) &&& 4) 0 with
    | false =>
      dsimp only
      have hge4 : 4 ≤ cnt := by
        have hne := Nat.ne_of_beq_eq_false hbit4
        by_contra hlt; exact hne (hbit2_iff.mpr (by omega))
      rw [hws_next]
      apply ih (wi + 1) bestAv bestTake (by omega)
      rcases hpre with hgood | ⟨hb999, wi', hge', hlt', hlt4'⟩
      · exact Or.inl hgood
      · by_cases heq : wi' = wi
        · exfalso; rw [heq, ← hcnt_def] at hlt4'; omega
        · exact Or.inr ⟨hb999, wi', by omega, hlt', hlt4'⟩
    | true =>
      dsimp only
      have hcnt_lt4 : cnt < 4 := hbit2_iff.mp (Nat.eq_of_beq_eq_true hbit4)
      have hand3_eq : ((wsum >>> (wi * 4)) &&& 3) = cnt := by
        apply Nat.eq_of_testBit_eq; intro z
        rw [Nat.testBit_and]
        by_cases hz : z < 2
        · have h3 : (3 : ℕ).testBit z = true := by interval_cases z <;> decide
          have h15 : (15 : ℕ).testBit z = true := by interval_cases z <;> decide
          simp [cnt, Nat.testBit_and, h3, h15]
        · have h3 : (3 : ℕ).testBit z = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3 < 2 ^ 2 by decide) (Nat.pow_le_pow_right (by omega) (by omega)))
          have hc : cnt.testBit z = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (show cnt < 2 ^ 2 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [h3, hc]
      rw [hand3_eq]
      set av := q4 l k wi &&& notForb with hav_def
      have hwm_lt : q4 l k wi < 2 ^ N := by rw [hN_def]; exact winMask_lt hwi
      have hallM_tb : ∀ z, ctx.allMask.testBit z = decide (z < N) := by
        intro z; simp only [ctx, q19, Nat.one_shiftLeft, ← hN_def]
        exact Nat.testBit_two_pow_sub_one N z
      have hav_lt : av < 2 ^ N := lt_of_le_of_lt Nat.and_le_left hwm_lt
      have hav_disj : av &&& forb = 0 := by
        apply Nat.eq_of_testBit_eq; intro z
        by_cases hz : z < N
        · simp only [av, notForb, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
            hallM_tb z, decide_eq_true hz]
          cases forb.testBit z <;> cases (q4 l k wi).testBit z <;> rfl
        · have hwm_z : (q4 l k wi).testBit z = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hwm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [av, Nat.testBit_and, hwm_z]
      have hpop : q75 av = q3 N av := pop128_eq (by omega) hav_lt
      have hS_split : ∀ S ∈ ValidSet l k mode6 chosen forb,
          q3 N (S &&& q4 l k wi) = cnt + q3 N (S &&& av) := by
        intro S hS
        simp only [ValidSet, mem_filter, mem_range, ← hN_def] at hS
        obtain ⟨hS_lt, _, hS_fb⟩ := hS
        have heq_or : S &&& q4 l k wi = (chosen &&& q4 l k wi) ||| (S &&& av) := by
          apply Nat.eq_of_testBit_eq; intro z
          by_cases hz : z < N
          · by_cases hfz : forb.testBit z = true
            · have hSz : S.testBit z = chosen.testBit z := by
                have h1 : (S &&& forb).testBit z = chosen.testBit z := by rw [hS_fb]
                simpa [Nat.testBit_and, hfz] using h1
              simp [av, notForb, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
                hallM_tb z, hz, hfz, hSz]
            · simp only [Bool.not_eq_true] at hfz
              have hcz : chosen.testBit z = false := by
                by_contra hct; simp only [Bool.not_eq_false] at hct
                have : (chosen &&& forb).testBit z = true := by rw [hinv.2.2.1]; exact hct
                rw [Nat.testBit_and, hfz] at this; simp at this
              simp [av, notForb, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
                hallM_tb z, hz, hfz, hcz]
          · have hwm_z : (q4 l k wi).testBit z = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hwm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [av, Nat.testBit_and, Nat.testBit_or, hwm_z]
        have hdisj_or : (chosen &&& q4 l k wi) &&& (S &&& av) = 0 := by
          apply Nat.eq_of_testBit_eq; intro z
          by_cases hz : z < N
          · simp only [av, notForb, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit,
              hallM_tb z, decide_eq_true hz]
            cases hfz : forb.testBit z with
            | true =>
              cases chosen.testBit z <;> cases (q4 l k wi).testBit z <;> cases S.testBit z <;> rfl
            | false =>
              have hcz : chosen.testBit z = false := by
                by_contra hct; simp only [Bool.not_eq_false] at hct
                have : (chosen &&& forb).testBit z = true := by rw [hinv.2.2.1]; exact hct
                rw [Nat.testBit_and, hfz] at this; simp at this
              simp [hcz]
          · have hwm_z : (q4 l k wi).testBit z = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hwm_lt (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [av, Nat.testBit_and, hwm_z]
        rw [heq_or, bitCard_disjoint_or hdisj_or, ← hcnt_eq]
      have h_empty : q3 N av < 4 - cnt → ValidSet l k mode6 chosen forb = ∅ := by
        intro hc_lt
        refine eq_empty_iff_forall_notMem.mpr fun S hS => ?_
        have h4 : q3 N (S &&& q4 l k wi) = 4 := by
          simp only [ValidSet, mem_filter] at hS
          have := hS.2.1.2.1 wi hwi; rwa [← hN_def] at this
        have hle_av : q3 N (S &&& av) ≤ q3 N av :=
          bitCard_mono fun z _ hz => by rw [Nat.testBit_and] at hz; exact (Bool.and_eq_true _ _).mp hz |>.2
        have hsp := hS_split S hS
        omega
      have h_good : 4 - cnt ≤ q3 N av → q28 l k mode6 chosen forb av (q3 N av - (4 - cnt) + 1) := by
        intro hc_ge
        refine ⟨by omega, by rw [← hN_def]; exact hav_lt, hav_disj, fun S hS h0 => ?_⟩
        have h4 : q3 N (S &&& q4 l k wi) = 4 := by
          simp only [ValidSet, mem_filter] at hS
          have := hS.2.1.2.1 wi hwi; rwa [← hN_def] at this
        have hsp := hS_split S hS
        set tk0 := q3 N av - (4 - cnt) + 1
        obtain ⟨_, htl_sub, htl_card⟩ := takeLsbs_spec (N := N) (by omega) hav_lt (tk := tk0)
        let rem := av ^^^ q26 tk0 av
        have hrem_disj : q26 tk0 av &&& rem = 0 := by
          apply Nat.eq_of_testBit_eq; intro z
          simp only [rem, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
          cases htz : (q26 tk0 av).testBit z with
          | false => simp
          | true => simp [htl_sub z htz]
        have hav_or : av = q26 tk0 av ||| rem := by
          apply Nat.eq_of_testBit_eq; intro z
          simp only [rem, Nat.testBit_or, Nat.testBit_xor]
          cases htz : (q26 tk0 av).testBit z with
          | false => simp
          | true => simp [htl_sub z htz]
        have hcard_rem : q3 N av = q3 N (q26 tk0 av) + q3 N rem := by
          conv_lhs => rw [hav_or]
          exact bitCard_disjoint_or hrem_disj
        have hSav_sub : q3 N (S &&& av) ≤ q3 N rem := by
          apply bitCard_mono; intro z _ hz
          rw [Nat.testBit_and] at hz
          obtain ⟨hSz, havz⟩ := (Bool.and_eq_true _ _).mp hz
          have hntz : (q26 tk0 av).testBit z = false := by
            by_contra hct; simp only [Bool.not_eq_false] at hct
            have : (S &&& q26 tk0 av).testBit z = true := by
              rw [Nat.testBit_and, hSz, hct]; rfl
            rw [h0] at this; simp at this
          simp [rem, Nat.testBit_xor, havz, hntz]
        omega
      cases hav0_b : Nat.beq av 0 with
      | true =>
        have hav0 := Nat.eq_of_beq_eq_true hav0_b
        exact Or.inl ⟨rfl, h_empty (by rw [hav0, q78]; omega)⟩
      | false =>
        have hav0 := Nat.ne_of_beq_eq_false hav0_b
        cases hpow2_b : Nat.beq (av &&& (av - 1)) 0 with
        | true =>
          have hprev0 := Nat.eq_of_beq_eq_true hpow2_b
          obtain ⟨_, _, htb_q, hprev, _⟩ :=
            q110 hav0 (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          set q := ctz128 (av - (av &&& (av - 1)))
          have hqN : q < N := by
            by_contra hge
            have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hav_lt (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
            rw [this] at htb_q; cases htb_q
          have hav_card1 : q3 N av = 1 := by
            have := q95 hqN htb_q
            rw [← hprev, hprev0, q78] at this
            omega
          cases hneed1 : Nat.beq (4 - cnt) 1 with
          | true =>
            have hn1 := Nat.eq_of_beq_eq_true hneed1
            have hg := h_good (by omega)
            rw [hav_card1, hn1] at hg
            exact Or.inr hg
          | false =>
            have hn1 := Nat.ne_of_beq_eq_false hneed1
            exact Or.inl ⟨rfl, h_empty (by omega)⟩
        | false =>
          cases hneed_b : Nat.blt (q75 av) (4 - cnt) with
          | true =>
            dsimp only
            exact Or.inl ⟨rfl, h_empty (by rw [← hpop]; exact Nat.blt_eq.mp hneed_b)⟩
          | false =>
            dsimp only
            have hc_ge : 4 - cnt ≤ q3 N av := by
              simp [nat_blt_eq, hpop] at hneed_b; omega
            set tk := q75 av - (4 - cnt) + 1 with htk_def
            have hgood_tk : q28 l k mode6 chosen forb av tk := by
              rw [htk_def, hpop]; exact h_good hc_ge
            cases htk1_b : Nat.beq tk 1 with
            | true =>
              dsimp only
              rw [Nat.eq_of_beq_eq_true htk1_b] at hgood_tk
              exact Or.inr hgood_tk
            | false =>
              dsimp only
              cases hblt : Nat.blt tk bestTake with
              | true =>
                dsimp only
                rw [hws_next]
                exact ih (wi + 1) av tk (by omega) (Or.inl hgood_tk)
              | false =>
                dsimp only
                rw [hws_next]
                rcases hpre with hgood_best | ⟨hb999, _⟩
                · exact ih (wi + 1) bestAv bestTake (by omega) (Or.inl hgood_best)
                · exfalso
                  have htk_le : tk ≤ 100 := by
                    have := (q118 N av).trans hN; rw [htk_def, hpop]; omega
                  simp [hb999, nat_blt_eq] at hblt; omega

private lemma checkReqAll_spec (chosen : ℕ) (rlist : List Nat) :
    q83 chosen rlist = decide (∀ rm ∈ rlist, (chosen &&& rm) ≠ 0) := by
  induction rlist with
  | nil => simp [q83]
  | cons rm rest ih =>
    unfold q83
    cases hbeq : Nat.beq (chosen &&& rm) 0 with
    | true =>
      have h0 := Nat.eq_of_beq_eq_true hbeq
      symm; refine decide_eq_false (fun h => h rm List.mem_cons_self h0)
    | false =>
      have hne := Nat.ne_of_beq_eq_false hbeq
      rw [ih]; refine decide_eq_decide.mpr ⟨fun h x hx => ?_, fun h x hx => h x (List.mem_cons_of_mem _ hx)⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hne
      · exact h x hx'

private lemma corner_wins_cover {l k p : ℕ} (hp : p < (6 + k) * (6 + l)) :
    (q4 l k 0).testBit p = true ∨ (q4 l k 3).testBit p = true ∨
    (q4 l k 12).testBit p = true ∨ (q4 l k 15).testBit p = true := by
  have hw_pos : 0 < 6 + l := by omega
  have hi_lt : p / (6 + l) < 6 + k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp)
  have hj_lt : p % (6 + l) < 6 + l := Nat.mod_lt p hw_pos
  simp only [q4, q57 (by decide : 0 < 16), q57 (by decide : 3 < 16),
    q57 (by decide : 12 < 16), q57 (by decide : 15 < 16),
    decide_eq_true_eq, hp, true_and, q40]
  generalize p / (6 + l) = iq at hi_lt ⊢
  generalize p % (6 + l) = jq at hj_lt ⊢
  by_cases hi : iq < 3 + k <;> by_cases hj : jq < 3 + l
  · exact Or.inl ⟨by omega, hi, by omega, hj⟩
  · exact Or.inr (Or.inl ⟨by omega, hi, by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, hj⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))

theorem swarSearch_sound {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) (mode6 : Bool) :
    ∀ fuel chosen forb wsum isoMask acc,
      q52 l k chosen forb wsum isoMask →
      (6 + k) * (6 + l) + 1 ≤ q3 ((6 + k) * (6 + l)) chosen + fuel →
      q56 (q19 l k mode6) fuel chosen forb wsum isoMask acc =
        acc + ∑ S ∈ ValidSet l k mode6 chosen forb, q37 (q19 l k mode6) S 0 := by
  set N := (6 + k) * (6 + l) with hN_def
  set ctx := q19 l k mode6 with hctx_def
  intro fuel
  induction fuel with
  | zero =>
    intro chosen _ _ _ _ _ hfuel
    exfalso
    have := q118 N chosen
    omega
  | succ fuel ih =>
    intro chosen forb wsum isoMask acc hinv hfuel
    have hstep : ∀ nc nf nw niso acc0,
        q52 l k nc nf nw niso →
        q3 ((6 + k) * (6 + l)) nc = q3 ((6 + k) * (6 + l)) chosen + 1 →
        q56 (q19 l k mode6) fuel nc nf nw niso acc0 =
          acc0 + ∑ S ∈ ValidSet l k mode6 nc nf, q37 (q19 l k mode6) S 0 := by
      intro nc nf nw niso acc0 hinv1 hcard1
      rw [← hN_def] at hcard1
      exact ih nc nf nw niso acc0 hinv1 (by omega)
    have hgood_run : ∀ bAv bTk, q28 l k mode6 chosen forb bAv bTk →
        q76 ctx (q56 ctx fuel) chosen wsum isoMask bTk bAv forb acc =
          acc + ∑ S ∈ ValidSet l k mode6 chosen forb, q37 ctx S 0 := by
      intro bAv bTk ⟨_, hb_lt, hb_disj, hb_all⟩
      rw [hctx_def, branchBits_spec (by rw [← hN_def]; exact hN) hstep hinv hb_lt hb_disj,
        filter_true_of_mem hb_all]
    unfold q56
    simp only [withNat_eq]
    cases hiso_b : Nat.beq isoMask 0 with
    | false =>
      dsimp only
      have hiso_ne := Nat.ne_of_beq_eq_false hiso_b
      have hres := findIsoSWAR_spec (mode6 := mode6) (by rw [← hN_def]; exact hN) hinv hiso_ne
      dsimp only at hres
      rw [← hctx_def] at hres
      rcases h : q64 ctx (ctx.allMask ^^^ forb) 16 isoMask 0 999 with ⟨bAv, bLen⟩
      rw [h] at hres
      cases bLen with
      | zero =>
        rcases hres with ⟨_, hv0⟩ | ⟨hpos, _⟩
        · simp [hv0]
        · omega
      | succ bLen' =>
        rcases hres with ⟨h0, _⟩ | hgood
        · omega
        · exact hgood_run bAv (bLen' + 1) hgood
    | true =>
      dsimp only
      have hiso0 := Nat.eq_of_beq_eq_true hiso_b
      cases hw_b : Nat.beq wsum q93 with
      | true =>
        dsimp only
        have hinv0 := hinv
        unfold q52 at hinv0; dsimp only at hinv0; rw [← hN_def] at hinv0
        have hw_eq := Nat.eq_of_beq_eq_true hw_b
        have hall4 : ∀ wi < 16, q3 N (chosen &&& q4 l k wi) = 4 := by
          intro wi hwi
          have hex1 := q39 (W := 4) (M := 16)
            (f := fun m => q3 N (chosen &&& q4 l k m))
            (fun m hm => lt_of_le_of_lt (hinv0.2.2.2.1 m hm) (by omega)) hwi
          have hex2 := q39 (W := 4) (M := 16) (f := fun _ => 4)
            (fun _ _ => by omega) hwi
          rw [← hinv0.2.2.2.2.1, hw_eq, q81, hex2] at hex1
          exact hex1.symm
        have hforb_all : ∀ p < N, forb.testBit p = true := by
          intro p hp
          rcases corner_wins_cover (by rw [← hN_def]; exact hp) with h0 | h3 | h12 | h15
          · have h1 := hinv0.2.2.2.2.2.1 0 (by decide) (hall4 0 (by decide))
            have h2 : (q4 l k 0 &&& forb).testBit p = true := by rw [h1]; exact h0
            rw [Nat.testBit_and] at h2; exact (Bool.and_eq_true _ _).mp h2 |>.2
          · have h1 := hinv0.2.2.2.2.2.1 3 (by decide) (hall4 3 (by decide))
            have h2 : (q4 l k 3 &&& forb).testBit p = true := by rw [h1]; exact h3
            rw [Nat.testBit_and] at h2; exact (Bool.and_eq_true _ _).mp h2 |>.2
          · have h1 := hinv0.2.2.2.2.2.1 12 (by decide) (hall4 12 (by decide))
            have h2 : (q4 l k 12 &&& forb).testBit p = true := by rw [h1]; exact h12
            rw [Nat.testBit_and] at h2; exact (Bool.and_eq_true _ _).mp h2 |>.2
          · have h1 := hinv0.2.2.2.2.2.1 15 (by decide) (hall4 15 (by decide))
            have h2 : (q4 l k 15 &&& forb).testBit p = true := by rw [h1]; exact h15
            rw [Nat.testBit_and] at h2; exact (Bool.and_eq_true _ _).mp h2 |>.2
        have hS_eq_ch : ∀ S < 2 ^ N, (S &&& forb) = chosen ↔ S = chosen := by
          intro S hS
          refine ⟨fun h => ?_, fun h => by subst h; exact hinv0.2.2.1⟩
          apply Nat.eq_of_testBit_eq; intro p
          by_cases hp : p < N
          · have h1 : (S &&& forb).testBit p = chosen.testBit p := by rw [h]
            simpa [Nat.testBit_and, hforb_all p hp] using h1
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hinv0.1 (Nat.pow_le_pow_right (by omega) (by omega)))]
        have hno_iso : ∀ q < N, chosen.testBit q = true → (chosen &&& nbmOf l k q) ≠ 0 := by
          intro q hq hcq h0
          have h1 := hinv0.2.2.2.2.2.2.2 q hq
          rw [hiso0, Nat.zero_testBit] at h1
          simp [hcq, h0] at h1
        cases hchk : (q83 chosen ctx.reqMasks && q89 ctx.h ctx.w chosen) with
        | true =>
          dsimp only
          obtain ⟨hreq_b, hcor_b⟩ := (Bool.and_eq_true _ _).mp hchk
          rw [checkReqAll_spec, decide_eq_true_iff] at hreq_b
          have hv_ch : q90 l k mode6 chosen := by
            unfold q90; dsimp only; rw [← hN_def, ← hctx_def]
            exact ⟨hinv0.1, hall4, hno_iso, hreq_b, by simpa [ctx, q19] using hcor_b⟩
          have hV_eq : ValidSet l k mode6 chosen forb = {chosen} := by
            ext S
            simp only [ValidSet, mem_filter, mem_range, mem_singleton, ← hN_def]
            refine ⟨fun ⟨hS, _, hfb⟩ => (hS_eq_ch S hS).mp hfb, ?_⟩
            rintro rfl
            exact ⟨hinv0.1, hv_ch, hinv0.2.2.1⟩
          rw [hV_eq, sum_singleton]
          exact evalLeaf_linear ctx chosen acc
        | false =>
          dsimp only
          have hV_emp : ValidSet l k mode6 chosen forb = ∅ := by
            refine eq_empty_iff_forall_notMem.mpr fun S hS => ?_
            simp only [ValidSet, mem_filter, mem_range, ← hN_def] at hS
            have hSc := (hS_eq_ch S hS.1).mp hS.2.2
            subst hSc
            have htrue : (q83 S ctx.reqMasks && q89 ctx.h ctx.w S) = true := by
              rw [Bool.and_eq_true, checkReqAll_spec, decide_eq_true_iff]
              exact ⟨by rw [hctx_def]; exact hS.2.1.2.2.2.1, by simpa [ctx, q19] using hS.2.1.2.2.2.2⟩
            rw [htrue] at hchk; cases hchk
          simp [hV_emp]
      | false =>
        dsimp only
        have hw_ne := Nat.ne_of_beq_eq_false hw_b
        have hreq_res := findReqSWAR_spec (l := l) (k := k) (mode6 := mode6)
          (chosen := chosen) (forb := forb) (by rw [← hN_def]; exact hN)
        dsimp only at hreq_res
        rw [← hctx_def] at hreq_res
        rcases hr : q73 chosen (ctx.allMask ^^^ forb) ctx.reqMasks 0 999 with ⟨avR, tkR⟩
        rw [hr] at hreq_res
        cases tkR with
        | zero =>
          rcases hreq_res with ⟨_, hv0⟩ | h999 | ⟨hpos, _⟩
          · simp [hv0]
          · omega
          · omega
        | succ tkR' =>
          cases tkR' with
          | zero =>
            rcases hreq_res with ⟨h0, _⟩ | h999 | hgood
            · omega
            · omega
            · exact hgood_run avR 1 hgood
          | succ tkR'' =>
            change (match q65 (ctx.allMask ^^^ forb) wsum ctx.winList avR (tkR'' + 1 + 1) with
              | (_, 0) => acc
              | (bAv, bTk) => q76 ctx (q56 ctx fuel) chosen wsum isoMask bTk bAv forb acc) = _
            have hpreR : tkR'' + 1 + 1 = 999 ∨ q28 l k mode6 chosen forb avR (tkR'' + 1 + 1) := by
              rcases hreq_res with ⟨h0, _⟩ | h999 | hgood
              · omega
              · exact Or.inl h999
              · exact Or.inr hgood
            have hwin_res := findWinSWAR_spec (mode6 := mode6) (by rw [← hN_def]; exact hN) hinv hw_ne hpreR
            dsimp only at hwin_res
            rw [← hctx_def] at hwin_res
            rcases hw : q65 (ctx.allMask ^^^ forb) wsum ctx.winList avR (tkR'' + 1 + 1) with ⟨bAv, bTk⟩
            rw [hw] at hwin_res
            cases bTk with
            | zero =>
              rcases hwin_res with ⟨_, hv0⟩ | ⟨hpos, _⟩
              · simp [hv0]
              · omega
            | succ bTk' =>
              rcases hwin_res with ⟨h0, _⟩ | hgood
              · omega
              · exact hgood_run bAv (bTk' + 1) hgood

lemma stateInv_zero (l k : ℕ) : q52 l k 0 0 0 0 := by
  refine ⟨Nat.two_pow_pos _, Nat.two_pow_pos _, rfl, fun _ _ => ?_, ?_, fun _ _ h => ?_,
    Nat.two_pow_pos _, fun _ _ => ?_⟩
  · rw [Nat.zero_and, q78]; omega
  · simp [q12, q78]
  · rw [Nat.zero_and, q78] at h; omega
  · simp

lemma withSWARCtx_search_eq_sum {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) (mode6 : Bool) :
    q112 l k mode6 (fun ctx => q56 ctx 128 0 0 0 0 0) =
      ∑ S ∈ ValidSet l k mode6 0 0, q37 (q19 l k mode6) S 0 :=
  (withSWARCtx_eq l k mode6 (fun ctx => q56 ctx 128 0 0 0 0 0)).trans
    ((swarSearch_sound hN mode6 128 0 0 0 0 0 (stateInv_zero l k)
      (by rw [q78]; omega)).trans (zero_add _))

theorem count6Fast_eq_sum :
    q117 = ∑ S ∈ ValidSet 0 0 true 0 0, q37 (q19 0 0 true) S 0 :=
  withSWARCtx_search_eq_sum (l := 0) (k := 0) (Nat.le_of_ble_eq_true rfl) true

theorem klPacked_eq_sum {l k : ℕ} (hN : (6 + k) * (6 + l) ≤ 100) :
    q7 l k = ∑ S ∈ ValidSet l k false 0 0, q37 (q19 l k false) S 0 :=
  withSWARCtx_search_eq_sum hN false

/-! ### Specifications of `q89`, `reqMasks`, `q37`, and `klPacked_extract` -/

lemma bitCard_eq_of_lt {N M x : ℕ} (hNM : N ≤ M) (hx : x < 2 ^ N) :
    q3 M x = q3 N x := by
  unfold q3
  congr 1; ext i
  simp only [mem_filter, mem_range]
  refine ⟨fun ⟨_, ht⟩ => ⟨?_, ht⟩, fun ⟨hi, ht⟩ => ⟨lt_of_lt_of_le hi hNM, ht⟩⟩
  by_contra hge
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
  rw [this] at ht; cases ht

lemma q58 (x g : ℕ) : Nat.beq ((x >>> g) &&& 1) 1 = x.testBit g := by
  have h01 : (x >>> g) &&& 1 = 0 ∨ (x >>> g) &&& 1 = 1 := by
    have := @Nat.and_le_right (x >>> g) 1; omega
  have htb : ((x >>> g) &&& 1).testBit 0 = x.testBit g := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, add_zero]; exact Bool.and_true _
  rcases h01 with h0 | h1
  · rw [h0] at htb ⊢; exact htb
  · rw [h1] at htb ⊢; exact htb

lemma shr_and_one_beq_zero (x g : ℕ) : Nat.beq ((x >>> g) &&& 1) 0 = !x.testBit g := by
  have h01 : (x >>> g) &&& 1 = 0 ∨ (x >>> g) &&& 1 = 1 := by
    have := @Nat.and_le_right (x >>> g) 1; omega
  have htb : ((x >>> g) &&& 1).testBit 0 = x.testBit g := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, add_zero]; exact Bool.and_true _
  rcases h01 with h0 | h1
  · rw [h0] at htb ⊢; rw [← htb]; rfl
  · rw [h1] at htb ⊢; rw [← htb]; rfl

private lemma q120 (a b c : Bool) :
    ((!(!a && b && c)) = true) ↔ ¬(a = false ∧ b = true ∧ c = true) := by
  cases a <;> cases b <;> cases c <;> decide

lemma checkCorners_spec (h w S : ℕ) :
    q89 h w S = true ↔
      ¬(S.testBit 0 = false ∧ S.testBit 1 = true ∧ S.testBit w = true) ∧
      ¬(S.testBit (w - 1) = false ∧ S.testBit (w - 2) = true ∧ S.testBit (2 * w - 1) = true) ∧
      ¬(S.testBit ((h - 1) * w) = false ∧ S.testBit ((h - 1) * w + 1) = true ∧ S.testBit ((h - 2) * w) = true) ∧
      ¬(S.testBit (h * w - 1) = false ∧ S.testBit (h * w - 2) = true ∧ S.testBit ((h - 1) * w - 1) = true) := by
  unfold q89
  have hz0 : S &&& 1 = (S >>> 0) &&& 1 := by simp
  rw [hz0]
  simp only [shr_and_one_beq_zero, q58, Bool.and_eq_true, and_assoc]
  rw [q120, q120, q120, q120]

private lemma q114 {w r p : ℕ} (hw : 0 < w) :
    (q46 w r w 0 0).testBit p = decide (p / w = r) := by
  rw [q68, Nat.zero_testBit, Bool.false_or, add_zero]
  refine decide_eq_decide.mpr ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩
  · have hlt : p < w * (r + 1) := by rw [mul_comm, add_mul, one_mul]; omega
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt))
      ((Nat.le_div_iff_mul_le hw).mpr h1)
  · subst h
    have hdiv := Nat.div_add_mod p w
    have hmod := Nat.mod_lt p hw
    rw [mul_comm] at hdiv
    exact ⟨by omega, by omega⟩

private lemma q115 {h w col p : ℕ} (_hw : 0 < w) (hcol : col < w) :
    (q60 w col h 0 0).testBit p = decide (p < h * w ∧ p % w = col) := by
  rw [Bool.eq_iff_iff, testBit_mkColMaskGo, decide_eq_true_iff]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, zero_le, true_and, zero_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    have hle : (u + 1) * w ≤ h * w := Nat.mul_le_mul_right w hu
    rw [add_mul, one_mul] at hle
    exact ⟨by omega, by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]⟩
  · rintro ⟨hp, hmod⟩
    refine ⟨p / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp), ?_⟩
    have := Nat.div_add_mod p w
    rw [mul_comm, hmod] at this
    omega

lemma reqMasks_spec {l k S : ℕ} {mode6 : Bool} (_hS : S < 2 ^ ((6 + k) * (6 + l))) :
    (∀ rm ∈ (q19 l k mode6).reqMasks, (S &&& rm) ≠ 0) ↔
      (∀ i, 3 ≤ i → i < 3 + k → ∃ j < 6 + l, S.testBit (i * (6 + l) + j) = true) ∧
      (∀ j, 3 ≤ j → j < 3 + l → ∃ i < 6 + k, S.testBit (i * (6 + l) + j) = true) := by
  have hw : 0 < 6 + l := by omega
  have appendL_eq {α : Type} (xs ys : List α) : appendL xs ys = xs ++ ys := by
    induction xs with | nil => rfl | cons x xs ih => simp [appendL, ih]
  have hrows : ∀ rk i0, q87 (6 + l) rk i0 = (List.range rk).map (fun t => q46 (6 + l) (i0 + t) (6 + l) 0 0) := by
    intro rk; induction rk with
    | zero => simp [q87]
    | succ rk ih =>
      intro i0
      rw [q87, List.range_succ_eq_map, List.map_cons, List.map_map, ih (i0 + 1)]
      simp only [add_zero]; congr 1; apply List.map_congr_left
      intro t _; simp [Function.comp_apply, show i0 + 1 + t = i0 + (t + 1) by omega]
  have hcols : ∀ ck j0, q88 (6 + k) (6 + l) ck j0 = (List.range ck).map (fun t => q60 (6 + l) (j0 + t) (6 + k) 0 0) := by
    intro ck; induction ck with
    | zero => simp [q88]
    | succ ck ih =>
      intro j0
      rw [q88, List.range_succ_eq_map, List.map_cons, List.map_map, ih (j0 + 1)]
      simp only [add_zero]; congr 1; apply List.map_congr_left
      intro t _; simp [Function.comp_apply, show j0 + 1 + t = j0 + (t + 1) by omega]
  simp only [q19, appendL_eq, hrows, hcols, List.mem_append, List.mem_map, List.mem_range]
  have hne_iff (rm : ℕ) : (S &&& rm) ≠ 0 ↔ ∃ p, S.testBit p = true ∧ rm.testBit p = true := by
    constructor
    · intro hne
      by_contra hall; push Not at hall; apply hne
      apply Nat.eq_of_testBit_eq; intro p
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hSp : S.testBit p with
      | false => simp
      | true => rw [Bool.true_and]; exact eq_false_of_ne_true (hall p hSp)
    · rintro ⟨p, hSp, hrmp⟩ h0
      have : (S &&& rm).testBit p = true := by rw [Nat.testBit_and, hSp, hrmp]; rfl
      rw [h0] at this; simp at this
  constructor
  · intro hall
    refine ⟨fun i hi1 hi2 => ?_, fun j hj1 hj2 => ?_⟩
    · have hm := hall (q46 (6 + l) i (6 + l) 0 0) (Or.inl ⟨i - 3, by omega, by simp [show 3 + (i - 3) = i by omega]⟩)
      obtain ⟨p, hSp, hrmp⟩ := (hne_iff _).mp hm
      rw [q114 hw, decide_eq_true_iff] at hrmp
      refine ⟨p % (6 + l), Nat.mod_lt p hw, ?_⟩
      have hdiv := Nat.div_add_mod p (6 + l)
      rw [hrmp, mul_comm] at hdiv; rwa [hdiv]
    · have hjl : j < 6 + l := by omega
      have hm := hall (q60 (6 + l) j (6 + k) 0 0) (Or.inr ⟨j - 3, by omega, by simp [show 3 + (j - 3) = j by omega]⟩)
      obtain ⟨p, hSp, hrmp⟩ := (hne_iff _).mp hm
      rw [q115 hw hjl, decide_eq_true_iff] at hrmp
      refine ⟨p / (6 + l), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hrmp.1), ?_⟩
      have hdiv := Nat.div_add_mod p (6 + l)
      rw [hrmp.2, mul_comm] at hdiv; rwa [hdiv]
  · rintro ⟨hR, hC⟩ rm (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · obtain ⟨j, hj, hSj⟩ := hR (3 + t) (by omega) (by omega)
      refine (hne_iff _).mpr ⟨(3 + t) * (6 + l) + j, hSj, ?_⟩
      rw [q114 hw, decide_eq_true_iff, mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hj, add_zero]
    · obtain ⟨i, hi, hSi⟩ := hC (3 + t) (by omega) (by omega)
      have h3t : 3 + t < 6 + l := by omega
      refine (hne_iff _).mpr ⟨i * (6 + l) + (3 + t), hSi, ?_⟩
      rw [q115 hw h3t, decide_eq_true_iff]
      have hle : (i + 1) * (6 + l) ≤ (6 + k) * (6 + l) := Nat.mul_le_mul_right (6 + l) hi
      rw [add_mul, one_mul] at hle
      exact ⟨by omega, by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h3t]⟩

private lemma testBit_mkNotRightMask (h w r acc p : ℕ) :
    (q18 h w r acc).testBit p = true ↔
      acc.testBit p = true ∨ ∃ i < r, i * w ≤ p ∧ p < i * w + (w - 1) := by
  induction r generalizing acc with
  | zero =>
    simp only [q18]
    exact ⟨fun h => Or.inl h, fun h => h.elim id (by rintro ⟨i, hi, _⟩; omega)⟩
  | succ r ih =>
    simp only [q18, ih, Nat.testBit_or, q68, Nat.zero_testBit,
      Bool.false_or, add_zero, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩)
      · exact ⟨r, Nat.lt_succ_self r, h1, h2⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      by_cases hir : i = r
      · subst hir; exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨i, by omega, h1, h2⟩

lemma q107 (h w p : ℕ) (hw : 0 < w) :
    (q18 h w h 0).testBit p = decide (p < h * w ∧ p % w < w - 1) := by
  rw [Bool.eq_iff_iff, testBit_mkNotRightMask, decide_eq_true_iff]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, h1, h2⟩
    have hlt : p < w * (i + 1) := by rw [mul_comm, add_mul, one_mul]; omega
    have hdiv : p / w = i := le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt))
      ((Nat.le_div_iff_mul_le hw).mpr h1)
    have hdm := Nat.div_add_mod p w
    rw [hdiv, mul_comm] at hdm
    have hle : (i + 1) * w ≤ h * w := Nat.mul_le_mul_right w hi
    rw [add_mul, one_mul] at hle
    exact ⟨by omega, by omega⟩
  · rintro ⟨hp, hmod⟩
    refine ⟨p / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hp), ?_, ?_⟩
    · have := Nat.div_add_mod p w; rw [mul_comm] at this; omega
    · have := Nat.div_add_mod p w; rw [mul_comm] at this; omega

private lemma q70 (a b : ℕ) :
    (a &&& (a ^^^ (a &&& b)) = 0) ↔ ∀ q, a.testBit q = true → b.testBit q = true := by
  constructor
  · intro h0 q ha
    have hq : (a &&& (a ^^^ (a &&& b))).testBit q = false := by rw [h0]; simp
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, ha] at hq
    cases hb : b.testBit q
    · rw [hb] at hq; simp at hq
    · rfl
  · intro h
    apply Nat.eq_of_testBit_eq; intro q
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases ha : a.testBit q with
    | false => simp
    | true => simp [h q ha]

private lemma q92 (a b q : ℕ) :
    (a &&& (a ^^^ (a &&& b))).testBit q = (a.testBit q && !b.testBit q) := by
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit q <;> cases b.testBit q <;> rfl

open Classical in
lemma evalLeaf_mode6 {S : ℕ} (hS : S < 2 ^ 36) :
    q37 (q19 0 0 true) S 0 =
      if ∀ q < 36, S.testBit q = false → ∃ p < 36, q35 6 q p ∧ S.testBit p = false
      then 1 else 0 := by
  unfold q37
  simp only [withNat_eq]
  change (let comp := ((1 <<< 36) - 1) ^^^ S
    let vp := comp &&& (comp >>> 6)
    let hp6 := comp &&& (comp >>> 1) &&& q18 6 6 6 0
    let hasNb := vp ||| (vp <<< 6) ||| hp6 ||| (hp6 <<< 1)
    match Nat.beq (comp &&& (comp ^^^ (comp &&& hasNb))) 0 with
    | true => 1
    | false => 0) = _
  dsimp only
  set comp := ((1 <<< 36) - 1) ^^^ S
  set vp := comp &&& (comp >>> 6)
  set hp6 := comp &&& (comp >>> 1) &&& q18 6 6 6 0
  set hasNb := vp ||| (vp <<< 6) ||| hp6 ||| (hp6 <<< 1)
  have hcomp_tb : ∀ q, comp.testBit q = decide (q < 36 ∧ S.testBit q = false) := by
    intro q
    simp only [comp, Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hq : q < 36
    · cases hSq : S.testBit q <;> simp [hq]
    · have hSq : S.testBit q = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hq, hSq]
  have hiff : (∀ q, comp.testBit q = true → hasNb.testBit q = true) ↔
      (∀ q < 36, S.testBit q = false → ∃ p < 36, q35 6 q p ∧ S.testBit p = false) := by
    constructor
    · intro hall q hq hSq
      have hnb := hall q (by rw [hcomp_tb, decide_eq_true_iff]; exact ⟨hq, hSq⟩)
      simp only [hasNb, vp, hp6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, q107 6 6 _ (by omega), hcomp_tb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnb
      rcases hnb with (((⟨⟨_, _⟩, ⟨hq6, hS6⟩⟩ | ⟨hge6, ⟨_, hSm6⟩, ⟨_, _⟩⟩) |
          ⟨⟨⟨_, _⟩, ⟨_, hS1⟩⟩, ⟨_, hmod5⟩⟩) | ⟨hge1, ⟨⟨⟨_, hSm1⟩, ⟨_, _⟩⟩, ⟨_, hmod5'⟩⟩⟩)
      · exact ⟨q + 6, by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩, by rwa [show q + 6 = 6 + q by omega]⟩
      · exact ⟨q - 6, by omega, Or.inr ⟨by omega, Or.inr (by omega)⟩, hSm6⟩
      · exact ⟨q + 1, by omega, Or.inl ⟨by omega, Or.inl (by omega)⟩, by rwa [show q + 1 = 1 + q by omega]⟩
      · exact ⟨q - 1, by omega, Or.inl ⟨by omega, Or.inr (by omega)⟩, hSm1⟩
    · intro hall q hcq
      rw [hcomp_tb, decide_eq_true_iff] at hcq
      obtain ⟨p, hpb, hadj, hSp⟩ := hall q hcq.1 hcq.2
      simp only [hasNb, vp, hp6, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, q107 6 6 _ (by omega), hcomp_tb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hadj with ⟨hdr, hmc | hmc⟩ | ⟨hmc, hdr | hdr⟩
      · have hpq1 : p = 1 + q := by omega
        subst hpq1
        exact Or.inl (Or.inr ⟨⟨hcq, hpb, hSp⟩, hcq.1, by omega⟩)
      · have hqp1 : q = p + 1 := by omega
        subst hqp1
        exact Or.inr ⟨by omega, ⟨⟨by rw [Nat.add_sub_cancel]; exact ⟨by omega, hSp⟩,
          by rw [Nat.add_sub_cancel, show 1 + p = p + 1 by omega]; exact hcq⟩,
          by rw [Nat.add_sub_cancel]; exact ⟨by omega, by omega⟩⟩⟩
      · have hpq6 : p = 6 + q := by omega
        subst hpq6
        exact Or.inl (Or.inl (Or.inl ⟨hcq, hpb, hSp⟩))
      · have hqp6 : q = p + 6 := by omega
        subst hqp6
        exact Or.inl (Or.inl (Or.inr ⟨by omega, by rw [Nat.add_sub_cancel]; exact ⟨hpb, hSp⟩,
          by rw [Nat.add_sub_cancel, show 6 + p = p + 6 by omega]; exact hcq⟩))
  cases hbeq : Nat.beq (comp &&& (comp ^^^ (comp &&& hasNb))) 0 with
  | true =>
    have h0 := (q70 _ _).mp (Nat.eq_of_beq_eq_true hbeq)
    rw [if_pos (hiff.mp h0)]
  | false =>
    have hne := fun h => Nat.ne_of_beq_eq_false hbeq ((q70 _ _).mpr h)
    rw [if_neg (fun h => hne (hiff.mpr h))]

def SeamAdj (l k rg cg q p : ℕ) : Prop :=
  let w := 6 + l
  (q / w = p / w ∧
    ((q % w + 1 = p % w ∧ (2 ≤ q % w → q % w < 3 + l → cg.testBit (q % w - 2) = false)) ∨
     (p % w + 1 = q % w ∧ (2 ≤ p % w → p % w < 3 + l → cg.testBit (p % w - 2) = false)))) ∨
  (q % w = p % w ∧
    ((q / w + 1 = p / w ∧ (2 ≤ q / w → q / w < 3 + k → rg.testBit (q / w - 2) = false)) ∨
     (p / w + 1 = q / w ∧ (2 ≤ p / w → p / w < 3 + k → rg.testBit (p / w - 2) = false))))

def q48 (l k S rg cg : ℕ) : Prop :=
  let N := (6 + k) * (6 + l)
  ∀ q < N, S.testBit q = true → ∃ p < N, S.testBit p = true ∧ SeamAdj l k rg cg q p

open Classical in
noncomputable def skelPairTerm (l k S rg cg m : ℕ) : ℕ :=
  if q48 l k S rg cg ∧ q3 (k + 1) rg * 6 + q3 (l + 1) cg = m then 1 else 0

noncomputable def skelSlot (l k S m : ℕ) : ℕ :=
  ∑ cg ∈ range (2 ^ (l + 1)), ∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m

private lemma testBit_mkAllowDownOne {h w allM rg : ℕ} (hw : 0 < w) :
    ∀ gk g cut p,
      (q33 h w allM rg gk g cut).testBit p =
        (allM.testBit p ^^ (cut.testBit p ||
          decide (2 + g ≤ p / w ∧ p / w < 2 + g + gk ∧ rg.testBit (p / w - 2) = true))) := by
  intro gk
  induction gk with
  | zero =>
    intro g cut p
    simp only [q33]
    have hf : decide (2 + g ≤ p / w ∧ p / w < 2 + g + 0 ∧ rg.testBit (p / w - 2) = true) = false :=
      decide_eq_false (by omega)
    rw [hf, Bool.or_false, Nat.testBit_xor]
  | succ gk ih =>
    intro g cut p
    unfold q33
    rw [q58]
    have hcut1 : (match rg.testBit g with
        | true => cut ||| q46 w (2 + g) w 0 0
        | false => cut).testBit p =
        (cut.testBit p || (rg.testBit g && decide (p / w = 2 + g))) := by
      cases rg.testBit g <;> simp [Nat.testBit_or, q114 hw]
    rw [ih (g + 1) _ p, hcut1, Bool.or_assoc]
    congr 2
    by_cases heq : p / w = 2 + g
    · have hsub : p / w - 2 = g := by omega
      have hf1 : decide (2 + (g + 1) ≤ p / w ∧ p / w < 2 + (g + 1) + gk ∧ rg.testBit (p / w - 2) = true) = false :=
        decide_eq_false (by omega)
      rw [decide_eq_true heq, Bool.and_true, hf1, Bool.or_false, hsub]
      cases hrg : rg.testBit g
      · symm; exact decide_eq_false (by simp)
      · symm; exact decide_eq_true ⟨by omega, by omega, rfl⟩
    · rw [decide_eq_false heq, Bool.and_false, Bool.false_or]
      exact decide_eq_decide.mpr ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩,
        fun ⟨h1, h2, h3⟩ => ⟨by omega, by omega, h3⟩⟩

lemma testBit_allowDown (l k rg p : ℕ) :
    let h := 6 + k
    let w := 6 + l
    (q33 h w ((1 <<< (h * w)) - 1) rg (k + 1) 0 0).testBit p =
      decide (p < h * w ∧ (2 ≤ p / w → p / w < 3 + k → rg.testBit (p / w - 2) = false)) := by
  intro h w
  have hw : 0 < w := by omega
  rw [testBit_mkAllowDownOne hw, Nat.zero_testBit, Bool.false_or,
    Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases hp : p < h * w
  · rw [decide_eq_true hp]
    by_cases hcut : 2 ≤ p / w ∧ p / w < 3 + k ∧ rg.testBit (p / w - 2) = true
    · rw [decide_eq_true (show 2 + 0 ≤ p / w ∧ p / w < 2 + 0 + (k + 1) ∧ rg.testBit (p / w - 2) = true from
        ⟨by omega, by omega, hcut.2.2⟩)]
      symm; refine decide_eq_false (fun h => ?_)
      have := h.2 hcut.1 hcut.2.1; rw [hcut.2.2] at this; cases this
    · rw [decide_eq_false (show ¬(2 + 0 ≤ p / w ∧ p / w < 2 + 0 + (k + 1) ∧ rg.testBit (p / w - 2) = true) from
        fun ⟨h1, h2, h3⟩ => hcut ⟨by omega, by omega, h3⟩)]
      symm; refine decide_eq_true ⟨hp, fun h1 h2 => ?_⟩
      cases hrg : rg.testBit (p / w - 2)
      · rfl
      · exact absurd ⟨h1, h2, hrg⟩ hcut
  · have hge_h : h ≤ p / w := by
      by_contra hlt
      have hle : (p / w + 1) * w ≤ h * w := Nat.mul_le_mul_right w (by omega)
      have hdm := Nat.div_add_mod p w
      have hmod := Nat.mod_lt p hw
      rw [add_mul, one_mul] at hle; rw [mul_comm] at hdm; omega
    rw [decide_eq_false hp, decide_eq_false (by omega), decide_eq_false (by omega)]
    rfl

private lemma testBit_mkAllowRightOne {h w notR cg : ℕ} (hw : 0 < w) :
    ∀ gk g cut p, 2 + g + gk ≤ w →
      (q29 h w notR cg gk g cut).testBit p =
        (notR.testBit p && !(cut.testBit p ||
          decide (p < h * w ∧ 2 + g ≤ p % w ∧ p % w < 2 + g + gk ∧ cg.testBit (p % w - 2) = true))) := by
  intro gk
  induction gk with
  | zero =>
    intro g cut p _
    simp only [q29, q92]
    have hf : decide (p < h * w ∧ 2 + g ≤ p % w ∧ p % w < 2 + g + 0 ∧ cg.testBit (p % w - 2) = true) = false :=
      decide_eq_false (by omega)
    rw [hf, Bool.or_false]
  | succ gk ih =>
    intro g cut p hle
    unfold q29
    rw [q58]
    have h2g : 2 + g < w := by omega
    have hcut1 : (match cg.testBit g with
        | true => cut ||| q60 w (2 + g) h 0 0
        | false => cut).testBit p =
        (cut.testBit p || (cg.testBit g && decide (p < h * w ∧ p % w = 2 + g))) := by
      cases cg.testBit g <;> simp [Nat.testBit_or, q115 hw h2g]
    rw [ih (g + 1) _ p (by omega), hcut1, Bool.or_assoc]
    congr 3
    by_cases hp : p < h * w
    · by_cases heq : p % w = 2 + g
      · have hsub : p % w - 2 = g := by omega
        have hf1 : decide (p < h * w ∧ 2 + (g + 1) ≤ p % w ∧ p % w < 2 + (g + 1) + gk ∧ cg.testBit (p % w - 2) = true) = false :=
          decide_eq_false (by omega)
        rw [decide_eq_true ⟨hp, heq⟩, Bool.and_true, hf1, Bool.or_false, hsub]
        cases hcg : cg.testBit g
        · symm; exact decide_eq_false (by simp)
        · symm; exact decide_eq_true ⟨hp, by omega, by omega, rfl⟩
      · rw [decide_eq_false (show ¬(p < h * w ∧ p % w = 2 + g) from fun h => heq h.2), Bool.and_false, Bool.false_or]
        exact decide_eq_decide.mpr ⟨fun ⟨h0, h1, h2, h3⟩ => ⟨h0, by omega, by omega, h3⟩,
          fun ⟨h0, h1, h2, h3⟩ => ⟨h0, by omega, by omega, h3⟩⟩
    · rw [decide_eq_false (show ¬(p < h * w ∧ p % w = 2 + g) from fun h => hp h.1),
        decide_eq_false (by simp [hp]), decide_eq_false (by simp [hp])]
      simp

lemma testBit_allowRight (l k cg p : ℕ) :
    let h := 6 + k
    let w := 6 + l
    (q29 h w (q18 h w h 0) cg (l + 1) 0 0).testBit p =
      decide (p < h * w ∧ p % w < w - 1 ∧
        (2 ≤ p % w → p % w < 3 + l → cg.testBit (p % w - 2) = false)) := by
  intro h w
  have hw : 0 < w := by omega
  rw [testBit_mkAllowRightOne hw _ _ _ _ (by omega), Nat.zero_testBit, Bool.false_or,
    q107 h w p hw]
  by_cases hnr : p < h * w ∧ p % w < w - 1
  · rw [decide_eq_true hnr, Bool.true_and]
    by_cases hcut : 2 ≤ p % w ∧ p % w < 3 + l ∧ cg.testBit (p % w - 2) = true
    · rw [decide_eq_true (show p < h * w ∧ 2 + 0 ≤ p % w ∧ p % w < 2 + 0 + (l + 1) ∧ cg.testBit (p % w - 2) = true from
        ⟨hnr.1, by omega, by omega, hcut.2.2⟩)]
      symm; refine decide_eq_false (fun h => ?_)
      have := h.2.2 hcut.1 hcut.2.1; rw [hcut.2.2] at this; cases this
    · rw [decide_eq_false (show ¬(p < h * w ∧ 2 + 0 ≤ p % w ∧ p % w < 2 + 0 + (l + 1) ∧ cg.testBit (p % w - 2) = true) from
        fun ⟨_, h1, h2, h3⟩ => hcut ⟨by omega, by omega, h3⟩)]
      symm; refine decide_eq_true ⟨hnr.1, hnr.2, fun h1 h2 => ?_⟩
      cases hcg : cg.testBit (p % w - 2)
      · rfl
      · exact absurd ⟨h1, h2, hcg⟩ hcut
  · rw [decide_eq_false hnr, Bool.false_and]
    symm; exact decide_eq_false (fun h => hnr ⟨h.1, h.2.1⟩)

private lemma mkAllowRightList_eq (h w l notR n : ℕ) (acc : List (Nat × Nat)) :
    q49 h w l notR n acc =
      ((List.range n).map fun cg => (pop64 cg, q29 h w notR cg (l + 1) 0 0)) ++ acc := by
  induction n generalizing acc with
  | zero => simp [q49]
  | succ n ih =>
    rw [q49, ih, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    rfl

private lemma evalAllowR_append (k1 w rowMask w2 w3 chosen vpBase up allV hpBase : ℕ)
    (l1 l2 : List (Nat × Nat)) (acc : ℕ) :
    q36 k1 w rowMask w2 w3 chosen vpBase up allV hpBase (l1 ++ l2) acc =
      q36 k1 w rowMask w2 w3 chosen vpBase up allV hpBase l2
        (q36 k1 w rowMask w2 w3 chosen vpBase up allV hpBase l1 acc) := by
  induction l1 generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨zc, ar⟩
    simp only [List.cons_append, q36, withNat_eq]
    cases Nat.beq (rowDp k1 w rowMask w2 w3 vpBase up allV _) 0 with
    | true => exact ih acc
    | false => exact ih _

private lemma evalAllowR_map_range (k1 w rowMask w2 w3 chosen vpBase up allV hpBase M : ℕ)
    (f : ℕ → Nat × Nat) :
    q36 k1 w rowMask w2 w3 chosen vpBase up allV hpBase ((List.range M).map f) 0 =
      ∑ cg ∈ range M, q36 k1 w rowMask w2 w3 chosen vpBase up allV hpBase [f cg] 0 := by
  induction M with
  | zero => simp [q36]
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, evalAllowR_append,
      evalAllowR_linear _ _ _ _ _ _ _ _ _ _ [f M], ih, sum_range_succ]

private lemma evalLeaf_skel_hleaf (l k S : ℕ) :
    q37 (q19 l k false) S 0 =
      q36 (k + 1) (6 + l) ((1 <<< (6 + l)) - 1) (2 * (6 + l)) (3 * (6 + l)) S
        (S &&& (S >>> (6 + l))) ((S &&& (S >>> (6 + l))) <<< (6 + l))
        (((S &&& (S >>> (6 + l))) <<< (6 + l)) ||| (S &&& (S >>> (6 + l))))
        (S &&& (S >>> 1))
        ((List.range (2 ^ (l + 1))).map fun cg =>
          (pop64 cg, q29 (6 + k) (6 + l) (q18 (6 + k) (6 + l) (6 + k) 0) cg (l + 1) 0 0)) 0 := by
  have hk1 : (6 + k) - 5 = k + 1 := by omega
  unfold q37
  simp only [q19, withNat_eq, hk1, mkAllowRightList_eq, List.append_nil, Nat.one_shiftLeft (l + 1)]

private lemma evalLeaf_skel_hok {l k S rg cg : ℕ} (hS : S < 2 ^ ((6 + k) * (6 + l))) :
    let ar := q29 (6 + k) (6 + l) (q18 (6 + k) (6 + l) (6 + k) 0) cg (l + 1) 0 0
    let ad := q33 (6 + k) (6 + l) ((1 <<< ((6 + k) * (6 + l))) - 1) rg (k + 1) 0 0
    let hp := (S &&& (S >>> 1)) &&& ar
    let hasH := hp ||| (hp <<< 1)
    let needV := S &&& (S ^^^ (S &&& hasH))
    let vp := (S &&& (S >>> (6 + l))) &&& ad
    let hasV := vp ||| (vp <<< (6 + l))
    (needV &&& (needV ^^^ (needV &&& hasV)) = 0) ↔ q48 l k S rg cg := by
  have hw : 0 < 6 + l := by omega
  set ar := q29 (6 + k) (6 + l) (q18 (6 + k) (6 + l) (6 + k) 0) cg (l + 1) 0 0
  set ad := q33 (6 + k) (6 + l) ((1 <<< ((6 + k) * (6 + l))) - 1) rg (k + 1) 0 0
  set hp := (S &&& (S >>> 1)) &&& ar
  set hasH := hp ||| (hp <<< 1)
  set needV := S &&& (S ^^^ (S &&& hasH))
  set vp := (S &&& (S >>> (6 + l))) &&& ad
  set hasV := vp ||| (vp <<< (6 + l))
  have har_tb : ∀ u, ar.testBit u = decide (u < (6 + k) * (6 + l) ∧ u % (6 + l) < (6 + l) - 1 ∧
      (2 ≤ u % (6 + l) → u % (6 + l) < 3 + l → cg.testBit (u % (6 + l) - 2) = false)) :=
    fun u => testBit_allowRight l k cg u
  have had_tb : ∀ u, ad.testBit u = decide (u < (6 + k) * (6 + l) ∧
      (2 ≤ u / (6 + l) → u / (6 + l) < 3 + k → rg.testBit (u / (6 + l) - 2) = false)) :=
    fun u => testBit_allowDown l k rg u
  have hhp_tb : ∀ u, hp.testBit u = decide (u < (6 + k) * (6 + l) ∧ u % (6 + l) < (6 + l) - 1 ∧
      S.testBit u = true ∧ S.testBit (u + 1) = true ∧
      (2 ≤ u % (6 + l) → u % (6 + l) < 3 + l → cg.testBit (u % (6 + l) - 2) = false)) := by
    intro u
    simp only [hp, Nat.testBit_and, Nat.testBit_shiftRight, har_tb, show 1 + u = u + 1 by omega]
    by_cases h1 : u < (6 + k) * (6 + l) ∧ u % (6 + l) < (6 + l) - 1 ∧
        (2 ≤ u % (6 + l) → u % (6 + l) < 3 + l → cg.testBit (u % (6 + l) - 2) = false)
    · rw [decide_eq_true h1, Bool.and_true]
      cases hSu : S.testBit u <;> cases hSu1 : S.testBit (u + 1)
      · symm; exact decide_eq_false (by simp)
      · symm; exact decide_eq_false (by simp)
      · symm; exact decide_eq_false (by simp)
      · symm; exact decide_eq_true ⟨h1.1, h1.2.1, rfl, rfl, h1.2.2⟩
    · rw [decide_eq_false h1, Bool.and_false]
      symm; exact decide_eq_false (fun h => h1 ⟨h.1, h.2.1, h.2.2.2.2⟩)
  have hvp_tb : ∀ u, vp.testBit u = decide (u + (6 + l) < (6 + k) * (6 + l) ∧
      S.testBit u = true ∧ S.testBit (u + (6 + l)) = true ∧
      (2 ≤ u / (6 + l) → u / (6 + l) < 3 + k → rg.testBit (u / (6 + l) - 2) = false)) := by
    intro u
    simp only [vp, Nat.testBit_and, Nat.testBit_shiftRight, had_tb, show (6 + l) + u = u + (6 + l) by omega]
    by_cases h1 : u + (6 + l) < (6 + k) * (6 + l)
    · have huN : u < (6 + k) * (6 + l) := by omega
      by_cases h2 : 2 ≤ u / (6 + l) → u / (6 + l) < 3 + k → rg.testBit (u / (6 + l) - 2) = false
      · rw [decide_eq_true (show u < (6 + k) * (6 + l) ∧ (2 ≤ u / (6 + l) → u / (6 + l) < 3 + k → rg.testBit (u / (6 + l) - 2) = false) from ⟨huN, h2⟩), Bool.and_true]
        cases hSu : S.testBit u <;> cases hSuw : S.testBit (u + (6 + l))
        · symm; exact decide_eq_false (by simp)
        · symm; exact decide_eq_false (by simp)
        · symm; exact decide_eq_false (by simp)
        · symm; exact decide_eq_true ⟨h1, rfl, rfl, h2⟩
      · rw [decide_eq_false (show ¬(u < (6 + k) * (6 + l) ∧ (2 ≤ u / (6 + l) → u / (6 + l) < 3 + k → rg.testBit (u / (6 + l) - 2) = false)) from fun h => h2 h.2), Bool.and_false]
        symm; exact decide_eq_false (fun h => h2 h.2.2.2)
    · have hSuw : S.testBit (u + (6 + l)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hSuw, h1]
  change (needV &&& (needV ^^^ (needV &&& hasV)) = 0) ↔ q48 l k S rg cg
  rw [q70]
  have hcoord (u v : ℕ) (hv : v < 6 + l) : (u * (6 + l) + v) / (6 + l) = u ∧ (u * (6 + l) + v) % (6 + l) = v :=
    ⟨by rw [mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hv, add_zero],
     by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]⟩
  constructor
  · intro hall q hqN hSq
    by_cases hh : hasH.testBit q = true
    · simp only [hasH, Nat.testBit_or, Nat.testBit_shiftLeft, hhp_tb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hh
      rcases hh with ⟨_, hmod, _, hS1, hcg_ok⟩ | ⟨hge1, _, hmod, hSm1, _, hcg_ok⟩
      · have hdm := Nat.div_add_mod q (6 + l); rw [mul_comm] at hdm
        have hq_div : q / (6 + l) < 6 + k := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hqN)
        obtain ⟨hd1, hm1⟩ := hcoord (q / (6 + l)) (q % (6 + l) + 1) (by omega)
        have hq1_eq : q + 1 = q / (6 + l) * (6 + l) + (q % (6 + l) + 1) := by omega
        have hle : (q / (6 + l) + 1) * (6 + l) ≤ (6 + k) * (6 + l) := Nat.mul_le_mul_right (6 + l) hq_div
        rw [add_mul, one_mul] at hle
        refine ⟨q + 1, by omega, hS1, Or.inl ⟨by rw [hq1_eq, hd1], Or.inl ⟨by rw [hq1_eq, hm1], hcg_ok⟩⟩⟩
      · set p := q - 1
        have hdm := Nat.div_add_mod p (6 + l); rw [mul_comm] at hdm
        obtain ⟨hd1, hm1⟩ := hcoord (p / (6 + l)) (p % (6 + l) + 1) (by omega)
        have hp1_eq : q = p / (6 + l) * (6 + l) + (p % (6 + l) + 1) := by omega
        refine ⟨p, by omega, hSm1, Or.inl ⟨by rw [hp1_eq, hd1], Or.inr ⟨by rw [hp1_eq, hm1], hcg_ok⟩⟩⟩
    · simp only [Bool.not_eq_true] at hh
      have hnv : needV.testBit q = true := by
        rw [show needV = S &&& (S ^^^ (S &&& hasH)) from rfl, q92, hSq, hh]; rfl
      have hv := hall q hnv
      simp only [hasV, Nat.testBit_or, Nat.testBit_shiftLeft, hvp_tb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨hqwN, _, hSw, hrg_ok⟩ | ⟨hgew, hpwN, hSmw, _, hrg_ok⟩
      · have hdm := Nat.div_add_mod q (6 + l); rw [mul_comm] at hdm
        have hqm_lt := Nat.mod_lt q hw
        obtain ⟨hd1, hm1⟩ := hcoord (q / (6 + l) + 1) (q % (6 + l)) hqm_lt
        have hqw_eq : q + (6 + l) = (q / (6 + l) + 1) * (6 + l) + q % (6 + l) := by rw [add_mul, one_mul]; omega
        refine ⟨q + (6 + l), hqwN, hSw, Or.inr ⟨by rw [hqw_eq, hm1], Or.inl ⟨by rw [hqw_eq, hd1], hrg_ok⟩⟩⟩
      · set p := q - (6 + l)
        have hdm := Nat.div_add_mod p (6 + l); rw [mul_comm] at hdm
        have hpm_lt := Nat.mod_lt p hw
        obtain ⟨hd1, hm1⟩ := hcoord (p / (6 + l) + 1) (p % (6 + l)) hpm_lt
        have hpw_eq : q = (p / (6 + l) + 1) * (6 + l) + p % (6 + l) := by rw [add_mul, one_mul]; omega
        refine ⟨p, by omega, hSmw, Or.inr ⟨by rw [hpw_eq, hm1], Or.inr ⟨by rw [hpw_eq, hd1], hrg_ok⟩⟩⟩
  · intro hok q hnv
    simp only [needV, q92, Bool.and_eq_true, Bool.not_eq_true'] at hnv
    obtain ⟨hSq, hh_f⟩ := hnv
    have hqN : q < (6 + k) * (6 + l) := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
      rw [this] at hSq; cases hSq
    obtain ⟨p, hpN, hSp, hadj⟩ := hok q hqN hSq
    have hdm_q := Nat.div_add_mod q (6 + l); rw [mul_comm] at hdm_q
    have hdm_p := Nat.div_add_mod p (6 + l); rw [mul_comm] at hdm_p
    have hqm_lt := Nat.mod_lt q hw
    have hpm_lt := Nat.mod_lt p hw
    rcases hadj with ⟨hdr, ⟨hmc, hcg_ok⟩ | ⟨hmc, hcg_ok⟩⟩ | ⟨hmc, ⟨hdr, hrg_ok⟩ | ⟨hdr, hrg_ok⟩⟩
    · exfalso
      have hpq1 : p = q + 1 := by rw [← hdm_p, ← hdr, ← hmc]; omega
      have hhh : hasH.testBit q = true := by
        simp only [hasH, Nat.testBit_or, hhp_tb, Bool.or_eq_true, decide_eq_true_eq]
        exact Or.inl ⟨hqN, by omega, hSq, hpq1 ▸ hSp, hcg_ok⟩
      rw [hhh] at hh_f; cases hh_f
    · exfalso
      have hqp1 : q = p + 1 := by rw [← hdm_q, hdr, ← hmc]; omega
      have hhh : hasH.testBit q = true := by
        simp only [hasH, Nat.testBit_or, Nat.testBit_shiftLeft, hhp_tb,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        refine Or.inr ⟨by omega, ?_⟩
        have hsub : q - 1 = p := by omega
        rw [hsub]
        exact ⟨hpN, by omega, hSp, hqp1 ▸ hSq, hcg_ok⟩
      rw [hhh] at hh_f; cases hh_f
    · simp only [hasV, Nat.testBit_or, hvp_tb, Bool.or_eq_true, decide_eq_true_eq]
      have hpqw : p = q + (6 + l) := by
        have : (q / (6 + l) + 1) * (6 + l) = q / (6 + l) * (6 + l) + (6 + l) := by rw [add_mul, one_mul]
        rw [← hdm_p, ← hdr, ← hmc]; omega
      exact Or.inl ⟨hpqw ▸ hpN, hSq, hpqw ▸ hSp, hrg_ok⟩
    · simp only [hasV, Nat.testBit_or, Nat.testBit_shiftLeft, hvp_tb,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      have hqpw : q = p + (6 + l) := by
        have : (p / (6 + l) + 1) * (6 + l) = p / (6 + l) * (6 + l) + (6 + l) := by rw [add_mul, one_mul]
        rw [← hdm_q, ← hdr, hmc]; omega
      refine Or.inr ⟨by omega, ?_⟩
      have hsub : q - (6 + l) = p := by omega
      rw [hsub]
      exact ⟨hqpw ▸ hqN, hSp, hqpw ▸ hSq, hrg_ok⟩

open Classical in
private lemma skelPairTerm_packSlots {W M l k S rg cg : ℕ}
    (hs : q3 (k + 1) rg * 6 + q3 (l + 1) cg < M) :
    q12 W M (skelPairTerm l k S rg cg) =
      if q48 l k S rg cg then 2 ^ (W * (q3 (k + 1) rg * 6 + q3 (l + 1) cg)) else 0 := by
  unfold q12
  by_cases hP : q48 l k S rg cg
  · rw [if_pos hP]
    have hfn : ∀ m, skelPairTerm l k S rg cg m * 2 ^ (W * m) =
        if q3 (k + 1) rg * 6 + q3 (l + 1) cg = m then 2 ^ (W * m) else 0 := by
      intro m; simp [skelPairTerm, hP]
    simp_rw [hfn]
    rw [sum_ite_eq, if_pos (mem_range.mpr hs)]
  · rw [if_neg hP]
    simp [skelPairTerm, hP]

private lemma stepA_pop {n x : ℕ} (hn : n ≤ 64) (hx : x < 2 ^ n) :
    pop64 x = q3 n x := by
  rw [pop64_eq (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hn)),
    bitCard_eq_of_lt hn hx]

private def validRowGap (f1 f2 : ℕ → Prop) (m rg : ℕ) : Prop :=
  ∀ g < m, (f1 g → rg.testBit g = false) ∧
    (0 < g → f2 g → ¬(rg.testBit (g - 1) = true ∧ rg.testBit g = true))

open Classical in
private noncomputable def dpSum0 (f1 f2 : ℕ → Prop) (m : ℕ) : ℕ :=
  ∑ rg ∈ range (2 ^ m),
    if validRowGap f1 f2 m rg ∧ (m = 0 ∨ rg.testBit (m - 1) = false)
    then 2 ^ (768 * q3 m rg) else 0

open Classical in
private noncomputable def dpSum1 (f1 f2 : ℕ → Prop) (m : ℕ) : ℕ :=
  ∑ rg ∈ range (2 ^ m),
    if validRowGap f1 f2 m rg ∧ 0 < m ∧ rg.testBit (m - 1) = true
    then 2 ^ (768 * q3 m rg) else 0

open Classical in
private lemma dpSum_add (f1 f2 : ℕ → Prop) (m : ℕ) :
    dpSum0 f1 f2 m + dpSum1 f1 f2 m =
      ∑ rg ∈ range (2 ^ m), if validRowGap f1 f2 m rg then 2 ^ (768 * q3 m rg) else 0 := by
  unfold dpSum0 dpSum1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun rg _ => ?_
  by_cases hv : validRowGap f1 f2 m rg
  · cases m with
    | zero => simp [hv]
    | succ m =>
      cases htb : rg.testBit m <;> simp [hv, htb]
  · simp [hv]

private lemma testBit_add_two_pow {m rg g : ℕ} (hrg : rg < 2 ^ m) :
    (2 ^ m + rg).testBit g = if g = m then true else rg.testBit g := by
  have heq : 2 ^ m + rg = rg ||| (1 <<< m) := by
    rw [Nat.one_shiftLeft]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    have hadd : (2 ^ m + rg).testBit i =
        if i < m then rg.testBit i else decide (i = m) := by
      have hshift : (2 ^ m + rg) / 2 ^ i = if i < m then 2 ^ (m - i) + rg / 2 ^ i else if i = m then 1 else 0 := by
        split_ifs with h1 h2
        · have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow, Nat.mul_add_div (Nat.two_pow_pos i)]
        · subst h2
          rw [Nat.add_div_left _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hrg]
        · exact Nat.div_eq_of_lt (by
            have hlt : 2 ^ m + rg < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
            exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [Nat.testBit_eq_decide_div_mod_eq, hshift]
      split_ifs with h1 h2
      · rw [Nat.testBit_eq_decide_div_mod_eq]
        have heven : 2 ^ (m - i) % 2 = 0 := by
          obtain ⟨d, hd⟩ : ∃ d, m - i = d + 1 := ⟨m - i - 1, by omega⟩
          rw [hd, Nat.pow_succ]; omega
        have hmod : (2 ^ (m - i) + rg / 2 ^ i) % 2 = (rg / 2 ^ i) % 2 := by omega
        rw [hmod]
      · simp [h2]
      · simp [h2]
    rw [hadd]
    split_ifs with h1
    · rw [decide_eq_false (by omega), Bool.or_false]
    · have hrg0 : rg.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hrg (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hrg0, Bool.false_or]; exact decide_eq_decide.mpr eq_comm
  rw [heq, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  split_ifs with hgm
  · subst hgm; simp
  · simp [Ne.symm hgm]

private lemma bitCard_add_two_pow {m rg : ℕ} (hrg : rg < 2 ^ m) :
    q3 (m + 1) (2 ^ m + rg) = q3 m rg + 1 := by
  have heq : 2 ^ m + rg = rg ||| (1 <<< m) := by
    apply Nat.eq_of_testBit_eq; intro g
    rw [testBit_add_two_pow hrg, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    split_ifs with hgm
    · subst hgm; simp
    · simp [Ne.symm hgm]
  rw [heq, q119 (Nat.lt_succ_self m) (Nat.testBit_lt_two_pow hrg), bitCard_eq_of_lt (Nat.le_succ m) hrg]

open Classical in
private lemma dpSum0_succ (f1 f2 : ℕ → Prop) (m : ℕ) :
    dpSum0 f1 f2 (m + 1) = dpSum0 f1 f2 m + dpSum1 f1 f2 m := by
  rw [dpSum_add, dpSum0, show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [Nat.pow_succ]; omega, sum_range_add]
  have hzero : (∑ rg ∈ range (2 ^ m),
      if validRowGap f1 f2 (m + 1) (2 ^ m + rg) ∧ (m + 1 = 0 ∨ (2 ^ m + rg).testBit m = false)
      then 2 ^ (768 * q3 (m + 1) (2 ^ m + rg)) else 0) = 0 := by
    refine sum_eq_zero fun rg hrg => ?_
    have htb : (2 ^ m + rg).testBit m = true := by rw [testBit_add_two_pow (mem_range.mp hrg)]; simp
    simp [htb]
  rw [Nat.add_sub_cancel, hzero, add_zero]
  refine sum_congr rfl fun rg hrg => ?_
  have hlt := mem_range.mp hrg
  have htb : rg.testBit m = false := Nat.testBit_lt_two_pow hlt
  have hcard : q3 (m + 1) rg = q3 m rg := bitCard_eq_of_lt (Nat.le_succ m) hlt
  have hvalid : validRowGap f1 f2 (m + 1) rg ↔ validRowGap f1 f2 m rg := by
    constructor
    · intro h g hg; exact h g (by omega)
    · intro h g hg
      by_cases hgm : g = m
      · subst hgm; exact ⟨fun _ => htb, fun _ _ h2 => by rw [htb] at h2; exact Bool.false_ne_true h2.2⟩
      · exact h g (by omega)
  simp only [htb, or_true, and_true, hcard, hvalid]

open Classical in
private lemma dpSum1_succ (f1 f2 : ℕ → Prop) (m : ℕ) :
    dpSum1 f1 f2 (m + 1) =
      if f1 m then 0
      else if f2 m then dpSum0 f1 f2 m <<< 768
      else (dpSum0 f1 f2 m + dpSum1 f1 f2 m) <<< 768 := by
  rw [dpSum1, show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [Nat.pow_succ]; omega, sum_range_add]
  have hzero : (∑ rg ∈ range (2 ^ m),
      if validRowGap f1 f2 (m + 1) rg ∧ 0 < m + 1 ∧ rg.testBit m = true
      then 2 ^ (768 * q3 (m + 1) rg) else 0) = 0 := by
    refine sum_eq_zero fun rg hrg => ?_
    have htb : rg.testBit m = false := Nat.testBit_lt_two_pow (mem_range.mp hrg)
    simp [htb]
  rw [Nat.add_sub_cancel, hzero, zero_add]
  have hterm : ∀ rg ∈ range (2 ^ m),
      (if validRowGap f1 f2 (m + 1) (2 ^ m + rg) ∧ 0 < m + 1 ∧ (2 ^ m + rg).testBit m = true
       then 2 ^ (768 * q3 (m + 1) (2 ^ m + rg)) else 0) =
      (if ¬f1 m ∧ validRowGap f1 f2 m rg ∧ (0 < m → f2 m → rg.testBit (m - 1) = false)
       then 2 ^ (768 * q3 m rg) else 0) * 2 ^ 768 := by
    intro rg hrg
    have hlt := mem_range.mp hrg
    have htbm : (2 ^ m + rg).testBit m = true := by rw [testBit_add_two_pow hlt]; simp
    have hcard : 2 ^ (768 * q3 (m + 1) (2 ^ m + rg)) = 2 ^ (768 * q3 m rg) * 2 ^ 768 := by
      rw [bitCard_add_two_pow hlt, mul_add, mul_one, pow_add]
    have hv_iff : validRowGap f1 f2 (m + 1) (2 ^ m + rg) ↔
        ¬f1 m ∧ validRowGap f1 f2 m rg ∧ (0 < m → f2 m → rg.testBit (m - 1) = false) := by
      constructor
      · intro h
        refine ⟨fun hf1 => (by have := (h m (by omega)).1 hf1; rw [htbm] at this; cases this),
          fun g hg => ?_, fun hm hf2 => ?_⟩
        · have hstep := h g (by omega)
          have htg : (2 ^ m + rg).testBit g = rg.testBit g := by
            rw [testBit_add_two_pow hlt, if_neg (by omega)]
          have htg1 : 0 < g → (2 ^ m + rg).testBit (g - 1) = rg.testBit (g - 1) := fun _ => by
            rw [testBit_add_two_pow hlt, if_neg (by omega)]
          exact ⟨fun hf => by rw [← htg]; exact hstep.1 hf,
            fun hg0 hf => by rw [← htg, ← htg1 hg0]; exact hstep.2 hg0 hf⟩
        · have h2 := (h m (by omega)).2 hm hf2
          have htg1 : (2 ^ m + rg).testBit (m - 1) = rg.testBit (m - 1) := by
            rw [testBit_add_two_pow hlt, if_neg (by omega)]
          rw [htg1, htbm] at h2
          cases hprev : rg.testBit (m - 1) with
          | false => rfl
          | true => exact absurd ⟨hprev, rfl⟩ h2
      · rintro ⟨hnf1, hv, hprev⟩ g hg
        by_cases hgm : g = m
        · rcases hgm.symm with rfl
          refine ⟨fun hf1 => absurd hf1 hnf1, fun hm hf2 hboth => ?_⟩
          have htg1 : (2 ^ m + rg).testBit (m - 1) = rg.testBit (m - 1) := by
            rw [testBit_add_two_pow hlt, if_neg (by omega)]
          rw [htg1, hprev hm hf2] at hboth
          cases hboth.1
        · have hstep := hv g (by omega)
          have htg : (2 ^ m + rg).testBit g = rg.testBit g := by
            rw [testBit_add_two_pow hlt, if_neg (by omega)]
          have htg1 : 0 < g → (2 ^ m + rg).testBit (g - 1) = rg.testBit (g - 1) := fun _ => by
            rw [testBit_add_two_pow hlt, if_neg (by omega)]
          exact ⟨fun hf => by rw [htg]; exact hstep.1 hf,
            fun hg0 hf => by rw [htg, htg1 hg0]; exact hstep.2 hg0 hf⟩
    simp only [htbm, Nat.succ_pos, and_true, hcard, hv_iff]
    split_ifs <;> simp
  rw [sum_congr rfl hterm, ← sum_mul]
  by_cases hf1 : f1 m
  · rw [if_pos hf1]
    simp [hf1]
  · rw [if_neg hf1]
    by_cases hf2 : f2 m
    · rw [if_pos hf2, Nat.shiftLeft_eq, dpSum0]
      congr 1
      refine sum_congr rfl fun rg _ => ?_
      have hcond : (¬f1 m ∧ validRowGap f1 f2 m rg ∧ (0 < m → f2 m → rg.testBit (m - 1) = false)) ↔
          (validRowGap f1 f2 m rg ∧ (m = 0 ∨ rg.testBit (m - 1) = false)) := by
        constructor
        · rintro ⟨_, hv, hp⟩
          refine ⟨hv, ?_⟩
          by_cases hm0 : m = 0
          · exact Or.inl hm0
          · exact Or.inr (hp (by omega) hf2)
        · rintro ⟨hv, hm0 | htb⟩
          · exact ⟨hf1, hv, fun hm _ => by omega⟩
          · exact ⟨hf1, hv, fun _ _ => htb⟩
      simp only [hcond]
    · rw [if_neg hf2, Nat.shiftLeft_eq, dpSum_add]
      congr 1
      refine sum_congr rfl fun rg _ => ?_
      simp [hf1, hf2]

open Classical in
private lemma rowDpLoop_eq (w onlyDn onlyUp bothUD : ℕ) (n m : ℕ) :
    let rowMask := (1 <<< w) - 1
    let f1 := fun g => (((onlyDn >>> ((2 + g) * w)) ||| (onlyUp >>> ((3 + g) * w))) &&& rowMask) ≠ 0
    let f2 := fun g => ((bothUD >>> ((2 + g) * w)) &&& rowMask) ≠ 0
    rowDpLoop w rowMask n
      (onlyDn >>> ((2 + m) * w)) (onlyUp >>> ((3 + m) * w)) (bothUD >>> ((2 + m) * w))
      (dpSum0 f1 f2 m) (dpSum1 f1 f2 m) =
    dpSum0 f1 f2 (m + n) + dpSum1 f1 f2 (m + n) := by
  intro rowMask f1 f2
  induction n generalizing m with
  | zero => simp [rowDpLoop]
  | succ n ih =>
    unfold rowDpLoop
    simp only [withNat_eq]
    have hd : (onlyDn >>> ((2 + m) * w)) >>> w = onlyDn >>> ((2 + (m + 1)) * w) := by
      rw [← Nat.shiftRight_add]; congr 1; ring
    have hu : (onlyUp >>> ((3 + m) * w)) >>> w = onlyUp >>> ((3 + (m + 1)) * w) := by
      rw [← Nat.shiftRight_add]; congr 1; ring
    have hb : (bothUD >>> ((2 + m) * w)) >>> w = bothUD >>> ((2 + (m + 1)) * w) := by
      rw [← Nat.shiftRight_add]; congr 1; ring
    rw [hd, hu, hb]
    have h0 : dpSum0 f1 f2 m + dpSum1 f1 f2 m = dpSum0 f1 f2 (m + 1) := (dpSum0_succ f1 f2 m).symm
    cases hf1b : Nat.beq (((onlyDn >>> ((2 + m) * w)) ||| (onlyUp >>> ((3 + m) * w))) &&& rowMask) 0 with
    | false =>
      have hf1 : f1 m := Nat.ne_of_beq_eq_false hf1b
      have h1 : (0 : ℕ) = dpSum1 f1 f2 (m + 1) := by rw [dpSum1_succ, if_pos hf1]
      rw [h0, h1, ih (m + 1), show m + 1 + n = m + (n + 1) by omega]
    | true =>
      have hnf1 : ¬f1 m := fun h => h (Nat.eq_of_beq_eq_true hf1b)
      cases hf2b : Nat.beq ((bothUD >>> ((2 + m) * w)) &&& rowMask) 0 with
      | false =>
        have hf2 : f2 m := Nat.ne_of_beq_eq_false hf2b
        have h1 : dpSum0 f1 f2 m <<< 768 = dpSum1 f1 f2 (m + 1) := by
          rw [dpSum1_succ, if_neg hnf1, if_pos hf2]
        rw [h0, h1, ih (m + 1), show m + 1 + n = m + (n + 1) by omega]
      | true =>
        have hnf2 : ¬f2 m := fun h => h (Nat.eq_of_beq_eq_true hf2b)
        have h1 : (dpSum0 f1 f2 m + dpSum1 f1 f2 m) <<< 768 = dpSum1 f1 f2 (m + 1) := by
          rw [dpSum1_succ, if_neg hnf1, if_neg hnf2]
        rw [h1, h0, ih (m + 1), show m + 1 + n = m + (n + 1) by omega]

private lemma rowMask_ne_zero_iff (x s w : ℕ) :
    ((x >>> s) &&& ((1 <<< w) - 1)) ≠ 0 ↔ ∃ c < w, x.testBit (s + c) = true := by
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    apply Nat.eq_of_testBit_eq; intro c
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases hc : c < w
    · simp [hc, hall c hc]
    · simp [hc]
  · rintro ⟨c, hc, htb⟩ h0
    have h1 : (((x >>> s) &&& ((1 <<< w) - 1))).testBit c = false := by rw [h0]; simp
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
      Nat.testBit_two_pow_sub_one, decide_eq_true hc, htb] at h1
    cases h1

private lemma validRowGap_iff_needV {l k S needV rg : ℕ}
    (hS : S < 2 ^ ((6 + k) * (6 + l)))
    (hneed_sub : ∀ q, needV.testBit q = true → S.testBit q = true) :
    let w := 6 + l
    let vpBase := S &&& (S >>> w)
    let up := vpBase <<< w
    let allV := up ||| vpBase
    let onlyDn := needV &&& (needV ^^^ (needV &&& up))
    let onlyUp := needV &&& (needV ^^^ (needV &&& vpBase))
    let bothUD := needV &&& up &&& vpBase
    let rowMask := (1 <<< w) - 1
    let f1 := fun g => (((onlyDn >>> ((2 + g) * w)) ||| (onlyUp >>> ((3 + g) * w))) &&& rowMask) ≠ 0
    let f2 := fun g => ((bothUD >>> ((2 + g) * w)) &&& rowMask) ≠ 0
    let ad := q33 (6 + k) (6 + l) ((1 <<< ((6 + k) * (6 + l))) - 1) rg (k + 1) 0 0
    (needV &&& allV = needV ∧ validRowGap f1 f2 (k + 1) rg) ↔
      (needV &&& (needV ^^^ (needV &&& ((vpBase &&& ad) ||| ((vpBase &&& ad) <<< w))))) = 0 := by
  intro w vpBase up allV onlyDn onlyUp bothUD rowMask f1 f2 ad
  have hw_pos : 0 < w := by omega
  have hneed_lt : ∀ q, needV.testBit q = true → q < (6 + k) * w := by
    intro q hq
    have hSq := hneed_sub q hq
    by_contra hge
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hge)))
    rw [this] at hSq; cases hSq
  have had_tb : ∀ u, ad.testBit u = decide (u < (6 + k) * w ∧
      (2 ≤ u / w → u / w < 3 + k → rg.testBit (u / w - 2) = false)) :=
    fun u => testBit_allowDown l k rg u
  have hdiv_sub : ∀ q, w ≤ q → (q - w) / w = q / w - 1 := by
    intro q hqw
    have hdm := Nat.div_add_mod q w
    have hmod := Nat.mod_lt q hw_pos
    have hsub : q - w = w * (q / w - 1) + q % w := by
      have h1 : 1 ≤ q / w := (Nat.le_div_iff_mul_le hw_pos).mpr (by omega)
      have hle : w ≤ w * (q / w) := Nat.le_mul_of_pos_right w h1
      have : w * (q / w - 1) + w = w * (q / w) := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
      omega
    rw [hsub, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hmod, add_zero]
  have hf1_iff : ∀ g, f1 g ↔
      (∃ c < w, onlyDn.testBit ((2 + g) * w + c) = true) ∨
      (∃ c < w, onlyUp.testBit ((3 + g) * w + c) = true) := by
    intro g
    have hdistrib : (((onlyDn >>> ((2 + g) * w)) ||| (onlyUp >>> ((3 + g) * w))) &&& rowMask) =
        (((onlyDn >>> ((2 + g) * w)) &&& rowMask) ||| ((onlyUp >>> ((3 + g) * w)) &&& rowMask)) := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, Nat.testBit_or]
      cases (onlyDn >>> ((2 + g) * w)).testBit i <;>
        cases (onlyUp >>> ((3 + g) * w)).testBit i <;>
        cases rowMask.testBit i <;> rfl
    simp only [f1, hdistrib]
    rw [show ∀ a b : ℕ, (a ||| b) ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 from fun a b => by
      constructor
      · intro h; by_contra h2; push Not at h2; exact h (by rw [h2.1, h2.2]; rfl)
      · rintro (ha | hb) h0
        · apply ha; apply Nat.eq_of_testBit_eq; intro i
          have := congrArg (fun x => x.testBit i) h0
          simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
          rw [Nat.zero_testBit]; exact this.1
        · apply hb; apply Nat.eq_of_testBit_eq; intro i
          have := congrArg (fun x => x.testBit i) h0
          simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
          rw [Nat.zero_testBit]; exact this.2]
    rw [rowMask_ne_zero_iff, rowMask_ne_zero_iff]
  have hf2_iff : ∀ g, f2 g ↔ ∃ c < w, bothUD.testBit ((2 + g) * w + c) = true :=
    fun g => rowMask_ne_zero_iff bothUD ((2 + g) * w) w
  have hall_iff : needV &&& allV = needV ↔
      ∀ q, needV.testBit q = true → up.testBit q = true ∨ vpBase.testBit q = true := by
    constructor
    · intro h q hq
      have h1 : (needV &&& allV).testBit q = true := by rw [h]; exact hq
      simpa [allV, Nat.testBit_and, Nat.testBit_or, hq] using h1
    · intro h
      apply Nat.eq_of_testBit_eq; intro q
      rw [Nat.testBit_and]
      cases hq : needV.testBit q with
      | false => simp
      | true =>
        simp only [Bool.true_and, allV, Nat.testBit_or, Bool.or_eq_true]
        exact h q hq
  rw [q70, hall_iff]
  constructor
  · rintro ⟨hall, hv⟩ q hq
    have hqN := hneed_lt q hq
    have hq_eq : q = (q / w) * w + q % w := by have := Nat.div_add_mod q w; linarith
    have hqm : q % w < w := Nat.mod_lt q hw_pos
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_and]
    cases hup : up.testBit q with
    | false =>
      have hvp : vpBase.testBit q = true := (hall q hq).resolve_left (by simp [hup])
      have hod : onlyDn.testBit q = true := by simp [onlyDn, hq, hup]
      have had_q : ad.testBit q = true := by
        rw [had_tb, decide_eq_true_iff]
        refine ⟨hqN, fun hge hlt => ?_⟩
        set g := q / w - 2
        have hg : g < k + 1 := by omega
        have hq_g : q = (2 + g) * w + q % w := by rw [show 2 + g = q / w by omega]; exact hq_eq
        exact (hv g hg).1 ((hf1_iff g).mpr (Or.inl ⟨q % w, hqm, hq_g ▸ hod⟩))
      simp only [vpBase, Nat.testBit_and] at hvp
      simp only [hvp, had_q, Bool.and_true, Bool.true_or]
    | true =>
      have hup' : w ≤ q ∧ vpBase.testBit (q - w) = true := by
        simpa [up, Nat.testBit_shiftLeft] using hup
      cases hvp : vpBase.testBit q with
      | false =>
        have hou : onlyUp.testBit q = true := by simp [onlyUp, hq, hvp]
        have had_qw : ad.testBit (q - w) = true := by
          rw [had_tb, decide_eq_true_iff, hdiv_sub q hup'.1]
          refine ⟨by omega, fun hge hlt => ?_⟩
          set g := q / w - 3
          have hg : g < k + 1 := by omega
          have hq_g : q = (3 + g) * w + q % w := by rw [show 3 + g = q / w by omega]; exact hq_eq
          have : q / w - 1 - 2 = g := by omega
          rw [this]
          exact (hv g hg).1 ((hf1_iff g).mpr (Or.inr ⟨q % w, hqm, hq_g ▸ hou⟩))
        simp [hup'.1, hup'.2, had_qw]
      | true =>
        have hboth : bothUD.testBit q = true := by simp [bothUD, Nat.testBit_and, hq, hup, hvp]
        by_cases hr1 : q / w < 2 ∨ 3 + k ≤ q / w
        · have had_q : ad.testBit q = true := by
            rw [had_tb, decide_eq_true_iff]
            exact ⟨hqN, fun h1 h2 => by omega⟩
          simp only [vpBase, Nat.testBit_and] at hvp
          simp only [hvp, had_q, Bool.and_true, Bool.true_or]
        · by_cases hr2 : q / w = 2
          · have had_qw : ad.testBit (q - w) = true := by
              rw [had_tb, decide_eq_true_iff, hdiv_sub q hup'.1]
              exact ⟨by omega, fun h1 _ => by omega⟩
            simp [hup'.1, hup'.2, had_qw]
          · set g := q / w - 2
            have hg0 : 0 < g := by omega
            have hg : g < k + 1 := by omega
            have hq_g : q = (2 + g) * w + q % w := by rw [show 2 + g = q / w by omega]; exact hq_eq
            have hnotboth := (hv g hg).2 hg0 ((hf2_iff g).mpr ⟨q % w, hqm, hq_g ▸ hboth⟩)
            cases hrg_g : rg.testBit g with
            | false =>
              have had_q : ad.testBit q = true := by
                rw [had_tb, decide_eq_true_iff]
                exact ⟨hqN, fun _ _ => hrg_g⟩
              simp only [vpBase, Nat.testBit_and] at hvp
              simp only [hvp, had_q, Bool.and_true, Bool.true_or]
            | true =>
              have hrg_g1 : rg.testBit (g - 1) = false := by
                cases h1 : rg.testBit (g - 1) with
                | false => rfl
                | true => exact absurd ⟨h1, hrg_g⟩ hnotboth
              have had_qw : ad.testBit (q - w) = true := by
                rw [had_tb, decide_eq_true_iff, hdiv_sub q hup'.1]
                refine ⟨by omega, fun _ _ => ?_⟩
                rw [show q / w - 1 - 2 = g - 1 by omega]
                exact hrg_g1
              simp [hup'.1, hup'.2, had_qw]
  · intro hall
    refine ⟨fun q hq => ?_, fun g hg => ?_⟩
    · have h1 := hall q hq
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
      rcases h1 with ⟨hvp, _⟩ | ⟨hqw, hvp, _⟩
      · exact Or.inr hvp
      · exact Or.inl (by simp [up, Nat.testBit_shiftLeft, hqw, hvp])
    · refine ⟨fun hf1 => ?_, fun hg0 hf2 hboth => ?_⟩
      · rcases (hf1_iff g).mp hf1 with ⟨c, hc, hod⟩ | ⟨c, hc, hou⟩
        · set q := (2 + g) * w + c
          have hqdiv : q / w = 2 + g := by
            rw [show q = w * (2 + g) + c by ring, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hc, add_zero]
          have hq : needV.testBit q = true := by
            simp only [onlyDn, q92, Bool.and_eq_true] at hod; exact hod.1
          have hup_f : up.testBit q = false := by
            simp only [onlyDn, q92, Bool.and_eq_true, Bool.not_eq_true'] at hod; exact hod.2
          have h1 := hall q hq
          simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
          rcases h1 with ⟨_, had_q⟩ | ⟨hqw, hvp_qw, _⟩
          · rw [had_tb, decide_eq_true_iff, hqdiv] at had_q
            have := had_q.2 (by omega) (by omega)
            rwa [show 2 + g - 2 = g by omega] at this
          · have hup_t : up.testBit q = true := by simp [up, Nat.testBit_shiftLeft, hqw, hvp_qw]
            rw [hup_t] at hup_f; cases hup_f
        · set q := (3 + g) * w + c
          have hqw : w ≤ q := by dsimp [q]; nlinarith
          have hqdiv : q / w = 3 + g := by
            rw [show q = w * (3 + g) + c by ring, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hc, add_zero]
          have hq : needV.testBit q = true := by
            simp only [onlyUp, q92, Bool.and_eq_true] at hou; exact hou.1
          have hvp_f : vpBase.testBit q = false := by
            simp only [onlyUp, q92, Bool.and_eq_true, Bool.not_eq_true'] at hou; exact hou.2
          have h1 := hall q hq
          simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
          rcases h1 with ⟨hvp_t, _⟩ | ⟨_, _, had_qw⟩
          · rw [hvp_t] at hvp_f; cases hvp_f
          · rw [had_tb, decide_eq_true_iff, hdiv_sub q hqw, hqdiv] at had_qw
            have := had_qw.2 (by omega) (by omega)
            rwa [show 3 + g - 1 - 2 = g by omega] at this
      · obtain ⟨c, hc, hbud⟩ := (hf2_iff g).mp hf2
        set q := (2 + g) * w + c
        have hqw : w ≤ q := by dsimp [q]; nlinarith
        have hqdiv : q / w = 2 + g := by
          rw [show q = w * (2 + g) + c by ring, Nat.mul_add_div hw_pos, Nat.div_eq_of_lt hc, add_zero]
        have hq : needV.testBit q = true := by
          simp only [bothUD, Nat.testBit_and, Bool.and_eq_true] at hbud; exact hbud.1.1
        have h1 := hall q hq
        simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
        rcases h1 with ⟨_, had_q⟩ | ⟨_, _, had_qw⟩
        · rw [had_tb, decide_eq_true_iff, hqdiv] at had_q
          have := had_q.2 (by omega) (by omega)
          rw [show 2 + g - 2 = g by omega, hboth.2] at this; cases this
        · rw [had_tb, decide_eq_true_iff, hdiv_sub q hqw, hqdiv] at had_qw
          have := had_qw.2 (by omega) (by omega)
          rw [show 2 + g - 1 - 2 = g - 1 by omega, hboth.1] at this; cases this

open Classical in
private lemma rowDp_eq_sum {l k S cg : ℕ} (hS : S < 2 ^ ((6 + k) * (6 + l))) :
    let w := 6 + l
    let vpBase := S &&& (S >>> w)
    let up := vpBase <<< w
    let allV := up ||| vpBase
    let ar := q29 (6 + k) (6 + l) (q18 (6 + k) (6 + l) (6 + k) 0) cg (l + 1) 0 0
    let hp := (S &&& (S >>> 1)) &&& ar
    let hasH := hp ||| (hp <<< 1)
    let needV := S &&& (S ^^^ (S &&& hasH))
    rowDp (k + 1) w ((1 <<< w) - 1) (2 * w) (3 * w) vpBase up allV needV =
      ∑ rg ∈ range (2 ^ (k + 1)), if q48 l k S rg cg then 2 ^ (768 * q3 (k + 1) rg) else 0 := by
  intro w vpBase up allV ar hp hasH needV
  have hneed_sub : ∀ q, needV.testBit q = true → S.testBit q = true := by
    intro q hq; simp only [needV, q92, Bool.and_eq_true] at hq; exact hq.1
  unfold rowDp
  cases hbeq : Nat.beq (needV &&& allV) needV with
  | false =>
    have hne := Nat.ne_of_beq_eq_false hbeq
    symm
    refine sum_eq_zero fun rg _ => ?_
    have hnot : ¬q48 l k S rg cg := by
      intro hok
      have h0 := (evalLeaf_skel_hok (rg := rg) (cg := cg) hS).mpr hok
      have hv := (validRowGap_iff_needV (rg := rg) hS hneed_sub).mpr h0
      exact hne hv.1
    rw [if_neg hnot]
  | true =>
    have hall : needV &&& allV = needV := Nat.eq_of_beq_eq_true hbeq
    simp only [withNat_eq]
    set onlyDn := needV &&& (needV ^^^ (needV &&& up))
    set onlyUp := needV &&& (needV ^^^ (needV &&& vpBase))
    set bothUD := needV &&& up &&& vpBase
    set rowMask := (1 <<< w) - 1
    set f1 := fun g => (((onlyDn >>> ((2 + g) * w)) ||| (onlyUp >>> ((3 + g) * w))) &&& rowMask) ≠ 0
    set f2 := fun g => ((bothUD >>> ((2 + g) * w)) &&& rowMask) ≠ 0
    have hdp0 : dpSum0 f1 f2 0 = 1 := by simp [dpSum0, validRowGap, q78]
    have hdp1 : dpSum1 f1 f2 0 = 0 := by simp [dpSum1]
    have hloop := rowDpLoop_eq w onlyDn onlyUp bothUD (k + 1) 0
    dsimp only at hloop
    rw [hdp0, hdp1, add_zero, zero_add] at hloop
    rw [hloop, dpSum_add]
    refine sum_congr rfl fun rg _ => ?_
    have hiff : validRowGap f1 f2 (k + 1) rg ↔ q48 l k S rg cg := by
      have hok := evalLeaf_skel_hok (rg := rg) (cg := cg) hS
      dsimp only at hok
      have hv := validRowGap_iff_needV (rg := rg) hS hneed_sub
      dsimp only at hv
      exact ⟨fun h => hok.mp (hv.mp ⟨hall, h⟩), fun h => (hv.mpr (hok.mpr h)).2⟩
    by_cases h : validRowGap f1 f2 (k + 1) rg
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

open Classical in
lemma evalLeaf_skel {l k S : ℕ} (hl : l ≤ 4) (hk : k ≤ 8) (hS : S < 2 ^ ((6 + k) * (6 + l))) :
    q37 (q19 l k false) S 0 = q12 128 60 (skelSlot l k S) := by
  have h1 := (evalLeaf_skel_hleaf l k S).trans (evalAllowR_map_range _ _ _ _ _ _ _ _ _ _ _ _)
  have hsingle : ∀ cg ∈ range (2 ^ (l + 1)),
      q36 (k + 1) (6 + l) ((1 <<< (6 + l)) - 1) (2 * (6 + l)) (3 * (6 + l)) S
        (S &&& (S >>> (6 + l))) ((S &&& (S >>> (6 + l))) <<< (6 + l))
        (((S &&& (S >>> (6 + l))) <<< (6 + l)) ||| (S &&& (S >>> (6 + l))))
        (S &&& (S >>> 1))
        [(pop64 cg, q29 (6 + k) (6 + l) (q18 (6 + k) (6 + l) (6 + k) 0) cg (l + 1) 0 0)] 0 =
      q12 128 60 (fun m => ∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m) := by
    intro cg hcg
    have hzc_eq : pop64 cg = q3 (l + 1) cg := stepA_pop (by omega) (mem_range.mp hcg)
    simp only [q36, withNat_eq]
    have hpoly : ∀ p : ℕ,
        (match Nat.beq p 0 with | true => 0 | false => 0 + (p <<< (128 * pop64 cg))) =
          p <<< (128 * pop64 cg) := by
      intro p
      cases hp : Nat.beq p 0 with
      | true => rw [Nat.eq_of_beq_eq_true hp]; simp
      | false => simp
    rw [hpoly, rowDp_eq_sum (cg := cg) hS, Nat.shiftLeft_eq, sum_mul, hzc_eq]
    refine (sum_congr rfl fun rg _ => ?_).trans (q121 128 60 _ _)
    have hslot_lt : q3 (k + 1) rg * 6 + q3 (l + 1) cg < 60 := by
      have := q118 (k + 1) rg; have := q118 (l + 1) cg; omega
    rw [skelPairTerm_packSlots (W := 128) hslot_lt]
    split_ifs with hok
    · rw [← pow_add]; congr 1; ring
    · simp
  exact h1.trans ((sum_congr rfl hsingle).trans (q121 128 60 _ _))

open Classical in
theorem klPacked_extract {l k zr zc : ℕ} (hl : l ≤ 4) (hk : k ≤ 8 - l)
    (hzr : zr ≤ k + 1) (hzc : zc ≤ l + 1) :
    ((q7 l k >>> (128 * (zr * 6 + zc))) &&& q86) =
      ∑ S ∈ ValidSet l k false 0 0, skelSlot l k S (zr * 6 + zc) := by
  have hmask : q86 = 2 ^ 128 - 1 := by decide +kernel
  have hkl : k + l ≤ 8 := by omega
  have hN : (6 + k) * (6 + l) ≤ 100 := by nlinarith
  have hk8 : k ≤ 8 := by omega
  have hleaf_eq : ∀ S ∈ ValidSet l k false 0 0,
      q37 (q19 l k false) S 0 = q12 128 60 (skelSlot l k S) := by
    intro S hS
    simp only [ValidSet, mem_filter, mem_range] at hS
    exact evalLeaf_skel hl hk8 hS.1
  have hsum_eq : q7 l k =
      q12 128 60 (fun m => ∑ S ∈ ValidSet l k false 0 0, skelSlot l k S m) :=
    (klPacked_eq_sum hN).trans ((sum_congr rfl hleaf_eq).trans (q121 _ _ _ _))
  have hslot_lt : zr * 6 + zc < 60 := by omega
  have hbd : ∀ m < 60, (∑ S ∈ ValidSet l k false 0 0, skelSlot l k S m) < 2 ^ 128 := by
    intro m _
    have hcard_V : (ValidSet l k false 0 0).card ≤ 2 ^ 100 := by
      have hsub : ValidSet l k false 0 0 ⊆ range (2 ^ ((6 + k) * (6 + l))) := filter_subset _ _
      exact (card_le_card hsub).trans (by rw [card_range]; exact Nat.pow_le_pow_right (by omega) hN)
    have hslot_le : ∀ S ∈ ValidSet l k false 0 0, skelSlot l k S m ≤ 2 ^ 10 := by
      intro S _
      unfold skelSlot
      have hin : ∀ cg ∈ range (2 ^ (l + 1)),
          (∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m) ≤ 2 ^ (k + 1) := by
        intro cg _
        have h1 : ∀ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m ≤ 1 := by
          intro rg _; unfold skelPairTerm; split_ifs <;> omega
        have h2 := sum_le_card_nsmul (range (2 ^ (k + 1))) (fun rg => skelPairTerm l k S rg cg m) 1 h1
        rw [card_range] at h2; simpa using h2
      have hout := sum_le_card_nsmul (range (2 ^ (l + 1)))
        (fun cg => ∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m) (2 ^ (k + 1)) hin
      rw [card_range] at hout
      have hmul : (range (2 ^ (l + 1))).card • 2 ^ (k + 1) = 2 ^ ((l + 1) + (k + 1)) := by
        rw [card_range]; change 2 ^ (l + 1) * 2 ^ (k + 1) = _; rw [← pow_add]
      have hout' : (∑ cg ∈ range (2 ^ (l + 1)), ∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m) ≤
          2 ^ ((l + 1) + (k + 1)) := by
        have := sum_le_card_nsmul (range (2 ^ (l + 1)))
          (fun cg => ∑ rg ∈ range (2 ^ (k + 1)), skelPairTerm l k S rg cg m) (2 ^ (k + 1)) hin
        rwa [hmul] at this
      exact hout'.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 : ∑ S ∈ ValidSet l k false 0 0, skelSlot l k S m ≤
        (ValidSet l k false 0 0).card * 2 ^ 10 :=
      sum_le_card_nsmul (ValidSet l k false 0 0) (fun S => skelSlot l k S m) (2 ^ 10) hslot_le
    have h2 : (ValidSet l k false 0 0).card * 2 ^ 10 ≤ 2 ^ 100 * 2 ^ 10 :=
      Nat.mul_le_mul_right _ hcard_V
    have h3 : 2 ^ 100 * 2 ^ 10 < 2 ^ 128 := by norm_num
    exact lt_of_le_of_lt (h1.trans h2) h3
  exact (congrArg₂ (fun x y => (x >>> (128 * (zr * 6 + zc))) &&& y) hsum_eq hmask).trans
    (q39 (W := 128) (M := 60)
      (f := fun m => ∑ S ∈ ValidSet l k false 0 0, skelSlot l k S m) hbd hslot_lt)

lemma ValidSkel_iff (l k : ℕ) (mode6 : Bool) (S : ℕ) :
    q90 l k mode6 S ↔
      S < 2 ^ ((6 + k) * (6 + l)) ∧
      (∀ wi < 16, q3 ((6 + k) * (6 + l)) (S &&& q4 l k wi) = 4) ∧
      (∀ q < (6 + k) * (6 + l), S.testBit q = true →
        ∃ p < (6 + k) * (6 + l), q35 (6 + l) q p ∧ S.testBit p = true) ∧
      ((∀ i, 3 ≤ i → i < 3 + k → ∃ j < 6 + l, S.testBit (i * (6 + l) + j) = true) ∧
       (∀ j, 3 ≤ j → j < 3 + l → ∃ i < 6 + k, S.testBit (i * (6 + l) + j) = true)) ∧
      (¬(S.testBit 0 = false ∧ S.testBit 1 = true ∧ S.testBit (6 + l) = true) ∧
       ¬(S.testBit ((6 + l) - 1) = false ∧ S.testBit ((6 + l) - 2) = true ∧ S.testBit (2 * (6 + l) - 1) = true) ∧
       ¬(S.testBit (((6 + k) - 1) * (6 + l)) = false ∧ S.testBit (((6 + k) - 1) * (6 + l) + 1) = true ∧ S.testBit (((6 + k) - 2) * (6 + l)) = true) ∧
       ¬(S.testBit ((6 + k) * (6 + l) - 1) = false ∧ S.testBit ((6 + k) * (6 + l) - 2) = true ∧ S.testBit (((6 + k) - 1) * (6 + l) - 1) = true)) := by
  unfold q90
  dsimp only
  refine and_congr_right fun hS => and_congr_right fun _ => ?_
  rw [reqMasks_spec hS, checkCorners_spec]
  refine and_congr_left fun _ => forall₂_congr fun q hq => imp_congr_right fun _ => ?_
  obtain ⟨_, _, htb⟩ := q102 (l := l) (k := k) hq
  unfold nbmOf
  constructor
  · intro hne
    by_contra hall; push Not at hall; apply hne
    apply Nat.eq_of_testBit_eq; intro p
    rw [Nat.testBit_and, htb p, Nat.zero_testBit]
    by_cases hp : p < (6 + k) * (6 + l) ∧ q35 (6 + l) q p
    · rw [decide_eq_true hp, Bool.and_true]
      exact eq_false_of_ne_true (hall p hp.1 hp.2)
    · rw [decide_eq_false hp, Bool.and_false]
  · rintro ⟨p, hp, hadj, hSp⟩ h0
    have : (S &&& (q42 l k q).2).testBit p = true := by
      rw [Nat.testBit_and, hSp, htb p, decide_eq_true ⟨hp, hadj⟩]; rfl
    rw [h0] at this; simp at this

open Classical in
theorem count6Fast_eq_card :
    q117 =
      ((range (2 ^ 36)).filter fun S =>
        q90 0 0 true S ∧
        (∀ q < 36, S.testBit q = false → ∃ p < 36, q35 6 q p ∧ S.testBit p = false)).card := by
  rw [count6Fast_eq_sum]
  have hleaf : ∀ S ∈ ValidSet 0 0 true 0 0,
      q37 (q19 0 0 true) S 0 =
        if ∀ q < 36, S.testBit q = false → ∃ p < 36, q35 6 q p ∧ S.testBit p = false then 1 else 0 := by
    intro S hS
    simp only [ValidSet, mem_filter, mem_range] at hS
    exact evalLeaf_mode6 hS.1
  have hf_eq : ((range (2 ^ 36)).filter fun S =>
        q90 0 0 true S ∧
        (∀ q < 36, S.testBit q = false → ∃ p < 36, q35 6 q p ∧ S.testBit p = false)) =
      ((ValidSet 0 0 true 0 0).filter fun S =>
        ∀ q < 36, S.testBit q = false → ∃ p < 36, q35 6 q p ∧ S.testBit p = false) := by
    ext S
    simp only [ValidSet, mem_filter, Nat.and_zero, and_true, and_assoc]
  rw [sum_congr rfl hleaf, hf_eq, card_eq_sum_ones, sum_filter]



/-! ### Expansion formulas and rectangular grid mask bijections -/

def q5 (m k z : Nat) : Nat :=
  match Nat.blt m k with
  | true => 0
  | false =>
    let rem := m - k
    match z with
    | 0 => match Nat.beq rem 0 with | true => 1 | false => 0
    | zp + 1 =>
      match Nat.blt rem (zp + 1) with
      | true => 0
      | false => binom (rem - 1) zp

def sumZc (m l wr zr packed : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | cnt + 1, zc, acc =>
    let wc := q5 m l zc
    let term := ((packed >>> (128 * (zr * 6 + zc))) &&& q86) * wr * wc
    sumZc m l wr zr packed cnt (zc + 1) (acc + term)

def sumZr (m l k packed : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | cnt + 1, zr, acc =>
    let wr := q5 m k zr
    let sub := sumZc m l wr zr packed (l + 2) 0 0
    sumZr m l k packed cnt (zr + 1) (acc + sub)

def q25 (m l k packed : Nat) : Nat :=
  let mult := match Nat.beq l k with | true => 1 | false => 2
  mult * sumZr m l k packed (k + 2) 0 0

def q123 (n : Nat) : Nat :=
  if n = 6 then q117
  else q25 (n - 6) 0 0 (q7 0 0) + q25 (n - 6) 0 1 (q7 0 1) + q25 (n - 6) 0 2 (q7 0 2) + q25 (n - 6) 0 3 (q7 0 3) + q25 (n - 6) 0 4 (q7 0 4) + q25 (n - 6) 0 5 (q7 0 5) + q25 (n - 6) 0 6 (q7 0 6) + q25 (n - 6) 0 7 (q7 0 7) + q25 (n - 6) 0 8 (q7 0 8) + q25 (n - 6) 1 1 (q7 1 1) + q25 (n - 6) 1 2 (q7 1 2) + q25 (n - 6) 1 3 (q7 1 3) + q25 (n - 6) 1 4 (q7 1 4) + q25 (n - 6) 1 5 (q7 1 5) + q25 (n - 6) 1 6 (q7 1 6) + q25 (n - 6) 1 7 (q7 1 7) + q25 (n - 6) 2 2 (q7 2 2) + q25 (n - 6) 2 3 (q7 2 3) + q25 (n - 6) 2 4 (q7 2 4) + q25 (n - 6) 2 5 (q7 2 5) + q25 (n - 6) 2 6 (q7 2 6) + q25 (n - 6) 3 3 (q7 3 3) + q25 (n - 6) 3 4 (q7 3 4) + q25 (n - 6) 3 5 (q7 3 5) + q25 (n - 6) 4 4 (q7 4 4)

lemma waysExpand_of_lt {m k z : ℕ} (h : m < k) : q5 m k z = 0 := by
  unfold q5; rw [Nat.blt_eq.mpr h]

lemma waysExpand_eq_formula {m k z : ℕ} (h : k ≤ m) :
    q5 m k z = q45 (m - k) z := by
  unfold q5 q45
  rw [nat_blt_eq, decide_eq_false (by omega)]
  dsimp only
  cases z with
  | zero =>
    dsimp only
    cases hbeq : Nat.beq (m - k) 0 with
    | true => rw [if_pos (Nat.eq_of_beq_eq_true hbeq)]
    | false => rw [if_neg (Nat.ne_of_beq_eq_false hbeq)]
  | succ zp =>
    dsimp only
    rw [nat_blt_eq]
    by_cases hlt : m - k < zp + 1
    · rw [decide_eq_true hlt, if_pos hlt]
    · rw [decide_eq_false hlt, if_neg hlt]

private lemma sumZc_eq (m l wr zr packed : ℕ) :
    ∀ cnt zc0 acc,
      sumZc m l wr zr packed cnt zc0 acc =
        acc + ∑ t ∈ range cnt,
          ((packed >>> (128 * (zr * 6 + (zc0 + t)))) &&& q86) * wr * q5 m l (zc0 + t) := by
  intro cnt
  induction cnt with
  | zero => simp [sumZc]
  | succ cnt ih =>
    intro zc0 acc
    rw [sumZc, ih, sum_range_succ', add_zero]
    have hs : (∑ t ∈ range cnt,
        ((packed >>> (128 * (zr * 6 + (zc0 + 1 + t)))) &&& q86) * wr * q5 m l (zc0 + 1 + t)) =
      ∑ t ∈ range cnt,
        ((packed >>> (128 * (zr * 6 + (zc0 + (t + 1))))) &&& q86) * wr * q5 m l (zc0 + (t + 1)) := by
      refine sum_congr rfl fun t _ => ?_
      rw [show zc0 + 1 + t = zc0 + (t + 1) by omega]
    rw [hs]; omega

lemma sumZr_eq (m l k packed : ℕ) :
    sumZr m l k packed (k + 2) 0 0 =
      ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
        ((packed >>> (128 * (zr * 6 + zc))) &&& q86) * q5 m k zr * q5 m l zc := by
  suffices h : ∀ cnt zr0 acc,
      sumZr m l k packed cnt zr0 acc =
        acc + ∑ r ∈ range cnt, ∑ zc ∈ range (l + 2),
          ((packed >>> (128 * ((zr0 + r) * 6 + zc))) &&& q86) *
            q5 m k (zr0 + r) * q5 m l zc by
    simpa using h (k + 2) 0 0
  intro cnt
  induction cnt with
  | zero => simp [sumZr]
  | succ cnt ih =>
    intro zr0 acc
    rw [sumZr, ih, sumZc_eq, zero_add]
    have hs : (∑ r ∈ range cnt, ∑ zc ∈ range (l + 2),
        ((packed >>> (128 * ((zr0 + 1 + r) * 6 + zc))) &&& q86) *
          q5 m k (zr0 + 1 + r) * q5 m l zc) =
      ∑ r ∈ range cnt, ∑ zc ∈ range (l + 2),
        ((packed >>> (128 * ((zr0 + (r + 1)) * 6 + zc))) &&& q86) *
          q5 m k (zr0 + (r + 1)) * q5 m l zc := by
      refine sum_congr rfl fun r _ => sum_congr rfl fun zc _ => ?_
      rw [show zr0 + 1 + r = zr0 + (r + 1) by omega]
    have h0 : (∑ t ∈ range (l + 2),
        ((packed >>> (128 * (zr0 * 6 + (0 + t)))) &&& q86) * q5 m k zr0 * q5 m l (0 + t)) =
      ∑ zc ∈ range (l + 2),
        ((packed >>> (128 * (zr0 * 6 + zc))) &&& q86) * q5 m k zr0 * q5 m l zc := by
      simp
    rw [hs, h0, sum_range_succ' (fun r => ∑ zc ∈ range (l + 2),
      ((packed >>> (128 * ((zr0 + r) * 6 + zc))) &&& q86) * q5 m k (zr0 + r) * q5 m l zc), add_zero]
    omega

def decPt {h w : ℕ} (hw : 0 < w) (q : ℕ) (hq : q < h * w) : Fin h × Fin w :=
  (⟨q / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq)⟩, ⟨q % w, Nat.mod_lt q hw⟩)

lemma enc_lt {h w : ℕ} (p : Fin h × Fin w) : p.1.val * w + p.2.val < h * w := by
  have hle : (p.1.val + 1) * w ≤ h * w := Nat.mul_le_mul_right w p.1.isLt
  have hp2 := p.2.isLt
  rw [add_mul, one_mul] at hle; omega

lemma q71 {h w : ℕ} (hw : 0 < w) (p : Fin h × Fin w) :
    decPt hw (p.1.val * w + p.2.val) (enc_lt p) = p := by
  ext <;> simp only [decPt]
  · rw [mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt p.2.isLt, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

lemma q43 {h w : ℕ} (hw : 0 < w) {q : ℕ} (hq : q < h * w) :
    (decPt hw q hq).1.val * w + (decPt hw q hq).2.val = q := by
  simp only [decPt]
  have := Nat.div_add_mod q w; rw [mul_comm] at this; exact this

def q13 (h w S : ℕ) : Finset (Fin h × Fin w) :=
  univ.filter fun p => S.testBit (p.1.val * w + p.2.val) = true

open Classical in
noncomputable def maskOfSet {h w : ℕ} (hw : 0 < w) (s : Finset (Fin h × Fin w)) : ℕ :=
  q12 1 (h * w) (fun q => if hq : q < h * w then if decPt hw q hq ∈ s then 1 else 0 else 0)

lemma q127 {h w : ℕ} (hw : 0 < w) (s : Finset (Fin h × Fin w)) :
    maskOfSet hw s < 2 ^ (h * w) := by
  have h := q116 (W := 1) (M := h * w)
    (f := fun q => by classical exact if hq : q < h * w then if decPt hw q hq ∈ s then 1 else 0 else 0)
    (fun q _ => by split_ifs <;> omega)
  rwa [one_mul] at h

lemma testBit_maskOfSet {h w : ℕ} (hw : 0 < w) (s : Finset (Fin h × Fin w))
    {q : ℕ} (hq : q < h * w) :
    (maskOfSet hw s).testBit q = decide (decPt hw q hq ∈ s) := by
  classical
  have hex := q39 (W := 1) (M := h * w)
    (f := fun u => if hu : u < h * w then if decPt hw u hu ∈ s then 1 else 0 else 0)
    (fun u _ => by split_ifs <;> omega) hq
  change ((maskOfSet hw s >>> (1 * q)) &&& (2 ^ 1 - 1)) = _ at hex
  rw [one_mul, show 2 ^ 1 - 1 = 1 from rfl, dif_pos hq] at hex
  rw [← q58, hex]
  by_cases hm : decPt hw q hq ∈ s
  · rw [if_pos hm, decide_eq_true hm]; rfl
  · rw [if_neg hm, decide_eq_false hm]; rfl

lemma q69 {h w : ℕ} (hw : 0 < w) (s : Finset (Fin h × Fin w)) :
    q13 h w (maskOfSet hw s) = s := by
  ext p
  simp only [q13, mem_filter, mem_univ, true_and]
  rw [testBit_maskOfSet hw s (enc_lt p), q71, decide_eq_true_iff]

lemma maskOfSet_setOfMask {h w : ℕ} (hw : 0 < w) {S : ℕ} (hS : S < 2 ^ (h * w)) :
    maskOfSet hw (q13 h w S) = S := by
  apply Nat.eq_of_testBit_eq; intro q
  by_cases hq : q < h * w
  · rw [testBit_maskOfSet hw _ hq]
    simp only [q13, mem_filter, mem_univ, true_and, q43 hw hq]
    cases S.testBit q <;> rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (q127 hw _) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hq))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hS (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hq)))]

lemma q103 {l k wi S : ℕ} (hwi : wi < 16) :
    q3 ((6 + k) * (6 + l)) (S &&& q4 l k wi) =
      ((univ.filter fun p : Fin (6 + k) × Fin (6 + l) => q40 k l wi p.1.val p.2.val) ∩
        q13 (6 + k) (6 + l) S).card := by
  have hw : 0 < 6 + l := by omega
  unfold q3
  refine card_bij (fun q hq => decPt hw q (mem_range.mp (mem_filter.mp hq).1)) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_range, Nat.testBit_and, testBit_winMaskOf hwi,
      Bool.and_eq_true, decide_eq_true_eq] at hq
    simp only [mem_inter, mem_filter, mem_univ, true_and, q13, q43 hw hq.1]
    exact ⟨hq.2.2.2, hq.2.1⟩
  · intro q1 hq1 q2 hq2 heq
    have h1 := q43 hw (mem_range.mp (mem_filter.mp hq1).1)
    have h2 := q43 hw (mem_range.mp (mem_filter.mp hq2).1)
    rw [heq] at h1; omega
  · intro p hp
    simp only [mem_inter, mem_filter, mem_univ, true_and, q13] at hp
    refine ⟨p.1.val * (6 + l) + p.2.val, ?_, q71 hw p⟩
    have hlt := enc_lt p
    have hd_eq := q71 hw p
    have hdiv : (p.1.val * (6 + l) + p.2.val) / (6 + l) = p.1.val :=
      congrArg (fun x => x.1.val) hd_eq
    have hmod : (p.1.val * (6 + l) + p.2.val) % (6 + l) = p.2.val :=
      congrArg (fun x => x.2.val) hd_eq
    simp only [mem_filter, mem_range, Nat.testBit_and, testBit_winMaskOf hwi,
      Bool.and_eq_true, decide_eq_true_eq, hdiv, hmod]
    exact ⟨hlt, hp.2, hlt, hp.1⟩

lemma q91 (p p' : Pt 6) :
    Adj p p' ↔ q35 6 (p.1.val * 6 + p.2.val) (p'.1.val * 6 + p'.2.val) := by
  have hw : 0 < 6 := by omega
  have hd1 : (p.1.val * 6 + p.2.val) / 6 = p.1.val := congrArg (fun x => x.1.val) (q71 hw p)
  have hm1 : (p.1.val * 6 + p.2.val) % 6 = p.2.val := congrArg (fun x => x.2.val) (q71 hw p)
  have hd2 : (p'.1.val * 6 + p'.2.val) / 6 = p'.1.val := congrArg (fun x => x.1.val) (q71 hw p')
  have hm2 : (p'.1.val * 6 + p'.2.val) % 6 = p'.2.val := congrArg (fun x => x.2.val) (q71 hw p')
  unfold Adj q35
  rw [hd1, hm1, hd2, hm2, Fin.ext_iff, Fin.ext_iff]

/-! ### Case `n = 6` -/

open Classical in
lemma natCard_subtype_eq_filter {α : Type*} [Fintype α] (P : α → Prop) :
    Nat.card { x : α // P x } = (univ.filter P).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

lemma validH2_six_iff_mask {S : ℕ} (hS : S < 2 ^ 36) :
    ValidH2 6 (q13 6 6 S) ↔
      q90 0 0 true S ∧
      (∀ q < 36, S.testBit q = false → ∃ p < 36, q35 6 q p ∧ S.testBit p = false) := by
  have hw : 0 < 6 := by omega
  rw [validH2_iff_validFull (by omega), ValidSkel_iff]
  constructor
  · rintro ⟨hwin, hgood⟩
    have hwin16 : ∀ wi < 16, q3 36 (S &&& q4 0 0 wi) = 4 := by
      intro wi hwi
      change q3 ((6 + 0) * (6 + 0)) (S &&& q4 0 0 wi) = 4
      rw [q103 hwi]
      have hrt := hwin (wi / 4) (by omega) (wi % 4) (by omega)
      convert hrt using 2
      simp only [q17, q40]
    have h1 : ∀ q < 36, S.testBit q = true → ∃ p < 36, q35 6 q p ∧ S.testBit p = true := by
      intro q hq hSq
      let pt := decPt (h := 6) hw q hq
      have hmem : pt ∈ q13 6 6 S := by
        simp [q13, pt, q43 (h := 6) hw hq, hSq]
      obtain ⟨pt', hadj, hiff⟩ := hgood pt
      have hmem' : pt' ∈ q13 6 6 S := hiff.mpr hmem
      simp only [q13, mem_filter, mem_univ, true_and] at hmem'
      refine ⟨pt'.1.val * 6 + pt'.2.val, enc_lt pt', ?_, hmem'⟩
      have hadj' := (q91 pt pt').mp hadj
      rwa [q43 (h := 6) hw hq] at hadj'
    have h0 : ∀ q < 36, S.testBit q = false → ∃ p < 36, q35 6 q p ∧ S.testBit p = false := by
      intro q hq hSq
      let pt := decPt (h := 6) hw q hq
      have hnmem : pt ∉ q13 6 6 S := by
        simp [q13, pt, q43 (h := 6) hw hq, hSq]
      obtain ⟨pt', hadj, hiff⟩ := hgood pt
      have hnmem' : pt' ∉ q13 6 6 S := fun hm => hnmem (hiff.mp hm)
      simp only [q13, mem_filter, mem_univ, true_and, Bool.not_eq_true] at hnmem'
      refine ⟨pt'.1.val * 6 + pt'.2.val, enc_lt pt', ?_, hnmem'⟩
      have hadj' := (q91 pt pt').mp hadj
      rwa [q43 (h := 6) hw hq] at hadj'
    have hcor : ¬(S.testBit 0 = false ∧ S.testBit 1 = true ∧ S.testBit 6 = true) ∧
        ¬(S.testBit 5 = false ∧ S.testBit 4 = true ∧ S.testBit 11 = true) ∧
        ¬(S.testBit 30 = false ∧ S.testBit 31 = true ∧ S.testBit 24 = true) ∧
        ¬(S.testBit 35 = false ∧ S.testBit 34 = true ∧ S.testBit 29 = true) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨hc0, hc1, hc2⟩
        obtain ⟨p, hp, hadj, hSp⟩ := h0 0 (by omega) hc0
        have hp_cases : p = 1 ∨ p = 6 := by unfold q35 at hadj; omega
        rcases hp_cases with rfl | rfl <;> simp_all
      · rintro ⟨hc0, hc1, hc2⟩
        obtain ⟨p, hp, hadj, hSp⟩ := h0 5 (by omega) hc0
        have hp_cases : p = 4 ∨ p = 11 := by unfold q35 at hadj; omega
        rcases hp_cases with rfl | rfl <;> simp_all
      · rintro ⟨hc0, hc1, hc2⟩
        obtain ⟨p, hp, hadj, hSp⟩ := h0 30 (by omega) hc0
        have hp_cases : p = 31 ∨ p = 24 := by unfold q35 at hadj; omega
        rcases hp_cases with rfl | rfl <;> simp_all
      · rintro ⟨hc0, hc1, hc2⟩
        obtain ⟨p, hp, hadj, hSp⟩ := h0 35 (by omega) hc0
        have hp_cases : p = 34 ∨ p = 29 := by unfold q35 at hadj; omega
        rcases hp_cases with rfl | rfl <;> simp_all
    exact ⟨⟨hS, hwin16, h1, ⟨fun i h1 h2 => by omega, fun j h1 h2 => by omega⟩, hcor⟩, h0⟩
  · rintro ⟨⟨_, hwin16, h1, _, _⟩, h0⟩
    refine ⟨fun r hr t ht => ?_, fun pt => ?_⟩
    · have hwi : r * 4 + t < 16 := by omega
      have hcard := hwin16 (r * 4 + t) hwi
      change q3 ((6 + 0) * (6 + 0)) (S &&& q4 0 0 (r * 4 + t)) = 4 at hcard
      rw [q103 hwi] at hcard
      have hdr : (r * 4 + t) / 4 = r := by omega
      have hdt : (r * 4 + t) % 4 = t := by omega
      convert hcard using 2
      simp only [q17, q40, hdr, hdt]
    · by_cases hmem : pt ∈ q13 6 6 S
      · have hSq : S.testBit (pt.1.val * 6 + pt.2.val) = true := by
          simpa [q13] using hmem
        obtain ⟨p, hp, hadj, hSp⟩ := h1 _ (enc_lt pt) hSq
        refine ⟨decPt (h := 6) hw p hp, ?_, iff_of_true ?_ hmem⟩
        · rw [q91, q43 (h := 6) hw hp]; exact hadj
        · simp [q13, q43 (h := 6) hw hp, hSp]
      · have hSq : S.testBit (pt.1.val * 6 + pt.2.val) = false := by
          simpa [q13] using hmem
        obtain ⟨p, hp, hadj, hSp⟩ := h0 _ (enc_lt pt) hSq
        refine ⟨decPt (h := 6) hw p hp, ?_, iff_of_false ?_ hmem⟩
        · rw [q91, q43 (h := 6) hw hp]; exact hadj
        · simp [q13, q43 (h := 6) hw hp, hSp]

open Classical in
theorem card_validH2_six : Nat.card { s : Finset (Pt 6) // ValidH2 6 s } = q117 := by
  rw [natCard_subtype_eq_filter, count6Fast_eq_card]
  have hw : 0 < 6 := by omega
  refine card_bij (fun s _ => maskOfSet hw s) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have hlt : maskOfSet hw s < 2 ^ 36 := q127 hw s
    rw [← q69 hw s, validH2_six_iff_mask hlt] at hs
    simp only [mem_filter, mem_range]; exact ⟨hlt, hs⟩
  · intro s1 _ s2 _ heq
    have := congrArg (q13 6 6) heq
    rwa [q69, q69] at this
  · intro S hS
    simp only [mem_filter, mem_range] at hS
    refine ⟨q13 6 6 S, ?_, maskOfSet_setOfMask hw hS.1⟩
    rw [mem_filter]
    exact ⟨mem_univ _, (validH2_six_iff_mask hS.1).mpr hS.2⟩

/-! ### Case `7 ≤ n ≤ 16`: Partitioning by `(l, k)` and transpose symmetry -/

open Classical in
noncomputable def countKL (n l k : ℕ) : ℕ :=
  (univ.filter fun s : Finset (Pt n) =>
    q11 n s ∧ (q22 n s).card = l ∧ (q21 n s).card = k).card

private lemma q67 {n : ℕ} (s : Finset (Pt n)) :
    q8 (q31 n) (q8 (q31 n) s) = s := by
  ext p; simp [q8, q31, q47]

private lemma midRows_swap {n : ℕ} (s : Finset (Pt n)) :
    q21 n (q8 (q31 n) s) = q22 n s := by
  ext u
  simp only [q21, q22, q8, q31, mem_filter, mem_univ, true_and,
    mem_map_equiv, Equiv.coe_fn_symm_mk, q47]

private lemma midCols_swap {n : ℕ} (s : Finset (Pt n)) :
    q22 n (q8 (q31 n) s) = q21 n s := by
  ext v
  simp only [q21, q22, q8, q31, mem_filter, mem_univ, true_and,
    mem_map_equiv, Equiv.coe_fn_symm_mk, q47]

lemma countKL_symm (n l k : ℕ) : countKL n k l = countKL n l k := by
  classical
  unfold countKL
  refine card_bij (fun s _ => q8 (q31 n) s) ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs ⊢
    exact ⟨q80 hs.1, by rw [midCols_swap, hs.2.2], by rw [midRows_swap, hs.2.1]⟩
  · intro s1 _ s2 _ heq
    have := congrArg (q8 (q31 n)) heq
    rwa [q67, q67] at this
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    refine ⟨q8 (q31 n) s, ?_, q67 s⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨q80 hs.1, by rw [midCols_swap, hs.2.2], by rw [midRows_swap, hs.2.1]⟩

lemma validOnesCorners_sum_triangle {n : ℕ} (hn : 7 ≤ n) :
    (by classical exact (univ.filter (q11 n)).card) =
      ∑ p ∈ (range 9 ×ˢ range 9).filter (fun p => p.1 + p.2 ≤ 8), countKL n p.1 p.2 := by
  classical
  let tri := (range 9 ×ˢ range 9).filter (fun p : ℕ × ℕ => p.1 + p.2 ≤ 8)
  have hpart : univ.filter (q11 n) =
      tri.biUnion (fun p => univ.filter fun s : Finset (Pt n) =>
        q11 n s ∧ (q22 n s).card = p.1 ∧ (q21 n s).card = p.2) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, tri, mem_product, mem_range]
    refine ⟨fun hs => ?_, fun ⟨_, _, hs, _, _⟩ => hs⟩
    have hsum := active_sum_le_eight (by omega) hs.1
    exact ⟨((q22 n s).card, (q21 n s).card),
      ⟨⟨by omega, by omega⟩, by omega⟩, hs, rfl, rfl⟩
  rw [hpart, card_biUnion]
  · rfl
  · intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro s hs1 hs2
    simp only [mem_filter, mem_univ, true_and] at hs1 hs2
    exact hne (Prod.ext (hs1.2.1.symm.trans hs2.2.1) (hs1.2.2.symm.trans hs2.2.2))

private lemma sum_triangle_symm (f : ℕ → ℕ → ℕ) (hf : ∀ l k, f k l = f l k) :
    (∑ p ∈ (range 9 ×ˢ range 9).filter (fun p => p.1 + p.2 ≤ 8), f p.1 p.2) =
      1 * f 0 0 + 2 * f 0 1 + 2 * f 0 2 + 2 * f 0 3 + 2 * f 0 4 + 2 * f 0 5 + 2 * f 0 6 + 2 * f 0 7 + 2 * f 0 8 +
      1 * f 1 1 + 2 * f 1 2 + 2 * f 1 3 + 2 * f 1 4 + 2 * f 1 5 + 2 * f 1 6 + 2 * f 1 7 +
      1 * f 2 2 + 2 * f 2 3 + 2 * f 2 4 + 2 * f 2 5 + 2 * f 2 6 +
      1 * f 3 3 + 2 * f 3 4 + 2 * f 3 5 +
      1 * f 4 4 := by
  rw [sum_filter, sum_product]
  simp [sum_range_succ]
  have e01 := hf 0 1; have e02 := hf 0 2; have e03 := hf 0 3; have e04 := hf 0 4
  have e05 := hf 0 5; have e06 := hf 0 6; have e07 := hf 0 7; have e08 := hf 0 8
  have e12 := hf 1 2; have e13 := hf 1 3; have e14 := hf 1 4; have e15 := hf 1 5
  have e16 := hf 1 6; have e17 := hf 1 7
  have e23 := hf 2 3; have e24 := hf 2 4; have e25 := hf 2 5; have e26 := hf 2 6
  have e34 := hf 3 4; have e35 := hf 3 5
  omega

/-! ### Order embeddings ↔ subsets `powersetCard k univ` and `gapMask` fibers -/

private lemma q41 {m k : ℕ} (e1 e2 : Fin k ↪o Fin m)
    (heq : univ.map e1.toEmbedding = univ.map e2.toEmbedding) : e1 = e2 := by
  have hle_dir : ∀ (a b : Fin k ↪o Fin m),
      univ.map a.toEmbedding = univ.map b.toEmbedding → ∀ i : Fin k, b i ≤ a i := by
    intro a b hab i
    have hmem : a i ∈ univ.map b.toEmbedding := by rw [← hab]; exact mem_map_of_mem _ (mem_univ i)
    obtain ⟨j, _, hbj⟩ := mem_map.mp hmem
    change b j = a i at hbj
    have hij : i.val ≤ j.val := by
      have hmem_u : ∀ u : Fin (i.val + 1), a ⟨u.val, by omega⟩ ∈ univ.map b.toEmbedding := fun u => by
        rw [← hab]; exact mem_map_of_mem _ (mem_univ _)
      let vOf (u : Fin (i.val + 1)) : Fin k := Classical.choose (mem_map.mp (hmem_u u))
      have hv_eq (u : Fin (i.val + 1)) : b (vOf u) = a ⟨u.val, by omega⟩ :=
        (Classical.choose_spec (mem_map.mp (hmem_u u))).2
      let g : Fin (i.val + 1) → Fin (j.val + 1) := fun u =>
        ⟨(vOf u).val, by
          have hv_le : vOf u ≤ j := b.le_iff_le.mp (by
            rw [hv_eq u, hbj]
            exact a.le_iff_le.mpr (by simp [Fin.le_def]; omega))
          simp only [Fin.le_def] at hv_le; omega⟩
      have hinj : Function.Injective g := by
        intro u1 u2 hg
        have hv12 : vOf u1 = vOf u2 := Fin.ext (by simpa [g] using congrArg Fin.val hg)
        have ha12 : a ⟨u1.val, by omega⟩ = a ⟨u2.val, by omega⟩ := by
          rw [← hv_eq u1, hv12, hv_eq u2]
        have hu12 : (⟨u1.val, by omega⟩ : Fin k) = ⟨u2.val, by omega⟩ := a.injective ha12
        exact Fin.ext (by simpa using congrArg Fin.val hu12)
      have hcard := Fintype.card_le_of_injective g hinj
      simp only [Fintype.card_fin] at hcard; omega
    rw [← hbj]
    exact b.le_iff_le.mpr (Fin.le_def.mpr hij)
  exact DFunLike.ext e1 e2 fun i => le_antisymm (hle_dir e2 e1 heq.symm i) (hle_dir e1 e2 heq i)

private lemma q9 {m k : ℕ} (A : Finset (Fin m)) (hA : A.card = k) :
    univ.map (A.orderEmbOfFin hA).toEmbedding = A := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact orderEmbOfFin_mem A hA i
  · rw [card_map, card_univ, Fintype.card_fin, hA]

open Classical in
noncomputable def gapMask (m k : ℕ) (e : Fin k ↪o Fin m) : ℕ :=
  q12 1 (k + 1) (fun g => if hg : g < k + 1 then if 0 < q34 m k e ⟨g, hg⟩ then 1 else 0 else 0)

lemma gapMask_lt (m k : ℕ) (e : Fin k ↪o Fin m) : gapMask m k e < 2 ^ (k + 1) := by
  have h := q116 (W := 1) (M := k + 1)
    (f := fun g => by classical exact if hg : g < k + 1 then if 0 < q34 m k e ⟨g, hg⟩ then 1 else 0 else 0)
    (fun g _ => by split_ifs <;> omega)
  rwa [one_mul] at h

lemma q96 (m k : ℕ) (e : Fin k ↪o Fin m) (g : Fin (k + 1)) :
    (gapMask m k e).testBit g.val = decide (0 < q34 m k e g) := by
  classical
  have hex := q39 (W := 1) (M := k + 1)
    (f := fun u => if hu : u < k + 1 then if 0 < q34 m k e ⟨u, hu⟩ then 1 else 0 else 0)
    (fun u _ => by split_ifs <;> omega) g.isLt
  change ((gapMask m k e >>> (1 * g.val)) &&& (2 ^ 1 - 1)) = _ at hex
  rw [one_mul, show 2 ^ 1 - 1 = 1 from rfl, dif_pos g.isLt] at hex
  rw [← q58, hex]
  by_cases hp : 0 < q34 m k e g
  · rw [if_pos hp, decide_eq_true hp]; rfl
  · rw [if_neg hp, decide_eq_false hp]; rfl

lemma bitCard_eq_fin_filter (r x : ℕ) :
    (univ.filter fun i : Fin r => x.testBit i.val = true).card = q3 r x := by
  unfold q3
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi; exact mem_filter.mpr ⟨mem_range.mpr i.isLt, hi⟩
  · intro i1 _ i2 _ h; exact Fin.ext h
  · intro u hu; simp only [mem_filter, mem_range] at hu
    exact ⟨⟨u, hu.1⟩, mem_filter.mpr ⟨mem_univ _, hu.2⟩, rfl⟩

lemma card_sets_with_gapMask {m k rg : ℕ} (hkm : k ≤ m) (hrg : rg < 2 ^ (k + 1)) :
    (by classical exact ((powersetCard k (univ : Finset (Fin m))).filter fun A =>
      if hA : A.card = k then gapMask m k (A.orderEmbOfFin hA) = rg else False).card) =
    q5 m k (q3 (k + 1) rg) := by
  classical
  let F := (powersetCard k (univ : Finset (Fin m))).filter fun A =>
    if hA : A.card = k then gapMask m k (A.orderEmbOfFin hA) = rg else False
  let V := { g : Fin (k + 1) → ℕ // (∑ i, g i = m - k) ∧ ∀ i, decide (0 < g i) = rg.testBit i.val }
  have hcard_F : F.card = Nat.card { A : Finset (Fin m) // A ∈ F } := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hequiv : { A : Finset (Fin m) // A ∈ F } ≃ V :=
    { toFun := fun ⟨A, hAF⟩ => by
        have hmem := mem_filter.mp hAF
        have hA : A.card = k := (mem_powersetCard.mp hmem.1).2
        have hgm : gapMask m k (A.orderEmbOfFin hA) = rg := by simpa [dif_pos hA] using hmem.2
        refine ⟨q34 m k (A.orderEmbOfFin hA), seamGap_sum _, fun i => ?_⟩
        rw [← q96, hgm]
      invFun := fun ⟨g, hg_sum, hg_pos⟩ => by
        let e := q122 hkm g hg_sum
        let A := univ.map e.toEmbedding
        have hA : A.card = k := by simp [A]
        refine ⟨A, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA⟩, ?_⟩⟩
        rw [dif_pos hA]
        have he_eq : A.orderEmbOfFin hA = e :=
          q41 _ _ (q9 A hA)
        rw [he_eq]
        apply Nat.eq_of_testBit_eq; intro u
        by_cases hu : u < k + 1
        · rw [q96 m k e ⟨u, hu⟩, seamGap_embOfGaps hkm g hg_sum]
          exact hg_pos ⟨u, hu⟩
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (gapMask_lt m k e) (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hu))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hrg (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hu)))]
      left_inv := fun ⟨A, hAF⟩ => by
        have hA : A.card = k := (mem_powersetCard.mp (mem_filter.mp hAF).1).2
        ext x; dsimp only
        rw [embOfGaps_seamGap hkm (A.orderEmbOfFin hA), q9 A hA]
      right_inv := fun ⟨g, hg_sum, _⟩ => by
        ext i; dsimp only
        let e := q122 hkm g hg_sum
        let A := univ.map e.toEmbedding
        have hA : A.card = k := by simp [A]
        have he_eq : A.orderEmbOfFin hA = e :=
          q41 _ _ (q9 A hA)
        change q34 m k (A.orderEmbOfFin hA) i = g i
        rw [he_eq, seamGap_embOfGaps hkm g hg_sum] }
  change F.card = _
  rw [hcard_F, Nat.card_congr hequiv, posVec_card, waysExpand_eq_formula hkm, bitCard_eq_fin_filter]

/-! ### Lifting skeletons `(S, A_r, A_c)` to `n × n` boards (`7 ≤ n`) -/

def q24 {n l k : ℕ} (hn : 6 ≤ n) (er : Fin k ↪o Fin (n - 6)) (ec : Fin l ↪o Fin (n - 6))
    (S : ℕ) : Finset (Pt n) :=
  (q13 (6 + k) (6 + l) S).map
    ((q14 n k hn er).toEmbedding.prodMap (q14 n l hn ec).toEmbedding)

@[simp] private lemma prodMap_liftEmb_apply {n l k : ℕ} (hn : 6 ≤ n)
    (er : Fin k ↪o Fin (n - 6)) (ec : Fin l ↪o Fin (n - 6))
    (p : Fin (6 + k) × Fin (6 + l)) :
    ((q14 n k hn er).toEmbedding.prodMap (q14 n l hn ec).toEmbedding) p =
      (q14 n k hn er p.1, q14 n l hn ec p.2) := rfl

@[simp] private lemma liftEmb_val {n k : ℕ} (hn : 6 ≤ n)
    (e : Fin k ↪o Fin (n - 6)) (x : Fin (6 + k)) :
    (q14 n k hn e x).val = q10 n k e x.val := rfl

@[simp] private lemma liftEmb_toEmb_val {n k : ℕ} (hn : 6 ≤ n)
    (e : Fin k ↪o Fin (n - 6)) (x : Fin (6 + k)) :
    (q14 n k hn e).toEmbedding x = q14 n k hn e x := rfl

private lemma q104 {n k r : ℕ} (hn : 7 ≤ n) (hr : r ≤ 3)
    (e : Fin k ↪o Fin (n - 6)) (x : Fin (6 + k)) :
    (r ≤ q10 n k e x.val ∧ q10 n k e x.val < r + (n - 3)) ↔
      (r ≤ x.val ∧ x.val < r + 3 + k) := by
  have hx := x.isLt
  unfold q10
  split_ifs with h1 h2
  · omega
  · have := (e ⟨x.val - 3, by omega⟩).isLt; omega
  · omega

private lemma seamAdj_imp_gridAdj {l k rg cg q p : ℕ} (h : SeamAdj l k rg cg q p) :
    q35 (6 + l) q p := by
  unfold SeamAdj at h; unfold q35
  rcases h with ⟨h1, ⟨h2, _⟩ | ⟨h2, _⟩⟩ | ⟨h1, ⟨h2, _⟩ | ⟨h2, _⟩⟩
  · exact Or.inl ⟨h1, Or.inl h2⟩
  · exact Or.inl ⟨h1, Or.inr h2⟩
  · exact Or.inr ⟨h1, Or.inl h2⟩
  · exact Or.inr ⟨h1, Or.inr h2⟩

private lemma liftPt_adj_iff {n l k : ℕ} (hn : 6 ≤ n)
    (er : Fin k ↪o Fin (n - 6)) (ec : Fin l ↪o Fin (n - 6))
    (p1 p2 : Fin (6 + k) × Fin (6 + l)) :
    Adj (q14 n k hn er p1.1, q14 n l hn ec p1.2)
        (q14 n k hn er p2.1, q14 n l hn ec p2.2) ↔
      SeamAdj l k (gapMask (n - 6) k er) (gapMask (n - 6) l ec)
        (p1.1.val * (6 + l) + p1.2.val) (p2.1.val * (6 + l) + p2.2.val) := by
  have hw : 0 < 6 + l := by omega
  have hd1 : (p1.1.val * (6 + l) + p1.2.val) / (6 + l) = p1.1.val :=
    congrArg (fun x => x.1.val) (q71 hw p1)
  have hm1 : (p1.1.val * (6 + l) + p1.2.val) % (6 + l) = p1.2.val :=
    congrArg (fun x => x.2.val) (q71 hw p1)
  have hd2 : (p2.1.val * (6 + l) + p2.2.val) / (6 + l) = p2.1.val :=
    congrArg (fun x => x.1.val) (q71 hw p2)
  have hm2 : (p2.1.val * (6 + l) + p2.2.val) % (6 + l) = p2.2.val :=
    congrArg (fun x => x.2.val) (q71 hw p2)
  unfold Adj SeamAdj
  dsimp only [q14, OrderEmbedding.coe_ofStrictMono]
  rw [hd1, hm1, hd2, hm2, (q82 hn er).injective.eq_iff,
    (q82 hn ec).injective.eq_iff,
    q63 hn ec p1.2 p2.2, q63 hn ec p2.2 p1.2,
    q63 hn er p1.1 p2.1, q63 hn er p2.1 p1.1]
  have hseam {m r : ℕ} (e : Fin r ↪o Fin m) (u : ℕ) :
      (∀ g : Fin (r + 1), u = 2 + g.val → q34 m r e g = 0) ↔
        (2 ≤ u → u < 3 + r → (gapMask m r e).testBit (u - 2) = false) := by
    constructor
    · intro hg hge hlt
      let g : Fin (r + 1) := ⟨u - 2, by omega⟩
      have h0 := hg g (by simp [g]; omega)
      have htb := q96 m r e g
      simpa [g, h0] using htb
    · intro htb g hgu
      have h1 := htb (by omega) (by have := g.isLt; omega)
      have hsub : u - 2 = g.val := by omega
      rw [hsub, q96 m r e g] at h1
      simpa using h1
  rw [hseam ec p1.2.val, hseam ec p2.2.val, hseam er p1.1.val, hseam er p2.1.val,
    Fin.ext_iff, Fin.ext_iff]

lemma liftBoard_valid_iff {n l k S : ℕ} (hn : 7 ≤ n) (hS : S < 2 ^ ((6 + k) * (6 + l)))
    (er : Fin k ↪o Fin (n - 6)) (ec : Fin l ↪o Fin (n - 6)) :
    (q11 n (q24 (by omega) er ec S) ∧
      q21 n (q24 (by omega) er ec S) = univ.map er.toEmbedding ∧
      q22 n (q24 (by omega) er ec S) = univ.map ec.toEmbedding) ↔
      q90 l k false S ∧ q48 l k S (gapMask (n - 6) k er) (gapMask (n - 6) l ec) := by
  have hn6 : 6 ≤ n := by omega
  have hw : 0 < 6 + l := by omega
  let embP : Fin (6 + k) × Fin (6 + l) ↪ Pt n :=
    (q14 n k hn6 er).toEmbedding.prodMap (q14 n l hn6 ec).toEmbedding
  have hborderR (t : ℕ) (ht : t < 3) :
      q14 n k hn6 er ⟨t, by omega⟩ = ⟨t, by omega⟩ := by
    ext; simp [q14, q84, q10, ht]
  have hborderR_hi (t : ℕ) (ht : t < 3) :
      q14 n k hn6 er ⟨3 + k + t, by omega⟩ = ⟨n - 3 + t, by omega⟩ := by
    ext; simp only [q14, OrderEmbedding.coe_ofStrictMono, q84, q10]
    rw [dif_neg (by omega), dif_neg (by omega)]; omega
  have hborderC (t : ℕ) (ht : t < 3) :
      q14 n l hn6 ec ⟨t, by omega⟩ = ⟨t, by omega⟩ := by
    ext; simp [q14, q84, q10, ht]
  have hborderC_hi (t : ℕ) (ht : t < 3) :
      q14 n l hn6 ec ⟨3 + l + t, by omega⟩ = ⟨n - 3 + t, by omega⟩ := by
    ext; simp only [q14, OrderEmbedding.coe_ofStrictMono, q84, q10]
    rw [dif_neg (by omega), dif_neg (by omega)]; omega
  have hmem_border (a : ℕ) (ha : a < 6 + k) (b : ℕ) (hb : b < 6 + l) :
      embP (⟨a, ha⟩, ⟨b, hb⟩) ∈ q24 hn6 er ec S ↔ S.testBit (a * (6 + l) + b) = true := by
    simp [q24, embP, q13]
  -- Equivalence of the 5 clauses:
  have hwin_iff : (∀ r ≤ 3, ∀ t ≤ 3, (q17 n r t ∩ q24 hn6 er ec S).card = 4) ↔
      (∀ wi < 16, q3 ((6 + k) * (6 + l)) (S &&& q4 l k wi) = 4) := by
    have hcard_rt (r t : ℕ) (hr : r ≤ 3) (ht : t ≤ 3) :
        (q17 n r t ∩ q24 hn6 er ec S).card =
          q3 ((6 + k) * (6 + l)) (S &&& q4 l k (r * 4 + t)) := by
      have hwi : r * 4 + t < 16 := by omega
      rw [q103 hwi]
      have hmap : q17 n r t ∩ q24 hn6 er ec S =
          ((univ.filter fun p : Fin (6 + k) × Fin (6 + l) =>
              q40 k l (r * 4 + t) p.1.val p.2.val) ∩
            q13 (6 + k) (6 + l) S).map embP := by
        ext pt
        simp only [q24, mem_inter, mem_map, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hpt_w, p0, hp0_S, rfl⟩
          refine ⟨p0, ⟨?_, hp0_S⟩, rfl⟩
          simp only [q17, mem_filter, mem_univ, true_and, prodMap_liftEmb_apply, liftEmb_val] at hpt_w
          have hrw1 := q104 hn hr er p0.1
          have hrw2 := q104 hn ht ec p0.2
          have hdr : (r * 4 + t) / 4 = r := by omega
          have hdt : (r * 4 + t) % 4 = t := by omega
          simp only [q40, hdr, hdt]; omega
        · rintro ⟨p0, ⟨hp0_w, hp0_S⟩, rfl⟩
          refine ⟨?_, p0, hp0_S, rfl⟩
          dsimp only [embP]
          simp only [q17, mem_filter, mem_univ, true_and, prodMap_liftEmb_apply, liftEmb_val]
          have hrw1 := q104 hn hr er p0.1
          have hrw2 := q104 hn ht ec p0.2
          have hdr : (r * 4 + t) / 4 = r := by omega
          have hdt : (r * 4 + t) % 4 = t := by omega
          simp only [q40, hdr, hdt] at hp0_w; omega
      rw [hmap, card_map]
    constructor
    · intro hw16 wi hwi
      have := hcard_rt (wi / 4) (wi % 4) (by omega) (by omega)
      rw [show wi / 4 * 4 + wi % 4 = wi by omega] at this
      exact this.symm.trans (hw16 (wi / 4) (by omega) (wi % 4) (by omega))
    · intro hw16 r hr t ht
      rw [hcard_rt r t hr ht]
      exact hw16 (r * 4 + t) (by omega)
  have hmidR_iff : (q21 n (q24 hn6 er ec S) = univ.map er.toEmbedding) ↔
      (∀ i, 3 ≤ i → i < 3 + k → ∃ j < 6 + l, S.testBit (i * (6 + l) + j) = true) := by
    have hsub : q21 n (q24 hn6 er ec S) ⊆ univ.map er.toEmbedding := by
      intro u hu
      have hu_lt := u.isLt
      simp only [q21, mem_filter, mem_univ, true_and] at hu
      obtain ⟨j', hj'⟩ := hu
      obtain ⟨p0, _, hp0_eq⟩ := mem_map.mp hj'
      have h1 : q10 n k er p0.1.val = 3 + u.val := by
        have := congrArg (fun x => x.1.val) hp0_eq
        simpa [prodMap_liftEmb_apply, liftEmb_val] using this
      have hp01 := p0.1.isLt
      unfold q10 at h1
      split_ifs at h1 with hlt1 hlt2
      · omega
      · exact mem_map.mpr ⟨⟨p0.1.val - 3, by omega⟩, mem_univ _, Fin.ext (by change (er _).val = u.val; omega)⟩
      · omega
    constructor
    · intro heq i hi1 hi2
      have hmem : er ⟨i - 3, by omega⟩ ∈ q21 n (q24 hn6 er ec S) := by
        rw [heq]; exact mem_map_of_mem _ (mem_univ _)
      simp only [q21, mem_filter, mem_univ, true_and] at hmem
      obtain ⟨j', hj'⟩ := hmem
      obtain ⟨p0, hSp0, hp0_eq⟩ := mem_map.mp hj'
      simp only [q13, mem_filter, mem_univ, true_and] at hSp0
      have h1 : q14 n k hn6 er p0.1 = q14 n k hn6 er ⟨i, by omega⟩ := by
        ext; rw [liftEmb_val, liftEmb_val]; dsimp only
        have hl1 : q10 n k er p0.1.val = 3 + (er ⟨i - 3, by omega⟩).val := by
          have := congrArg (fun x => x.1.val) hp0_eq
          simpa [prodMap_liftEmb_apply, liftEmb_val] using this
        rw [hl1]; unfold q10; rw [dif_neg (by omega), dif_pos (by omega)]
      have hp01_eq : p0.1.val = i := congrArg Fin.val ((q14 n k hn6 er).injective h1)
      exact ⟨p0.2.val, p0.2.isLt, by rwa [← hp01_eq]⟩
    · intro hall
      apply Subset.antisymm hsub
      intro u hu
      obtain ⟨v, _, rfl⟩ := mem_map.mp hu
      obtain ⟨j, hj, hSj⟩ := hall (3 + v.val) (by omega) (by omega)
      simp only [q21, mem_filter, mem_univ, true_and]
      refine ⟨q14 n l hn6 ec ⟨j, hj⟩, mem_map.mpr ⟨(⟨3 + v.val, by omega⟩, ⟨j, hj⟩), ?_, ?_⟩⟩
      · simp [q13, hSj]
      · rw [prodMap_liftEmb_apply]
        refine Prod.ext (Fin.ext ?_) rfl
        rw [liftEmb_val]; dsimp only
        unfold q10
        rw [dif_neg (by omega), dif_pos (by omega)]
        exact congrArg (fun z => 3 + (er z).val) (Fin.ext (by dsimp; omega))
  have hmidC_iff : (q22 n (q24 hn6 er ec S) = univ.map ec.toEmbedding) ↔
      (∀ j, 3 ≤ j → j < 3 + l → ∃ i < 6 + k, S.testBit (i * (6 + l) + j) = true) := by
    have hsub : q22 n (q24 hn6 er ec S) ⊆ univ.map ec.toEmbedding := by
      intro u hu
      have hu_lt := u.isLt
      simp only [q22, mem_filter, mem_univ, true_and] at hu
      obtain ⟨i', hi'⟩ := hu
      obtain ⟨p0, _, hp0_eq⟩ := mem_map.mp hi'
      have h1 : q10 n l ec p0.2.val = 3 + u.val := by
        have := congrArg (fun x => x.2.val) hp0_eq
        simpa [prodMap_liftEmb_apply, liftEmb_val] using this
      have hp02 := p0.2.isLt
      unfold q10 at h1
      split_ifs at h1 with hlt1 hlt2
      · omega
      · exact mem_map.mpr ⟨⟨p0.2.val - 3, by omega⟩, mem_univ _, Fin.ext (by change (ec _).val = u.val; omega)⟩
      · omega
    constructor
    · intro heq j hj1 hj2
      have hmem : ec ⟨j - 3, by omega⟩ ∈ q22 n (q24 hn6 er ec S) := by
        rw [heq]; exact mem_map_of_mem _ (mem_univ _)
      simp only [q22, mem_filter, mem_univ, true_and] at hmem
      obtain ⟨i', hi'⟩ := hmem
      obtain ⟨p0, hSp0, hp0_eq⟩ := mem_map.mp hi'
      simp only [q13, mem_filter, mem_univ, true_and] at hSp0
      have h1 : q14 n l hn6 ec p0.2 = q14 n l hn6 ec ⟨j, by omega⟩ := by
        ext; rw [liftEmb_val, liftEmb_val]; dsimp only
        have hl1 : q10 n l ec p0.2.val = 3 + (ec ⟨j - 3, by omega⟩).val := by
          have := congrArg (fun x => x.2.val) hp0_eq
          simpa [prodMap_liftEmb_apply, liftEmb_val] using this
        rw [hl1]; unfold q10; rw [dif_neg (by omega), dif_pos (by omega)]
      have hp02_eq : p0.2.val = j := congrArg Fin.val ((q14 n l hn6 ec).injective h1)
      exact ⟨p0.1.val, p0.1.isLt, by rwa [← hp02_eq]⟩
    · intro hall
      apply Subset.antisymm hsub
      intro u hu
      obtain ⟨v, _, rfl⟩ := mem_map.mp hu
      obtain ⟨i, hi, hSi⟩ := hall (3 + v.val) (by omega) (by omega)
      simp only [q22, mem_filter, mem_univ, true_and]
      refine ⟨q14 n k hn6 er ⟨i, hi⟩, mem_map.mpr ⟨(⟨i, hi⟩, ⟨3 + v.val, by omega⟩), ?_, ?_⟩⟩
      · simp [q13, hSi]
      · rw [prodMap_liftEmb_apply]
        refine Prod.ext rfl (Fin.ext ?_)
        rw [liftEmb_val]; dsimp only
        unfold q10
        rw [dif_neg (by omega), dif_pos (by omega)]
        exact congrArg (fun z => 3 + (ec z).val) (Fin.ext (by dsimp; omega))
  have h1_iff : (∀ p ∈ q24 hn6 er ec S, ∃ q ∈ q24 hn6 er ec S, Adj p q) ↔
      q48 l k S (gapMask (n - 6) k er) (gapMask (n - 6) l ec) := by
    constructor
    · intro h1 q hq hSq
      let p1 := decPt hw q hq
      have hp1_mem : embP p1 ∈ q24 hn6 er ec S :=
        mem_map_of_mem _ (by simp [q13, p1, q43 hw hq, hSq])
      obtain ⟨pt2, hpt2_mem, hadj⟩ := h1 _ hp1_mem
      obtain ⟨p2, hp2_S, rfl⟩ := mem_map.mp hpt2_mem
      simp only [q13, mem_filter, mem_univ, true_and] at hp2_S
      refine ⟨p2.1.val * (6 + l) + p2.2.val, enc_lt p2, hp2_S, ?_⟩
      have hsadj := (liftPt_adj_iff hn6 er ec p1 p2).mp hadj
      rwa [q43 hw hq] at hsadj
    · intro hok pt1 hpt1
      obtain ⟨p1, hp1_S, rfl⟩ := mem_map.mp hpt1
      simp only [q13, mem_filter, mem_univ, true_and] at hp1_S
      obtain ⟨q2, hq2, hSq2, hsadj⟩ := hok _ (enc_lt p1) hp1_S
      let p2 := decPt hw q2 hq2
      refine ⟨embP p2, mem_map_of_mem _ ?_, ?_⟩
      · simp [q13, p2, q43 hw hq2, hSq2]
      · apply (liftPt_adj_iff hn6 er ec p1 p2).mpr
        rwa [q43 hw hq2]
  have hcor_iff : (∀ p : Pt n, q99 n p → p ∉ q24 hn6 er ec S →
        ∃ q : Pt n, Adj p q ∧ q ∉ q24 hn6 er ec S) ↔
      (¬(S.testBit 0 = false ∧ S.testBit 1 = true ∧ S.testBit (6 + l) = true) ∧
       ¬(S.testBit ((6 + l) - 1) = false ∧ S.testBit ((6 + l) - 2) = true ∧ S.testBit (2 * (6 + l) - 1) = true) ∧
       ¬(S.testBit (((6 + k) - 1) * (6 + l)) = false ∧ S.testBit (((6 + k) - 1) * (6 + l) + 1) = true ∧ S.testBit (((6 + k) - 2) * (6 + l)) = true) ∧
       ¬(S.testBit ((6 + k) * (6 + l) - 1) = false ∧ S.testBit ((6 + k) * (6 + l) - 2) = true ∧ S.testBit (((6 + k) - 1) * (6 + l) - 1) = true)) := by
    have hb (a : ℕ) (ha : a < 6 + k) (b : ℕ) (hb : b < 6 + l)
        (a' : ℕ) (ha' : a' < n) (b' : ℕ) (hb' : b' < n)
        (hr_eq : q14 n k hn6 er ⟨a, ha⟩ = ⟨a', ha'⟩)
        (hc_eq : q14 n l hn6 ec ⟨b, hb⟩ = ⟨b', hb'⟩) :
        ((⟨a', ha'⟩, ⟨b', hb'⟩) : Pt n) ∈ q24 hn6 er ec S ↔
          S.testBit (a * (6 + l) + b) = true := by
      have hpt : ((⟨a', ha'⟩, ⟨b', hb'⟩) : Pt n) = embP (⟨a, ha⟩, ⟨b, hb⟩) := by
        ext <;> [exact congrArg Fin.val hr_eq.symm; exact congrArg Fin.val hc_eq.symm]
      rw [hpt]; exact hmem_border a ha b hb
    have c00 := hb 0 (by omega) 0 (by omega) 0 (by omega) 0 (by omega) (hborderR 0 (by omega)) (hborderC 0 (by omega))
    have c01 := hb 0 (by omega) 1 (by omega) 0 (by omega) 1 (by omega) (hborderR 0 (by omega)) (hborderC 1 (by omega))
    have c10 := hb 1 (by omega) 0 (by omega) 1 (by omega) 0 (by omega) (hborderR 1 (by omega)) (hborderC 0 (by omega))
    have c0w := hb 0 (by omega) (5 + l) (by omega) 0 (by omega) (n - 1) (by omega)
      (hborderR 0 (by omega)) (by simpa [show 3 + l + 2 = 5 + l by omega, show n - 3 + 2 = n - 1 by omega] using hborderC_hi 2 (by omega))
    have c0w1 := hb 0 (by omega) (4 + l) (by omega) 0 (by omega) (n - 2) (by omega)
      (hborderR 0 (by omega)) (by simpa [show 3 + l + 1 = 4 + l by omega, show n - 3 + 1 = n - 2 by omega] using hborderC_hi 1 (by omega))
    have c1w := hb 1 (by omega) (5 + l) (by omega) 1 (by omega) (n - 1) (by omega)
      (hborderR 1 (by omega)) (by simpa [show 3 + l + 2 = 5 + l by omega, show n - 3 + 2 = n - 1 by omega] using hborderC_hi 2 (by omega))
    have ch0 := hb (5 + k) (by omega) 0 (by omega) (n - 1) (by omega) 0 (by omega)
      (by simpa [show 3 + k + 2 = 5 + k by omega, show n - 3 + 2 = n - 1 by omega] using hborderR_hi 2 (by omega)) (hborderC 0 (by omega))
    have ch1 := hb (5 + k) (by omega) 1 (by omega) (n - 1) (by omega) 1 (by omega)
      (by simpa [show 3 + k + 2 = 5 + k by omega, show n - 3 + 2 = n - 1 by omega] using hborderR_hi 2 (by omega)) (hborderC 1 (by omega))
    have ch10 := hb (4 + k) (by omega) 0 (by omega) (n - 2) (by omega) 0 (by omega)
      (by simpa [show 3 + k + 1 = 4 + k by omega, show n - 3 + 1 = n - 2 by omega] using hborderR_hi 1 (by omega)) (hborderC 0 (by omega))
    have chw := hb (5 + k) (by omega) (5 + l) (by omega) (n - 1) (by omega) (n - 1) (by omega)
      (by simpa [show 3 + k + 2 = 5 + k by omega, show n - 3 + 2 = n - 1 by omega] using hborderR_hi 2 (by omega))
      (by simpa [show 3 + l + 2 = 5 + l by omega, show n - 3 + 2 = n - 1 by omega] using hborderC_hi 2 (by omega))
    have chw1 := hb (5 + k) (by omega) (4 + l) (by omega) (n - 1) (by omega) (n - 2) (by omega)
      (by simpa [show 3 + k + 2 = 5 + k by omega, show n - 3 + 2 = n - 1 by omega] using hborderR_hi 2 (by omega))
      (by simpa [show 3 + l + 1 = 4 + l by omega, show n - 3 + 1 = n - 2 by omega] using hborderC_hi 1 (by omega))
    have ch1w := hb (4 + k) (by omega) (5 + l) (by omega) (n - 2) (by omega) (n - 1) (by omega)
      (by simpa [show 3 + k + 1 = 4 + k by omega, show n - 3 + 1 = n - 2 by omega] using hborderR_hi 1 (by omega))
      (by simpa [show 3 + l + 2 = 5 + l by omega, show n - 3 + 2 = n - 1 by omega] using hborderC_hi 2 (by omega))
    have idx1 : ((6 + k) - 1) * (6 + l) + ((6 + l) - 1) = (6 + k) * (6 + l) - 1 := by
      have : (6 + k) * (6 + l) = ((5 + k) * (6 + l) + (5 + l)) + 1 := by ring
      rw [show (6 + k) - 1 = 5 + k by omega, show (6 + l) - 1 = 5 + l by omega]; omega
    have idx2 : ((6 + k) - 1) * (6 + l) + ((6 + l) - 2) = (6 + k) * (6 + l) - 2 := by
      have : (6 + k) * (6 + l) = ((5 + k) * (6 + l) + (4 + l)) + 2 := by ring
      rw [show (6 + k) - 1 = 5 + k by omega, show (6 + l) - 2 = 4 + l by omega]; omega
    have idx3 : ((6 + k) - 2) * (6 + l) + ((6 + l) - 1) = ((6 + k) - 1) * (6 + l) - 1 := by
      have : (5 + k) * (6 + l) = ((4 + k) * (6 + l) + (5 + l)) + 1 := by ring
      rw [show (6 + k) - 1 = 5 + k by omega, show (6 + k) - 2 = 4 + k by omega,
        show (6 + l) - 1 = 5 + l by omega]; omega
    simp only [zero_mul, zero_add, one_mul, add_zero,
      show 5 + l = (6 + l) - 1 by omega,
      show 4 + l = (6 + l) - 2 by omega,
      show (6 + l) + ((6 + l) - 1) = 2 * (6 + l) - 1 by omega,
      show 5 + k = (6 + k) - 1 by omega,
      show 4 + k = (6 + k) - 2 by omega,
      idx1, idx2, idx3]
      at c00 c01 c10 c0w c0w1 c1w ch0 ch1 ch10 chw chw1 ch1w
    constructor
    · intro hcor
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨q, hadj, hqn⟩ := hcor (⟨0, by omega⟩, ⟨0, by omega⟩) ⟨Or.inl rfl, Or.inl rfl⟩ (by rw [c00, h0]; simp)
        have hq_cases : q = (⟨0, by omega⟩, ⟨1, by omega⟩) ∨ q = (⟨1, by omega⟩, ⟨0, by omega⟩) := by
          have := q.1.isLt; have := q.2.isLt; simp only [Adj, Prod.ext_iff, Fin.ext_iff] at hadj ⊢; omega
        rcases hq_cases with rfl | rfl
        · exact hqn (c01.mpr h1)
        · exact hqn (c10.mpr h2)
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨q, hadj, hqn⟩ := hcor (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ⟨Or.inl rfl, Or.inr rfl⟩ (by rw [c0w, h0]; simp)
        have hq_cases : q = (⟨0, by omega⟩, ⟨n - 2, by omega⟩) ∨ q = (⟨1, by omega⟩, ⟨n - 1, by omega⟩) := by
          have := q.1.isLt; have := q.2.isLt; simp only [Adj, Prod.ext_iff, Fin.ext_iff] at hadj ⊢; omega
        rcases hq_cases with rfl | rfl
        · exact hqn (c0w1.mpr h1)
        · exact hqn (c1w.mpr h2)
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨q, hadj, hqn⟩ := hcor (⟨n - 1, by omega⟩, ⟨0, by omega⟩) ⟨Or.inr rfl, Or.inl rfl⟩ (by rw [ch0, h0]; simp)
        have hq_cases : q = (⟨n - 1, by omega⟩, ⟨1, by omega⟩) ∨ q = (⟨n - 2, by omega⟩, ⟨0, by omega⟩) := by
          have := q.1.isLt; have := q.2.isLt; simp only [Adj, Prod.ext_iff, Fin.ext_iff] at hadj ⊢; omega
        rcases hq_cases with rfl | rfl
        · exact hqn (ch1.mpr h1)
        · exact hqn (ch10.mpr h2)
      · rintro ⟨h0, h1, h2⟩
        obtain ⟨q, hadj, hqn⟩ := hcor (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) ⟨Or.inr rfl, Or.inr rfl⟩ (by rw [chw, h0]; simp)
        have hq_cases : q = (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) ∨ q = (⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩) := by
          have := q.1.isLt; have := q.2.isLt; simp only [Adj, Prod.ext_iff, Fin.ext_iff] at hadj ⊢; omega
        rcases hq_cases with rfl | rfl
        · exact hqn (chw1.mpr h1)
        · exact hqn (ch1w.mpr h2)
    · rintro ⟨hc0, hc1, hc2, hc3⟩ p hp_cor hpn
      rcases hp_cor with ⟨hr0 | hr1, hc0' | hc1'⟩
      · have hp_eq : p = (⟨0, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext hr0) (Fin.ext hc0')
        rw [hp_eq] at hpn ⊢
        have h0 : S.testBit 0 = false := by simpa [c00] using hpn
        by_cases h1 : S.testBit 1 = true
        · have h2 : S.testBit (6 + l) = false := by
            cases hb2 : S.testBit (6 + l) <;> [rfl; exact absurd ⟨h0, h1, hb2⟩ hc0]
          exact ⟨(⟨1, by omega⟩, ⟨0, by omega⟩), Or.inr ⟨rfl, Or.inl rfl⟩, by rw [c10, h2]; simp⟩
        · exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Or.inl ⟨rfl, Or.inl rfl⟩, by rw [c01]; simpa using h1⟩
      · have hp_eq : p = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := Prod.ext (Fin.ext hr0) (Fin.ext hc1')
        rw [hp_eq] at hpn ⊢
        have h0 : S.testBit ((6 + l) - 1) = false := by simpa [c0w] using hpn
        by_cases h1 : S.testBit ((6 + l) - 2) = true
        · have h2 : S.testBit (2 * (6 + l) - 1) = false := by
            cases hb2 : S.testBit (2 * (6 + l) - 1) <;> [rfl; exact absurd ⟨h0, h1, hb2⟩ hc1]
          exact ⟨(⟨1, by omega⟩, ⟨n - 1, by omega⟩), Or.inr ⟨rfl, Or.inl rfl⟩, by rw [c1w, h2]; simp⟩
        · exact ⟨(⟨0, by omega⟩, ⟨n - 2, by omega⟩), Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, by rw [c0w1]; simpa using h1⟩
      · have hp_eq : p = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext hr1) (Fin.ext hc0')
        rw [hp_eq] at hpn ⊢
        have h0 : S.testBit (((6 + k) - 1) * (6 + l)) = false := by simpa [ch0] using hpn
        by_cases h1 : S.testBit (((6 + k) - 1) * (6 + l) + 1) = true
        · have h2 : S.testBit (((6 + k) - 2) * (6 + l)) = false := by
            cases hb2 : S.testBit (((6 + k) - 2) * (6 + l)) <;> [rfl; exact absurd ⟨h0, h1, hb2⟩ hc2]
          exact ⟨(⟨n - 2, by omega⟩, ⟨0, by omega⟩), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, by rw [ch10, h2]; simp⟩
        · exact ⟨(⟨n - 1, by omega⟩, ⟨1, by omega⟩), Or.inl ⟨rfl, Or.inl rfl⟩, by rw [ch1]; simpa using h1⟩
      · have hp_eq : p = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := Prod.ext (Fin.ext hr1) (Fin.ext hc1')
        rw [hp_eq] at hpn ⊢
        have h0 : S.testBit ((6 + k) * (6 + l) - 1) = false := by simpa [chw] using hpn
        by_cases h1 : S.testBit ((6 + k) * (6 + l) - 2) = true
        · have h2 : S.testBit (((6 + k) - 1) * (6 + l) - 1) = false := by
            cases hb2 : S.testBit (((6 + k) - 1) * (6 + l) - 1) <;> [rfl; exact absurd ⟨h0, h1, hb2⟩ hc3]
          exact ⟨(⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩), Or.inr ⟨rfl, Or.inr (by dsimp; omega)⟩, by rw [ch1w, h2]; simp⟩
        · exact ⟨(⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩), Or.inl ⟨rfl, Or.inr (by dsimp; omega)⟩, by rw [chw1]; simpa using h1⟩
  rw [q11, ValidSkel_iff, hwin_iff, h1_iff, hcor_iff, hmidR_iff, hmidC_iff]
  constructor
  · rintro ⟨⟨hw4, hok, hcor⟩, hmR, hmC⟩
    refine ⟨⟨hS, hw4, ?_, ⟨hmR, hmC⟩, hcor⟩, hok⟩
    intro q hq hSq
    obtain ⟨p, hp, hSp, hsadj⟩ := hok q hq hSq
    exact ⟨p, hp, seamAdj_imp_gridAdj hsadj, hSp⟩
  · rintro ⟨⟨_, hw4, _, ⟨hmR, hmC⟩, hcor⟩, hok⟩
    exact ⟨⟨hw4, hok, hcor⟩, hmR, hmC⟩

lemma countKL_eq_sumZr {n l k : ℕ} (hn : 7 ≤ n) (hl : l ≤ 4) (hk : k ≤ 8 - l) :
    countKL n l k = sumZr (n - 6) l k (q7 l k) (k + 2) 0 0 := by
  classical
  set m := n - 6 with hm_def
  rw [sumZr_eq]
  by_cases hlt_k : m < k
  · have h0_lhs : countKL n l k = 0 := by
      unfold countKL; rw [card_eq_zero, filter_eq_empty_iff]
      intro s _ ⟨_, _, hrk⟩
      have hle : (q21 n s).card ≤ m := by
        simpa [hm_def] using card_le_univ (q21 n s)
      omega
    rw [h0_lhs]; symm; apply sum_eq_zero; intro zr _; apply sum_eq_zero; intro zc _
    rw [waysExpand_of_lt hlt_k, mul_zero, zero_mul]
  · by_cases hlt_l : m < l
    · have h0_lhs : countKL n l k = 0 := by
        unfold countKL; rw [card_eq_zero, filter_eq_empty_iff]
        intro s _ ⟨_, hcl, _⟩
        have hle : (q22 n s).card ≤ m := by
          simpa [hm_def] using card_le_univ (q22 n s)
        omega
      rw [h0_lhs]; symm; apply sum_eq_zero; intro zr _; apply sum_eq_zero; intro zc _
      rw [waysExpand_of_lt hlt_l, mul_zero]
    · have hkm : k ≤ m := not_lt.mp hlt_k
      have hlm : l ≤ m := not_lt.mp hlt_l
      have hn6 : 6 ≤ n := by omega
      have hw : 0 < 6 + l := by omega
      -- Biject valid boards in countKL n l k with valid triples (S, Ar, Ac)
      have hlift_self (s : Finset (Pt n))
          (hAr : (q21 n s).card = k) (hAc : (q22 n s).card = l) :
          q24 hn6 ((q21 n s).orderEmbOfFin hAr) ((q22 n s).orderEmbOfFin hAc)
            (maskOfSet hw (univ.filter fun p : Fin (6 + k) × Fin (6 + l) =>
              (q14 n k hn6 ((q21 n s).orderEmbOfFin hAr) p.1,
               q14 n l hn6 ((q22 n s).orderEmbOfFin hAc) p.2) ∈ s)) = s := by
        let er := (q21 n s).orderEmbOfFin hAr
        let ec := (q22 n s).orderEmbOfFin hAc
        ext pt
        simp only [q24, q69 hw _, mem_map, mem_filter, mem_univ,
          true_and, prodMap_liftEmb_apply]
        refine ⟨fun ⟨p0, hp0, hpeq⟩ => hpeq ▸ hp0, fun hpt => ?_⟩
        have hx : ∃ x : Fin (6 + k), q14 n k hn6 er x = pt.1 := by
          have h1 := pt.1.isLt
          by_cases hlo : pt.1.val < 3
          · exact ⟨⟨pt.1.val, by omega⟩, Fin.ext (by simp [liftEmb_val, q10, hlo])⟩
          · by_cases hhi : n - 3 ≤ pt.1.val
            · refine ⟨⟨3 + k + (pt.1.val - (n - 3)), by omega⟩, Fin.ext ?_⟩
              rw [liftEmb_val]; dsimp only; unfold q10
              rw [dif_neg (by omega), dif_neg (by omega)]; omega
            · have hmid : (⟨pt.1.val - 3, by omega⟩ : Fin m) ∈ q21 n s := by
                simp only [q21, mem_filter, mem_univ, true_and]
                have hpt_eq : ((⟨3 + (pt.1.val - 3), by omega⟩, pt.2) : Pt n) = pt :=
                  Prod.ext (Fin.ext (by dsimp; omega)) rfl
                exact ⟨pt.2, by rwa [hpt_eq]⟩
              rw [← q9 (q21 n s) hAr] at hmid
              obtain ⟨u, _, hu_eq⟩ := mem_map.mp hmid
              refine ⟨⟨3 + u.val, by omega⟩, Fin.ext ?_⟩
              rw [liftEmb_val]; dsimp only; unfold q10
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hval : (er u).val = pt.1.val - 3 := congrArg Fin.val hu_eq
              have heq_u : (⟨3 + u.val - 3, by omega⟩ : Fin k) = u := Fin.ext (by dsimp; omega)
              rw [heq_u, hval]; omega
        have hy : ∃ y : Fin (6 + l), q14 n l hn6 ec y = pt.2 := by
          have h2 := pt.2.isLt
          by_cases hlo : pt.2.val < 3
          · exact ⟨⟨pt.2.val, by omega⟩, Fin.ext (by simp [liftEmb_val, q10, hlo])⟩
          · by_cases hhi : n - 3 ≤ pt.2.val
            · refine ⟨⟨3 + l + (pt.2.val - (n - 3)), by omega⟩, Fin.ext ?_⟩
              rw [liftEmb_val]; dsimp only; unfold q10
              rw [dif_neg (by omega), dif_neg (by omega)]; omega
            · have hmid : (⟨pt.2.val - 3, by omega⟩ : Fin m) ∈ q22 n s := by
                simp only [q22, mem_filter, mem_univ, true_and]
                have hpt_eq : ((pt.1, ⟨3 + (pt.2.val - 3), by omega⟩) : Pt n) = pt :=
                  Prod.ext rfl (Fin.ext (by dsimp; omega))
                exact ⟨pt.1, by rwa [hpt_eq]⟩
              rw [← q9 (q22 n s) hAc] at hmid
              obtain ⟨v, _, hv_eq⟩ := mem_map.mp hmid
              refine ⟨⟨3 + v.val, by omega⟩, Fin.ext ?_⟩
              rw [liftEmb_val]; dsimp only; unfold q10
              rw [dif_neg (by omega), dif_pos (by omega)]
              have hval : (ec v).val = pt.2.val - 3 := congrArg Fin.val hv_eq
              have heq_v : (⟨3 + v.val - 3, by omega⟩ : Fin l) = v := Fin.ext (by dsimp; omega)
              rw [heq_v, hval]; omega
        obtain ⟨x, hx_eq⟩ := hx; obtain ⟨y, hy_eq⟩ := hy
        exact ⟨(x, y), by rw [hx_eq, hy_eq]; exact hpt, Prod.ext hx_eq hy_eq⟩
      let PR := powersetCard k (univ : Finset (Fin m))
      let PC := powersetCard l (univ : Finset (Fin m))
      let V := ValidSet l k false 0 0
      let Triples := (V ×ˢ (PR ×ˢ PC)).filter fun t =>
        if h : t.2.1.card = k ∧ t.2.2.card = l then
          q48 l k t.1
            (gapMask m k (t.2.1.orderEmbOfFin h.1))
            (gapMask m l (t.2.2.orderEmbOfFin h.2))
        else False
      have hbij_triples : countKL n l k = Triples.card := by
        unfold countKL
        refine card_bij
          (fun s hs => by
            let Ar := q21 n s
            let Ac := q22 n s
            have hAr : Ar.card = k := (mem_filter.mp hs).2.2.2
            have hAc : Ac.card = l := (mem_filter.mp hs).2.2.1
            let er := Ar.orderEmbOfFin hAr
            let ec := Ac.orderEmbOfFin hAc
            let s0 := univ.filter fun p : Fin (6 + k) × Fin (6 + l) =>
              (q14 n k hn6 er p.1, q14 n l hn6 ec p.2) ∈ s
            exact (maskOfSet hw s0, (Ar, Ac)))
          ?_ ?_ ?_
        · intro s hs
          simp only [mem_filter, mem_univ, true_and] at hs
          obtain ⟨hvoc, hAc, hAr⟩ := hs
          let er := (q21 n s).orderEmbOfFin hAr
          let ec := (q22 n s).orderEmbOfFin hAc
          let s0 := univ.filter fun p : Fin (6 + k) × Fin (6 + l) =>
            (q14 n k hn6 er p.1, q14 n l hn6 ec p.2) ∈ s
          have hS_lt := q127 hw s0
          have hlift_eq := hlift_self s hAr hAc
          have hv_iff := (liftBoard_valid_iff hn hS_lt er ec).mp
            ⟨by rwa [hlift_eq],
             by rw [hlift_eq]; exact (q9 _ hAr).symm,
             by rw [hlift_eq]; exact (q9 _ hAc).symm⟩
          simp only [Triples, V, ValidSet, PR, PC, mem_filter, mem_product, mem_range,
            mem_powersetCard, subset_univ, true_and, Nat.and_zero, and_true]
          rw [dif_pos ⟨hAr, hAc⟩]
          exact ⟨⟨⟨hS_lt, hv_iff.1⟩, hAr, hAc⟩, hv_iff.2⟩
        · intro s1 hs1 s2 hs2 heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hS_eq, hAr_eq, hAc_eq⟩ := heq
          have hAr1 : (q21 n s1).card = k := (mem_filter.mp hs1).2.2.2
          have hAc1 : (q22 n s1).card = l := (mem_filter.mp hs1).2.2.1
          have hAr2 : (q21 n s2).card = k := (mem_filter.mp hs2).2.2.2
          have hAc2 : (q22 n s2).card = l := (mem_filter.mp hs2).2.2.1
          have her_eq : (q21 n s1).orderEmbOfFin hAr1 = (q21 n s2).orderEmbOfFin hAr2 := by
            apply q41
            rw [q9, q9, hAr_eq]
          have hec_eq : (q22 n s1).orderEmbOfFin hAc1 = (q22 n s2).orderEmbOfFin hAc2 := by
            apply q41
            rw [q9, q9, hAc_eq]
          rw [← hlift_self s1 hAr1 hAc1, ← hlift_self s2 hAr2 hAc2, hS_eq, her_eq, hec_eq]
        · intro ⟨S, Ar, Ac⟩ ht
          simp only [Triples, V, ValidSet, PR, PC, mem_filter, mem_product, mem_range,
            mem_powersetCard] at ht
          obtain ⟨⟨⟨hS_lt, hvS, _⟩, ⟨_, hAr⟩, ⟨_, hAc⟩⟩, hok⟩ := ht
          rw [dif_pos ⟨hAr, hAc⟩] at hok
          let er := Ar.orderEmbOfFin hAr
          let ec := Ac.orderEmbOfFin hAc
          let s := q24 hn6 er ec S
          obtain ⟨hvoc, hmR, hmC⟩ := (liftBoard_valid_iff hn hS_lt er ec).mpr ⟨hvS, hok⟩
          rw [q9 Ar hAr] at hmR
          rw [q9 Ac hAc] at hmC
          have hs_mem : s ∈ univ.filter fun s => q11 n s ∧ (q22 n s).card = l ∧ (q21 n s).card = k :=
            mem_filter.mpr ⟨mem_univ _, hvoc, by rw [hmC, hAc], by rw [hmR, hAr]⟩
          refine ⟨s, hs_mem, ?_⟩
          have her' : (q21 n s).orderEmbOfFin (by rw [hmR]; exact hAr) = er :=
            q41 _ _ (by rw [q9, q9, hmR])
          have hec' : (q22 n s).orderEmbOfFin (by rw [hmC]; exact hAc) = ec :=
            q41 _ _ (by rw [q9, q9, hmC])
          have hs0 : (univ.filter fun p : Fin (6 + k) × Fin (6 + l) =>
              (q14 n k hn6 ((q21 n s).orderEmbOfFin (by rw [hmR]; exact hAr)) p.1,
               q14 n l hn6 ((q22 n s).orderEmbOfFin (by rw [hmC]; exact hAc)) p.2) ∈ s) =
              q13 (6 + k) (6 + l) S := by
            rw [her', hec']
            ext p
            simp only [s, q24, mem_filter, mem_univ, true_and, mem_map, prodMap_liftEmb_apply]
            refine ⟨fun ⟨p', hp', heq⟩ => ?_, fun hp => ⟨p, hp, rfl⟩⟩
            have h1 := (q14 n k hn6 er).injective (congrArg Prod.fst heq)
            have h2 := (q14 n l hn6 ec).injective (congrArg Prod.snd heq)
            have hp_eq : p' = p := Prod.ext h1 h2
            rwa [← hp_eq]
          refine Prod.ext ?_ (Prod.ext hmR hmC)
          dsimp only
          rw [hs0, maskOfSet_setOfMask hw hS_lt]
      -- Now evaluate Triples.card by summing over S, cg, rg, zc, zr!
      rw [hbij_triples, card_eq_sum_ones, sum_filter, sum_product]
      have hexp_prod : ∀ S ∈ V,
          (∑ y ∈ PR ×ˢ PC,
            if (if h : (S, y).2.1.card = k ∧ (S, y).2.2.card = l then
              q48 l k (S, y).1 (gapMask m k ((S, y).2.1.orderEmbOfFin h.1)) (gapMask m l ((S, y).2.2.orderEmbOfFin h.2))
            else False) then 1 else 0) =
          ∑ Ar ∈ PR, ∑ Ac ∈ PC,
            if (if h : Ar.card = k ∧ Ac.card = l then
              q48 l k S (gapMask m k (Ar.orderEmbOfFin h.1)) (gapMask m l (Ac.orderEmbOfFin h.2))
            else False) then 1 else 0 := by
        intro S _; rw [sum_product]
      rw [sum_congr rfl hexp_prod]
      -- Group PR by rg ∈ range (2^(k+1)) and PC by cg ∈ range (2^(l+1)):
      have hfactor_S : ∀ S ∈ V,
          (∑ Ar ∈ PR, ∑ Ac ∈ PC,
            if (if h : Ar.card = k ∧ Ac.card = l then
              q48 l k S (gapMask m k (Ar.orderEmbOfFin h.1)) (gapMask m l (Ac.orderEmbOfFin h.2))
            else False) then 1 else 0) =
          ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
            skelSlot l k S (zr * 6 + zc) * q5 m k zr * q5 m l zc := by
        intro S _
        have hPR_part : ∀ f : Finset (Fin m) → ℕ,
            (∑ Ar ∈ PR, f Ar) =
              ∑ rg ∈ range (2 ^ (k + 1)),
                ∑ Ar ∈ PR.filter (fun A => if hA : A.card = k then gapMask m k (A.orderEmbOfFin hA) = rg else False),
                  f Ar := by
          intro f
          rw [← sum_biUnion]
          · congr 1; ext Ar
            simp only [mem_biUnion, mem_range, mem_filter]
            refine ⟨fun hAr => ?_, fun ⟨_, _, hAr, _⟩ => hAr⟩
            have hk_card := (mem_powersetCard.mp hAr).2
            exact ⟨gapMask m k (Ar.orderEmbOfFin hk_card), gapMask_lt m k _, hAr, by simp [hk_card]⟩
          · intro rg1 _ rg2 _ hne
            change Disjoint _ _
            rw [disjoint_left]; intro A h1 h2
            simp only [mem_filter] at h1 h2
            have hk_card := (mem_powersetCard.mp h1.1).2
            rw [dif_pos hk_card] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        have hPC_part : ∀ f : Finset (Fin m) → ℕ,
            (∑ Ac ∈ PC, f Ac) =
              ∑ cg ∈ range (2 ^ (l + 1)),
                ∑ Ac ∈ PC.filter (fun A => if hA : A.card = l then gapMask m l (A.orderEmbOfFin hA) = cg else False),
                  f Ac := by
          intro f
          rw [← sum_biUnion]
          · congr 1; ext Ac
            simp only [mem_biUnion, mem_range, mem_filter]
            refine ⟨fun hAc => ?_, fun ⟨_, _, hAc, _⟩ => hAc⟩
            have hl_card := (mem_powersetCard.mp hAc).2
            exact ⟨gapMask m l (Ac.orderEmbOfFin hl_card), gapMask_lt m l _, hAc, by simp [hl_card]⟩
          · intro cg1 _ cg2 _ hne
            change Disjoint _ _
            rw [disjoint_left]; intro A h1 h2
            simp only [mem_filter] at h1 h2
            have hl_card := (mem_powersetCard.mp h1.1).2
            rw [dif_pos hl_card] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        rw [hPR_part]
        have hstep1 : ∀ rg ∈ range (2 ^ (k + 1)),
            (∑ Ar ∈ PR.filter (fun A => if hA : A.card = k then gapMask m k (A.orderEmbOfFin hA) = rg else False),
              ∑ Ac ∈ PC,
                if (if h : Ar.card = k ∧ Ac.card = l then
                  q48 l k S (gapMask m k (Ar.orderEmbOfFin h.1)) (gapMask m l (Ac.orderEmbOfFin h.2))
                else False) then 1 else 0) =
            ∑ cg ∈ range (2 ^ (l + 1)),
              (if q48 l k S rg cg then q5 m k (q3 (k + 1) rg) * q5 m l (q3 (l + 1) cg) else 0) := by
          intro rg hrg
          have hrg_lt := mem_range.mp hrg
          have hAr_const : ∀ Ar ∈ PR.filter (fun A => if hA : A.card = k then gapMask m k (A.orderEmbOfFin hA) = rg else False),
              (∑ Ac ∈ PC,
                if (if h : Ar.card = k ∧ Ac.card = l then
                  q48 l k S (gapMask m k (Ar.orderEmbOfFin h.1)) (gapMask m l (Ac.orderEmbOfFin h.2))
                else False) then 1 else 0) =
              ∑ cg ∈ range (2 ^ (l + 1)),
                if q48 l k S rg cg then q5 m l (q3 (l + 1) cg) else 0 := by
            intro Ar hAr_mem
            simp only [mem_filter] at hAr_mem
            have hAr_card := (mem_powersetCard.mp hAr_mem.1).2
            have hrg_eq : gapMask m k (Ar.orderEmbOfFin hAr_card) = rg := by simpa [dif_pos hAr_card] using hAr_mem.2
            rw [hPC_part]
            refine sum_congr rfl fun cg hcg => ?_
            have hcg_lt := mem_range.mp hcg
            have hAc_const : ∀ Ac ∈ PC.filter (fun A => if hA : A.card = l then gapMask m l (A.orderEmbOfFin hA) = cg else False),
                (if (if h : Ar.card = k ∧ Ac.card = l then
                  q48 l k S (gapMask m k (Ar.orderEmbOfFin h.1)) (gapMask m l (Ac.orderEmbOfFin h.2))
                else False) then 1 else 0) =
                if q48 l k S rg cg then 1 else 0 := by
              intro Ac hAc_mem
              simp only [mem_filter] at hAc_mem
              have hAc_card := (mem_powersetCard.mp hAc_mem.1).2
              have hcg_eq : gapMask m l (Ac.orderEmbOfFin hAc_card) = cg := by simpa [dif_pos hAc_card] using hAc_mem.2
              simp only [dif_pos (And.intro hAr_card hAc_card), hrg_eq, hcg_eq]
            rw [sum_congr rfl hAc_const, sum_const]
            change (PC.filter _).card * (if q48 l k S rg cg then 1 else 0) = _
            rw [card_sets_with_gapMask hlm hcg_lt]
            split_ifs <;> simp
          rw [sum_congr rfl hAr_const, sum_const]
          change (PR.filter _).card * _ = _
          rw [card_sets_with_gapMask hkm hrg_lt, mul_sum]
          refine sum_congr rfl fun cg _ => ?_
          split_ifs <;> ring
        rw [sum_congr rfl hstep1, sum_comm]
        -- Partition (cg, rg) by (zr, zc) ∈ range (k + 2) × range (l + 2)
        have hzc_part : ∀ cg ∈ range (2 ^ (l + 1)), ∀ rg ∈ range (2 ^ (k + 1)),
            (if q48 l k S rg cg then q5 m k (q3 (k + 1) rg) * q5 m l (q3 (l + 1) cg) else 0) =
            ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
              skelPairTerm l k S rg cg (zr * 6 + zc) * q5 m k zr * q5 m l zc := by
          intro cg _ rg _
          have hzr_le : q3 (k + 1) rg < k + 2 := by
            unfold q3
            have := card_filter_le (range (k + 1)) (fun i => rg.testBit i = true)
            rw [card_range] at this; omega
          have hzc_le : q3 (l + 1) cg < l + 2 := by
            unfold q3
            have := card_filter_le (range (l + 1)) (fun i => cg.testBit i = true)
            rw [card_range] at this; omega
          have hterm_eq : ∀ zr ∈ range (k + 2), ∀ zc ∈ range (l + 2),
              skelPairTerm l k S rg cg (zr * 6 + zc) * q5 m k zr * q5 m l zc =
                if zr = q3 (k + 1) rg ∧ zc = q3 (l + 1) cg then
                  (if q48 l k S rg cg then q5 m k (q3 (k + 1) rg) * q5 m l (q3 (l + 1) cg) else 0)
                else 0 := by
            intro zr hzr zc hzc
            have hzc_lt6 : zc < 6 := by have := mem_range.mp hzc; omega
            have hbc_lt6 : q3 (l + 1) cg < 6 := by omega
            have hinj_slot : (q3 (k + 1) rg * 6 + q3 (l + 1) cg = zr * 6 + zc) ↔
                (zr = q3 (k + 1) rg ∧ zc = q3 (l + 1) cg) := by omega
            unfold skelPairTerm
            simp only [hinj_slot]
            by_cases hpair : zr = q3 (k + 1) rg ∧ zc = q3 (l + 1) cg
            · rcases hpair with ⟨rfl, rfl⟩
              by_cases hok : q48 l k S rg cg <;> simp [hok]
            · simp [hpair]
          trans (∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
              if zr = q3 (k + 1) rg ∧ zc = q3 (l + 1) cg then
                (if q48 l k S rg cg then q5 m k (q3 (k + 1) rg) * q5 m l (q3 (l + 1) cg) else 0)
              else 0)
          · symm
            have hin : ∀ zr ∈ range (k + 2),
                (∑ zc ∈ range (l + 2),
                  if zr = q3 (k + 1) rg ∧ zc = q3 (l + 1) cg then
                    (if q48 l k S rg cg then q5 m k (q3 (k + 1) rg) * q5 m l (q3 (l + 1) cg) else 0)
                  else 0) =
                if zr = q3 (k + 1) rg then
                  (if q48 l k S rg cg then q5 m k (q3 (k + 1) rg) * q5 m l (q3 (l + 1) cg) else 0)
                else 0 := by
              intro zr _
              by_cases hzr_eq : zr = q3 (k + 1) rg
              · subst hzr_eq
                simp only [true_and, ↓reduceIte]
                rw [sum_ite_eq', if_pos (mem_range.mpr hzc_le)]
              · simp [hzr_eq]
            rw [sum_congr rfl hin, sum_ite_eq', if_pos (mem_range.mpr hzr_le)]
          · exact sum_congr rfl fun zr hzr => (sum_congr rfl fun zc hzc => (hterm_eq zr hzr zc hzc).symm)
        calc (∑ cg ∈ range (2 ^ (l + 1)), ∑ rg ∈ range (2 ^ (k + 1)),
              if q48 l k S rg cg then q5 m k (q3 (k + 1) rg) * q5 m l (q3 (l + 1) cg) else 0)
            = ∑ cg ∈ range (2 ^ (l + 1)), ∑ rg ∈ range (2 ^ (k + 1)),
                ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
                  skelPairTerm l k S rg cg (zr * 6 + zc) * q5 m k zr * q5 m l zc :=
              sum_congr rfl fun cg hcg => sum_congr rfl fun rg hrg => hzc_part cg hcg rg hrg
          _ = ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
                (∑ cg ∈ range (2 ^ (l + 1)), ∑ rg ∈ range (2 ^ (k + 1)),
                  skelPairTerm l k S rg cg (zr * 6 + zc)) * q5 m k zr * q5 m l zc := by
              conv_lhs =>
                arg 2; ext cg
                rw [sum_comm]
                arg 2; ext zr
                rw [sum_comm]
              rw [sum_comm]
              refine sum_congr rfl fun zr _ => ?_
              rw [sum_comm]
              refine sum_congr rfl fun zc _ => ?_
              simp only [sum_mul]
          _ = ∑ zr ∈ range (k + 2), ∑ zc ∈ range (l + 2),
                skelSlot l k S (zr * 6 + zc) * q5 m k zr * q5 m l zc := rfl
      rw [sum_congr rfl hfactor_S, sum_comm]
      refine sum_congr rfl fun zr hzr => ?_
      rw [sum_comm]
      refine sum_congr rfl fun zc hzc => ?_
      have hzr_le : zr ≤ k + 1 := by have := mem_range.mp hzr; omega
      have hzc_le : zc ≤ l + 1 := by have := mem_range.mp hzc; omega
      rw [← sum_mul, ← sum_mul, ← klPacked_extract hl hk hzr_le hzc_le]

theorem card_validH2_eq_fastCount {n : ℕ} (h6 : 6 ≤ n) (h16 : n ≤ 16) :
    Nat.card { s : Finset (Pt n) // ValidH2 n s } = q123 n := by
  by_cases hn6 : n = 6
  · subst hn6
    unfold q123
    rw [if_pos rfl]
    exact card_validH2_six
  · have hn7 : 7 ≤ n := by omega
    unfold q123
    rw [if_neg hn6]
    classical
    have heq_f : univ.filter (ValidH2 n) = univ.filter (q11 n) := by
      ext s
      simp only [mem_filter, mem_univ, true_and]
      exact (validH2_iff_validFull (by omega) s).trans (validFull_iff_onesCorners hn7 s)
    rw [natCard_subtype_eq_filter, heq_f, validOnesCorners_sum_triangle hn7,
      sum_triangle_symm (countKL n) (countKL_symm n)]
    have ckl {l k : ℕ} (hl : l ≤ 4) (hk : k ≤ 8 - l) :
        (if l = k then 1 else 2) * countKL n l k = q25 (n - 6) l k (q7 l k) := by
      unfold q25
      rw [countKL_eq_sumZr hn7 hl hk]
      by_cases hlk : l = k
      · subst hlk; simp
      · have hbeq : Nat.beq l k = false := by
          cases h : Nat.beq l k
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h) hlk
        rw [if_neg hlk, hbeq]
    have h1x {l k : ℕ} (hl : l ≤ 4) (hkl : l = k) (hk : k ≤ 8 - l) :
        1 * countKL n l k = q25 (n - 6) l k (q7 l k) := by
      simpa [hkl] using ckl hl hk
    have h2x {l k : ℕ} (hl : l ≤ 4) (hkl : l ≠ k) (hk : k ≤ 8 - l) :
        2 * countKL n l k = q25 (n - 6) l k (q7 l k) := by
      simpa [hkl] using ckl hl hk
    rw [h1x (by omega) rfl (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h1x (by omega) rfl (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h1x (by omega) rfl (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h1x (by omega) rfl (by omega),
        h2x (by omega) (by omega) (by omega),
        h2x (by omega) (by omega) (by omega),
        h1x (by omega) rfl (by omega)]


def P : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i, v) :: t => (v <<< (128 * i)) + P t


def q76States (ctx : SWARCtx) (chosen wsum isoMask : Nat) : Nat → Nat → Nat → List (Nat × Nat × Nat × Nat)
  | 0, _, _ => []
  | k + 1, av, fcur =>
    match Nat.beq av 0 with
    | true => []
    | false =>
      q32 (av &&& (av - 1)) fun prev =>
      q32 (av - prev) fun lsb =>
      q32 (ctz128 lsb) fun q =>
      addCell ctx chosen fcur wsum isoMask q lsb fun nc nf nw niso ok =>
      match ok with
      | false =>
        q32 (fcur ||| lsb) fun nfcur =>
        q76States ctx chosen wsum isoMask k prev nfcur
      | true =>
        q32 (fcur ||| lsb) fun nfcur =>
        (nc, nf, nw, niso) :: q76States ctx chosen wsum isoMask k prev nfcur

def q56Children (ctx : SWARCtx) (chosen forb wsum isoMask : Nat) : List (Nat × Nat × Nat × Nat) :=
  q32 (ctx.allMask ^^^ forb) fun notForb =>
  match Nat.beq isoMask 0 with
  | false =>
    match q64 ctx notForb 16 isoMask 0 999 with
    | (_, 0) => []
    | (bAv, bLen) => q76States ctx chosen wsum isoMask bLen bAv forb
  | true =>
    match Nat.beq wsum q93 with
    | true => []
    | false =>
      match q73 chosen notForb ctx.reqMasks 0 999 with
      | (_, 0) => []
      | (av1, 1) => q76States ctx chosen wsum isoMask 1 av1 forb
      | (avR, tkR) =>
        match q65 notForb wsum ctx.winList avR tkR with
        | (_, 0) => []
        | (bAv, bTk) => q76States ctx chosen wsum isoMask bTk bAv forb

def q7Sub (l k fuel c f w i : Nat) : Nat :=
  q112 l k false fun ctx => q56 ctx fuel c f w i 0

def q7Kids (l k c f w i : Nat) : List (Nat × Nat × Nat × Nat) :=
  q112 l k false fun ctx => q56Children ctx c f w i

private lemma q76_eq_sumStates (ctx : SWARCtx)
    (step : Nat → Nat → Nat → Nat → Nat → Nat)
    (hlin : ∀ c f w i a, step c f w i a = a + step c f w i 0)
    (chosen wsum isoMask k av fcur acc : Nat) :
    q76 ctx step chosen wsum isoMask k av fcur acc =
      acc + ((q76States ctx chosen wsum isoMask k av fcur).map
        fun s => step s.1 s.2.1 s.2.2.1 s.2.2.2 0).sum := by
  induction k generalizing av fcur acc with
  | zero => simp [q76, q76States]
  | succ k ih =>
    unfold q76 q76States
    cases Nat.beq av 0 with
    | true => simp
    | false =>
      simp only [withNat_eq]
      unfold addCell
      rcases q23.get (0, 0) 7 ctx.cellTree _ with ⟨wq, nbm_q⟩
      simp only [withNat_eq]
      cases Nat.beq (chosen &&& nbm_q) 0
      · dsimp only
        rw [ih _ _ _, hlin]
        simp only [List.map_cons, List.sum_cons, add_assoc]
      · dsimp only
        cases Nat.beq (nbm_q &&& (ctx.allMask ^^^ q106 16 _ ctx.winTree (fcur ||| _))) 0
        · dsimp only
          rw [ih _ _ _, hlin]
          simp only [List.map_cons, List.sum_cons, add_assoc]
        · dsimp only
          exact ih _ _ acc

private lemma q56_linear (ctx : SWARCtx) (fuel chosen forb wsum isoMask acc : Nat) :
    q56 ctx fuel chosen forb wsum isoMask acc =
      acc + q56 ctx fuel chosen forb wsum isoMask 0 := by
  induction fuel generalizing chosen forb wsum isoMask acc with
  | zero => simp [q56]
  | succ fuel ih =>
    simp only [q56, withNat_eq]
    cases Nat.beq isoMask 0 with
    | false =>
      dsimp only
      rcases q64 ctx (ctx.allMask ^^^ forb) 16 isoMask 0 999 with ⟨bAv, _ | n⟩
      · simp
      · simp only [q76_eq_sumStates ctx (q56 ctx fuel) ih, Nat.zero_add]
    | true =>
      dsimp only
      cases Nat.beq wsum q93 with
      | true =>
        dsimp only
        cases q83 chosen ctx.reqMasks && q89 ctx.h ctx.w chosen with
        | false => simp
        | true => exact evalLeaf_linear ctx chosen acc
      | false =>
        dsimp only
        rcases q73 chosen (ctx.allMask ^^^ forb) ctx.reqMasks 0 999 with ⟨avR, _ | _ | tk2⟩
        · simp
        · simp only [q76_eq_sumStates ctx (q56 ctx fuel) ih, Nat.zero_add]
        · rcases h65 : q65 (ctx.allMask ^^^ forb) wsum ctx.winList avR (tk2 + 1 + 1) with ⟨bAv, _ | n⟩
          · simp only [h65, Nat.add_zero]
          · simp only [h65, q76_eq_sumStates ctx (q56 ctx fuel) ih, Nat.zero_add]

private lemma q56_unfold_children (ctx : SWARCtx) (fuel chosen forb wsum isoMask : Nat)
    (hne : isoMask ≠ 0 ∨ wsum ≠ q93) :
    q56 ctx (fuel + 1) chosen forb wsum isoMask 0 =
      ((q56Children ctx chosen forb wsum isoMask).map
        fun s => q56 ctx fuel s.1 s.2.1 s.2.2.1 s.2.2.2 0).sum := by
  simp only [q56, q56Children, withNat_eq]
  cases hiso : Nat.beq isoMask 0 with
  | false =>
    dsimp only
    rcases q64 ctx (ctx.allMask ^^^ forb) 16 isoMask 0 999 with ⟨bAv, _ | n⟩
    · simp
    · simp only [q76_eq_sumStates ctx (q56 ctx fuel) (q56_linear ctx fuel), Nat.zero_add]
  | true =>
    have hiso0 : isoMask = 0 := Nat.eq_of_beq_eq_true hiso
    have hwne : wsum ≠ q93 := hne.resolve_left (by simp [hiso0])
    have hw_f : Nat.beq wsum q93 = false := by
      cases hb : Nat.beq wsum q93 with
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) hwne
      | false => rfl
    simp only [hw_f]
    rcases q73 chosen (ctx.allMask ^^^ forb) ctx.reqMasks 0 999 with ⟨avR, _ | _ | tk2⟩
    · simp
    · simp only [q76_eq_sumStates ctx (q56 ctx fuel) (q56_linear ctx fuel), Nat.zero_add]
    · rcases h65 : q65 (ctx.allMask ^^^ forb) wsum ctx.winList avR (tk2 + 1 + 1) with ⟨bAv, _ | n⟩
      · simp only [h65, List.map_nil, List.sum_nil]
      · simp only [h65, q76_eq_sumStates ctx (q56 ctx fuel) (q56_linear ctx fuel), Nat.zero_add]

private lemma q7Sub_eq_kids (l k fuel c f w i : Nat) (h : i ≠ 0 ∨ w ≠ q93) :
    q7Sub l k (fuel + 1) c f w i =
      ((q7Kids l k c f w i).map fun s => q7Sub l k fuel s.1 s.2.1 s.2.2.1 s.2.2.2).sum := by
  unfold q7Sub q7Kids
  simp only [withSWARCtx_eq]
  exact q56_unfold_children (q19 l k false) fuel c f w i h




abbrev S := q7Sub
structure B (p : Prop) : Type where
  u : Unit
  h : p
def b {p : Prop} (h : p) : B p := ⟨(), h⟩

private inductive Q7List (l k fuel : Nat) : List (Nat × Nat × Nat × Nat) → Nat → Prop
  | n : Q7List l k fuel [] 0
  | c {c f w i v vs ks} (h : B (q7Sub l k fuel c f w i = v))
      (ht : Q7List l k fuel ks vs) : Q7List l k fuel ((c, f, w, i) :: ks) (v + vs)

private lemma Q7List.sum_eq {l k fuel ks v} (h : Q7List l k fuel ks v) :
    (ks.map fun s => q7Sub l k fuel s.1 s.2.1 s.2.2.1 s.2.2.2).sum = v := by
  induction h with
  | n => rfl
  | c h _ ih => simp [h.h, ih]

private lemma ci {l k fuel c f w i ks s v}
    (hl : Q7List l k fuel ks s) (hk : q7Kids l k c f w i = ks) (hs : s = v)
    (hi : i ≠ 0 := by decide) :
    q7Sub l k (fuel + 1) c f w i = v := by
  rw [q7Sub_eq_kids _ _ _ _ _ _ _ (Or.inl hi), hk, hl.sum_eq, hs]

private lemma cw {l k fuel c f w i ks s v}
    (hl : Q7List l k fuel ks s) (hk : q7Kids l k c f w i = ks) (hs : s = v)
    (hw : w ≠ q93 := by decide) :
    q7Sub l k (fuel + 1) c f w i = v := by
  rw [q7Sub_eq_kids _ _ _ _ _ _ _ (Or.inr hw), hk, hl.sum_eq, hs]

def s0:B (q117=540):=b (by decide +kernel)
theorem cert_6 : q117 = 540 := s0.h
def s1:B (S 0 0 126 3 3 18 0=P [(0,184),(1,119),(6,145),(7,89)]):=b (by decide +kernel)
def s2:B (S 0 0 126 65 67 65538 0=P [(0,113),(1,95),(6,69),(7,58)]):=b (by decide +kernel)
def s3:B (S 0 0 127 1 1 1 1=P [(0,297),(1,214),(6,214),(7,147)]):=b (ci (.c s1 (.c s2 .n)) (by decide +kernel) (by decide +kernel))
def s4:B (S 0 0 127 2 3 17 2=P [(0,109),(1,105),(6,64),(7,63)]):=b (by decide +kernel)
def s5:B (S 0 0 127 4 7 273 4=P [(0,138),(1,90),(6,93),(7,53)]):=b (by decide +kernel)
def s6:B (S 0 0 127 64 71 65537 64=P [(0,71),(1,46),(6,68),(7,46)]):=b (by decide +kernel)
def s7:B (S 0 0 127 128 199 1114129 128=P [(0,36),(1,27),(6,34),(7,27)]):=b (by decide +kernel)
def s8:B (S 0 0 127 256 455 17891601 256=P [(0,17),(1,8),(6,17),(7,8)]):=b (by decide +kernel)
theorem cert_0_0 : q7 0 0 = P [(0,668), (1,490), (6,490), (7,344)] := cw (.c s3 (.c s4 (.c s5 (.c s6 (.c s7 (.c s8 .n)))))) (by decide +kernel) (by decide +kernel)
def s9:B (S 0 1 126 266240 266240 281483566776322 0=P [(0,162),(1,125),(6,163),(7,129),(12,20),(13,20)]):=b (by decide +kernel)
def s10:B (S 0 1 126 786432 790528 5066626891382802 0=P [(0,190),(1,141),(6,322),(7,249),(12,132),(13,108)]):=b (by decide +kernel)
def s11:B (S 0 1 126 17039360 17567744 562958543486977 0=P [(0,117),(1,81),(6,105),(7,72)]):=b (by decide +kernel)
def s12:B (S 0 1 127 262144 262144 281479271743489 262144=P [(0,469),(1,347),(6,590),(7,450),(12,152),(13,128)]):=b (ci (.c s9 (.c s10 (.c s11 .n))) (by decide +kernel) (by decide +kernel))
def s13:B (S 0 1 126 532480 794624 4785220635197474 0=P [(0,167),(1,148),(6,176),(7,158),(12,33),(13,31)]):=b (by decide +kernel)
def s14:B (S 0 1 126 1572864 1843200 81628988805611810 0=P [(0,134),(1,128),(6,241),(7,225),(12,107),(13,97)]):=b (by decide +kernel)
def s15:B (S 0 1 126 34078720 35397632 9570295239278609 0=P [(0,112),(1,95),(6,95),(7,81)]):=b (by decide +kernel)
def s16:B (S 0 1 127 524288 786432 4785147619639313 524288=P [(0,413),(1,371),(6,512),(7,464),(12,140),(13,128)]):=b (ci (.c s13 (.c s14 (.c s15 .n))) (by decide +kernel) (by decide +kernel))
def s17:B (S 0 1 127 1048576 1835008 76843841185972497 1048576=P [(0,248),(1,146),(6,272),(7,124),(12,52)]):=b (by decide +kernel)
def s18:B (S 0 1 127 2097152 3932160 1229501458975559952 2097152=P [(0,158),(1,108),(6,240),(7,178),(12,83),(13,71)]):=b (by decide +kernel)
def s19:B (S 0 1 126 4259840 8192000 1225016482610553344 0=P [(0,66),(1,56),(6,83),(7,72),(12,21),(13,20)]):=b (by decide +kernel)
def s20:B (S 0 1 126 12582912 16580608 2377936887688995072 0=P [(0,65),(1,51),(6,127),(7,102),(12,62),(13,51)]):=b (by decide +kernel)
def s21:B (S 0 1 126 272629760 285016064 2449995581255323904 0=P [(0,40),(1,32),(6,40),(7,32)]):=b (by decide +kernel)
def s22:B (S 0 1 127 4194304 8126464 1224997790627664128 4194304=P [(0,171),(1,139),(6,250),(7,206),(12,83),(13,71)]):=b (ci (.c s19 (.c s20 (.c s21 .n))) (by decide +kernel) (by decide +kernel))
def s23:B (S 0 1 127 8388608 16515072 1152939097061330944 8388608=P [(0,92),(1,58),(6,88),(7,54)]):=b (by decide +kernel)
theorem cert_0_1 : q7 0 1 = P [(0,1551), (1,1169), (6,1952), (7,1476), (12,510), (13,398)] := cw (.c s12 (.c s16 (.c s17 (.c s18 (.c s22 (.c s23 .n)))))) (by decide +kernel) (by decide +kernel)
def s24:B (S 0 2 126 266240 266240 281483566776322 0=P [(0,115),(1,88),(6,188),(7,146),(12,82),(13,67),(18,9),(19,9)]):=b (by decide +kernel)
def s25:B (S 0 2 126 786432 790528 5066626891382802 0=P [(0,342),(1,208),(6,755),(7,499),(12,510),(13,380),(18,97),(19,89)]):=b (by decide +kernel)
def s26:B (S 0 2 126 17039360 17567744 562958543486978 0=P [(0,294),(1,199),(6,529),(7,366),(12,235),(13,167)]):=b (by decide +kernel)
def s27:B (S 0 2 127 262144 262144 281479271743489 262144=P [(0,751),(1,495),(6,1472),(7,1011),(12,827),(13,614),(18,106),(19,98)]):=b (ci (.c s24 (.c s25 (.c s26 .n))) (by decide +kernel) (by decide +kernel))
def s28:B (S 0 2 126 532480 794624 4785220635197474 0=P [(0,157),(1,135),(6,267),(7,233),(12,128),(13,116),(18,18),(19,18)]):=b (by decide +kernel)
def s29:B (S 0 2 126 1572864 1843200 81628988805611810 0=P [(0,142),(1,137),(6,366),(7,352),(12,306),(13,293),(18,82),(19,78)]):=b (by decide +kernel)
def s30:B (S 0 2 126 34078720 35397632 9570295239278626 0=P [(0,215),(1,186),(6,381),(7,330),(12,166),(13,144)]):=b (by decide +kernel)
def s31:B (S 0 2 127 524288 786432 4785147619639313 524288=P [(0,514),(1,458),(6,1014),(7,915),(12,600),(13,553),(18,100),(19,96)]):=b (ci (.c s28 (.c s29 (.c s30 .n))) (by decide +kernel) (by decide +kernel))
def s32:B (S 0 2 126 1064960 1851392 76845013729935906 0=P [(0,94),(1,67),(6,132),(7,95),(12,38),(13,28)]):=b (by decide +kernel)
def s33:B (S 0 2 126 3145728 3948544 1306345300161532449 0=P [(0,102),(1,18),(6,209),(7,36),(12,123),(13,18),(18,16)]):=b (by decide +kernel)
def s34:B (S 0 2 126 68157440 71057408 153687682371944994 0=P [(0,185),(1,157),(6,330),(7,282),(12,145),(13,125)]):=b (by decide +kernel)
def s35:B (S 0 2 127 1048576 1835008 76843841185972497 1048576=P [(0,381),(1,242),(6,671),(7,413),(12,306),(13,171),(18,16)]):=b (ci (.c s32 (.c s33 (.c s34 .n))) (by decide +kernel) (by decide +kernel))
def s36:B (S 0 2 127 2097152 3932160 1229501458975559952 2097152=P [(0,278),(1,240),(6,594),(7,522),(12,397),(13,357),(18,81),(19,75)]):=b (by decide +kernel)
def s37:B (S 0 2 126 4259840 8192000 1225016482610553344 0=P [(0,83),(1,70),(6,157),(7,134),(12,89),(13,79),(18,15),(19,15)]):=b (by decide +kernel)
def s38:B (S 0 2 126 12582912 16580608 2377936887688995072 0=P [(0,136),(1,82),(6,330),(7,226),(12,258),(13,206),(18,64),(19,62)]):=b (by decide +kernel)
def s39:B (S 0 2 126 272629760 285016064 2449995581255328256 0=P [(0,103),(1,87),(6,182),(7,153),(12,79),(13,66)]):=b (by decide +kernel)
def s40:B (S 0 2 127 4194304 8126464 1224997790627664128 4194304=P [(0,322),(1,239),(6,669),(7,513),(12,426),(13,351),(18,79),(19,77)]):=b (ci (.c s37 (.c s38 (.c s39 .n))) (by decide +kernel) (by decide +kernel))
def s41:B (S 0 2 126 8519680 16646144 1152956689515814912 0=P [(0,46),(1,33),(6,74),(7,51),(12,28),(13,18)]):=b (by decide +kernel)
def s42:B (S 0 2 125 545259521 553517057 2305878194122661889 1=P [(0,33),(1,19),(6,59),(7,34),(12,26),(13,15)]):=b (by decide +kernel)
def s43:B (S 0 2 125 545259522 553517059 2305878194122661905 2=P [(0,20),(1,20),(6,33),(7,33),(12,13),(13,13)]):=b (by decide +kernel)
def s44:B (S 0 2 125 545259524 553517063 2305878194122662161 4=P [(0,47),(1,29),(6,84),(7,54),(12,37),(13,25)]):=b (by decide +kernel)
def s45:B (S 0 2 125 545259584 553517127 2305878194122727425 64=P [(0,12),(1,7),(6,24),(7,14),(12,12),(13,7)]):=b (by decide +kernel)
def s46:B (S 0 2 125 545259648 553517255 2305878194123776017 128=P [(0,5),(1,5),(6,10),(7,10),(12,5),(13,5)]):=b (by decide +kernel)
def s47:B (S 0 2 125 545259776 553517511 2305878194140553489 256=P [(0,16),(1,10),(6,32),(7,20),(12,16),(13,10)]):=b (by decide +kernel)
def s48:B (S 0 2 125 545263616 553521607 2305878198417694721 4096=P [(0,1),(6,2),(12,1)]):=b (by decide +kernel)
def s49:B (S 0 2 125 545267712 553529799 2305878267138220049 8192=P [(0,2),(1,2),(6,4),(7,4),(12,2),(13,2)]):=b (by decide +kernel)
def s50:B (S 0 2 125 545275904 553546183 2305879366666625297 16384=P [(0,2),(6,4),(12,2)]):=b (by decide +kernel)
def s51:B (S 0 2 126 545259520 553517056 2305878194122661888 0=P [(0,138),(1,92),(6,252),(7,169),(12,114),(13,77)]):=b (cw (.c s42 (.c s43 (.c s44 (.c s45 (.c s46 (.c s47 (.c s48 (.c s49 (.c s50 .n))))))))) (by decide +kernel) (by decide +kernel))
def s52:B (S 0 2 127 8388608 16515072 1152939097061330944 8388608=P [(0,184),(1,125),(6,326),(7,220),(12,142),(13,95)]):=b (ci (.c s41 (.c s51 .n)) (by decide +kernel) (by decide +kernel))
theorem cert_0_2 : q7 0 2 = P [(0,2430), (1,1799), (6,4746), (7,3594), (12,2698), (13,2141), (18,382), (19,346)] := cw (.c s27 (.c s31 (.c s35 (.c s36 (.c s40 (.c s52 .n)))))) (by decide +kernel) (by decide +kernel)
def s53:B (S 0 3 126 266240 266240 281483566776322 0=P [(0,78),(1,63),(6,169),(7,137),(12,109),(13,90),(18,19),(19,17),(24,1),(25,1)]):=b (by decide +kernel)
def s54:B (S 0 3 126 786432 790528 5066626891382802 0=P [(0,330),(1,214),(6,929),(7,626),(12,906),(13,648),(18,345),(19,274),(24,38),(25,38)]):=b (by decide +kernel)
def s55:B (S 0 3 125 1090781184 1091309568 844437815230467 0=P [(0,44),(1,44),(6,97),(7,97),(12,66),(13,66),(18,13),(19,13)]):=b (by decide +kernel)
def s56:B (S 0 3 125 2164523008 3238793216 5348106163126291 2147483648=P [(0,60),(1,57),(6,139),(7,128),(12,102),(13,89),(18,23),(19,18)]):=b (by decide +kernel)
def s57:B (S 0 3 125 4312006656 7533760512 77406799729459475 4294967296=P [(0,46),(1,16),(6,111),(7,32),(12,85),(13,16),(18,20)]):=b (by decide +kernel)
def s58:B (S 0 3 125 8606973952 16123695104 1230064417519046930 8589934592=P [(0,119),(1,98),(6,261),(7,212),(12,166),(13,130),(18,24),(19,16)]):=b (by decide +kernel)
def s59:B (S 0 3 125 17196908544 33303564288 1225560749171151106 17179869184=P [(0,27),(1,20),(6,71),(7,52),(12,61),(13,44),(18,17),(19,12)]):=b (by decide +kernel)
def s60:B (S 0 3 125 34376777728 67663302656 1153502055604817922 34359738368=P [(0,18),(1,9),(6,34),(7,18),(12,16),(13,9)]):=b (by decide +kernel)
def s61:B (S 0 3 126 17039360 17567744 562958543486978 0=P [(0,314),(1,244),(6,713),(7,539),(12,496),(13,354),(18,97),(19,59)]):=b (cw (.c s55 (.c s56 (.c s57 (.c s58 (.c s59 (.c s60 .n)))))) (by decide +kernel) (by decide +kernel))
def s62:B (S 0 3 127 262144 262144 281479271743489 262144=P [(0,722),(1,521),(6,1811),(7,1302),(12,1511),(13,1092),(18,461),(19,350),(24,39),(25,39)]):=b (ci (.c s53 (.c s54 (.c s61 .n))) (by decide +kernel) (by decide +kernel))
def s63:B (S 0 3 126 532480 794624 4785220635197474 0=P [(0,105),(1,90),(6,234),(7,200),(12,163),(13,140),(18,37),(19,33),(24,3),(25,3)]):=b (by decide +kernel)
def s64:B (S 0 3 126 1572864 1843200 81628988805611810 0=P [(0,188),(1,176),(6,567),(7,529),(12,606),(13,566),(18,263),(19,249),(24,36),(25,36)]):=b (by decide +kernel)
def s65:B (S 0 3 126 34078720 35397632 9570295239278626 0=P [(0,291),(1,267),(6,647),(7,587),(12,435),(13,387),(18,79),(19,67)]):=b (by decide +kernel)
def s66:B (S 0 3 127 524288 786432 4785147619639313 524288=P [(0,584),(1,533),(6,1448),(7,1316),(12,1204),(13,1093),(18,379),(19,349),(24,39),(25,39)]):=b (ci (.c s63 (.c s64 (.c s65 .n))) (by decide +kernel) (by decide +kernel))
def s67:B (S 0 3 126 1064960 1851392 76845013729935906 0=P [(0,83),(1,50),(6,173),(7,100),(12,102),(13,54),(18,12),(19,4)]):=b (by decide +kernel)
def s68:B (S 0 3 126 3145728 3948544 1306345300161532449 0=P [(0,126),(1,14),(6,335),(7,31),(12,292),(13,20),(18,83),(19,3)]):=b (by decide +kernel)
def s69:B (S 0 3 126 68157440 71057408 153687682371944994 0=P [(0,235),(1,219),(6,521),(7,484),(12,345),(13,319),(18,59),(19,54)]):=b (by decide +kernel)
def s70:B (S 0 3 127 1048576 1835008 76843841185972497 1048576=P [(0,444),(1,283),(6,1029),(7,615),(12,739),(13,393),(18,154),(19,61)]):=b (ci (.c s67 (.c s68 (.c s69 .n))) (by decide +kernel) (by decide +kernel))
def s71:B (S 0 3 127 2097152 3932160 1229501458975559952 2097152=P [(0,403),(1,354),(6,1024),(7,909),(12,877),(13,793),(18,289),(19,271),(24,33),(25,33)]):=b (by decide +kernel)
def s72:B (S 0 3 126 4259840 8192000 1225016482610553344 0=P [(0,79),(1,66),(6,185),(7,155),(12,136),(13,115),(18,33),(19,29),(24,3),(25,3)]):=b (by decide +kernel)
def s73:B (S 0 3 126 12582912 16580608 2377936887688995072 0=P [(0,185),(1,114),(6,553),(7,367),(12,581),(13,422),(18,243),(19,199),(24,30),(25,30)]):=b (by decide +kernel)
def s74:B (S 0 3 126 272629760 285016064 2449995581255328256 0=P [(0,197),(1,177),(6,441),(7,392),(12,298),(13,260),(18,54),(19,45)]):=b (by decide +kernel)
def s75:B (S 0 3 127 4194304 8126464 1224997790627664128 4194304=P [(0,461),(1,357),(6,1179),(7,914),(12,1015),(13,797),(18,330),(19,273),(24,33),(25,33)]):=b (ci (.c s72 (.c s73 (.c s74 .n))) (by decide +kernel) (by decide +kernel))
def s76:B (S 0 3 126 8519680 16646144 1152956689515814912 0=P [(0,48),(1,37),(6,101),(7,77),(12,58),(13,43),(18,5),(19,3)]):=b (by decide +kernel)
def s77:B (S 0 3 125 1619001344 1627258880 2306159673394405377 1073741824=P [(0,44),(1,24),(6,107),(7,58),(12,84),(13,44),(18,21),(19,10)]):=b (by decide +kernel)
def s78:B (S 0 3 125 2692743168 3774742528 2310663341742301201 2147483648=P [(0,29),(1,29),(6,71),(7,71),(12,56),(13,56),(18,14),(19,14)]):=b (by decide +kernel)
def s79:B (S 0 3 125 4840226816 8069709824 2382722035308634385 4294967296=P [(0,105),(1,80),(6,223),(7,157),(12,134),(13,77),(18,16)]):=b (by decide +kernel)
def s80:B (S 0 3 125 9135194112 16659644416 3535379653098221840 8589934592=P [(0,14),(1,12),(6,36),(7,32),(12,30),(13,28),(18,8),(19,8)]):=b (by decide +kernel)
def s81:B (S 0 3 125 17725128704 33839513600 3530875984750326016 17179869184=P [(0,13),(1,13),(6,31),(7,31),(12,23),(13,23),(18,5),(19,5)]):=b (by decide +kernel)
def s82:B (S 0 3 125 34904997888 68199251968 3458817291183992832 0=P [(0,5),(1,5),(6,10),(7,10),(12,5),(13,5)]):=b (by decide +kernel)
def s83:B (S 0 3 126 545259520 553517056 2305878194122661888 0=P [(0,210),(1,163),(6,478),(7,359),(12,332),(13,233),(18,64),(19,37)]):=b (cw (.c s77 (.c s78 (.c s79 (.c s80 (.c s81 (.c s82 .n)))))) (by decide +kernel) (by decide +kernel))
def s84:B (S 0 3 127 8388608 16515072 1152939097061330944 8388608=P [(0,258),(1,200),(6,579),(7,436),(12,390),(13,276),(18,69),(19,40)]):=b (ci (.c s76 (.c s83 .n)) (by decide +kernel) (by decide +kernel))
theorem cert_0_3 : q7 0 3 = P [(0,2872), (1,2248), (6,7070), (7,5492), (12,5736), (13,4444), (18,1682), (19,1344), (24,144), (25,144)] := cw (.c s62 (.c s66 (.c s70 (.c s71 (.c s75 (.c s84 .n)))))) (by decide +kernel) (by decide +kernel)
def s85:B (S 0 4 126 266240 266240 281483566776322 0=P [(0,37),(1,33),(6,105),(7,93),(12,101),(13,89),(18,35),(19,31),(24,2),(25,2)]):=b (by decide +kernel)
def s86:B (S 0 4 126 786432 790528 5066626891382802 0=P [(0,217),(1,159),(6,723),(7,535),(12,878),(13,662),(18,464),(19,364),(24,101),(25,87),(30,9),(31,9)]):=b (by decide +kernel)
def s87:B (S 0 4 125 1090781184 1091309568 844437815230467 0=P [(0,33),(1,33),(6,89),(7,89),(12,82),(13,82),(18,29),(19,29),(24,3),(25,3)]):=b (by decide +kernel)
def s88:B (S 0 4 125 2164523008 3238793216 5348106163126291 2147483648=P [(0,73),(1,73),(6,201),(7,200),(12,187),(13,184),(18,63),(19,60),(24,4),(25,3)]):=b (by decide +kernel)
def s89:B (S 0 4 125 4312006656 7533760512 77406799729459475 4294967296=P [(0,46),(1,34),(6,126),(7,84),(12,118),(13,66),(18,42),(19,16),(24,4)]):=b (by decide +kernel)
def s90:B (S 0 4 125 8606973952 16123695104 1230064417519046930 8589934592=P [(0,130),(1,123),(6,384),(7,361),(12,385),(13,358),(18,138),(19,125),(24,7),(25,5)]):=b (by decide +kernel)
def s91:B (S 0 4 125 17196908544 33303564288 1225560749171151106 17179869184=P [(0,11),(1,9),(6,36),(7,30),(12,42),(13,36),(18,20),(19,18),(24,3),(25,3)]):=b (by decide +kernel)
def s92:B (S 0 4 125 34376777728 67663302656 1153502055604817922 34359738368=P [(0,32),(1,9),(6,90),(7,27),(12,84),(13,27),(18,26),(19,9)]):=b (by decide +kernel)
def s93:B (S 0 4 126 17039360 17567744 562958543486978 0=P [(0,325),(1,281),(6,926),(7,791),(12,898),(13,753),(18,318),(19,257),(24,21),(25,14)]):=b (cw (.c s87 (.c s88 (.c s89 (.c s90 (.c s91 (.c s92 .n)))))) (by decide +kernel) (by decide +kernel))
def s94:B (S 0 4 127 262144 262144 281479271743489 262144=P [(0,579),(1,473),(6,1754),(7,1419),(12,1877),(13,1504),(18,817),(19,652),(24,124),(25,103),(30,9),(31,9)]):=b (ci (.c s85 (.c s86 (.c s93 .n))) (by decide +kernel) (by decide +kernel))
def s95:B (S 0 4 126 532480 794624 4785220635197474 0=P [(0,50),(1,46),(6,138),(7,126),(12,128),(13,116),(18,42),(19,38),(24,2),(25,2)]):=b (by decide +kernel)
def s96:B (S 0 4 126 1572864 1843200 81628988805611810 0=P [(0,143),(1,138),(6,491),(7,470),(12,626),(13,593),(18,360),(19,337),(24,91),(25,85),(30,9),(31,9)]):=b (by decide +kernel)
def s97:B (S 0 4 126 34078720 35397632 9570295239278626 0=P [(0,305),(1,290),(6,856),(7,809),(12,817),(13,766),(18,286),(19,265),(24,20),(25,18)]):=b (by decide +kernel)
def s98:B (S 0 4 127 524288 786432 4785147619639313 524288=P [(0,498),(1,474),(6,1485),(7,1405),(12,1571),(13,1475),(18,688),(19,640),(24,113),(25,105),(30,9),(31,9)]):=b (ci (.c s95 (.c s96 (.c s97 .n))) (by decide +kernel) (by decide +kernel))
def s99:B (S 0 4 127 1048576 1835008 76843841185972497 1048576=P [(0,395),(1,296),(6,1150),(7,830),(12,1153),(13,786),(18,436),(19,266),(24,38),(25,14)]):=b (by decide +kernel)
def s100:B (S 0 4 127 2097152 3932160 1229501458975559952 2097152=P [(0,385),(1,357),(6,1171),(7,1084),(12,1274),(13,1178),(18,584),(19,541),(24,105),(25,99),(30,9),(31,9)]):=b (by decide +kernel)
def s101:B (S 0 4 126 4259840 8192000 1225016482610553344 0=P [(0,40),(1,36),(6,113),(7,101),(12,108),(13,96),(18,37),(19,33),(24,2),(25,2)]):=b (by decide +kernel)
def s102:B (S 0 4 126 12582912 16580608 2377936887688995072 0=P [(0,142),(1,99),(6,492),(7,355),(12,633),(13,480),(18,367),(19,300),(24,93),(25,85),(30,9),(31,9)]):=b (by decide +kernel)
def s103:B (S 0 4 126 272629760 285016064 2449995581255328256 0=P [(0,234),(1,219),(6,654),(7,607),(12,622),(13,571),(18,218),(19,197),(24,16),(25,14)]):=b (by decide +kernel)
def s104:B (S 0 4 127 4194304 8126464 1224997790627664128 4194304=P [(0,416),(1,354),(6,1259),(7,1063),(12,1363),(13,1147),(18,622),(19,530),(24,111),(25,101),(30,9),(31,9)]):=b (ci (.c s101 (.c s102 (.c s103 .n))) (by decide +kernel) (by decide +kernel))
def s105:B (S 0 4 126 8519680 16646144 1152956689515814912 0=P [(0,25),(1,21),(6,70),(7,58),(12,65),(13,53),(18,20),(19,16)]):=b (by decide +kernel)
def s106:B (S 0 4 125 1619001344 1627258880 2306159673394405377 1073741824=P [(0,55),(1,32),(6,153),(7,84),(12,145),(13,74),(18,51),(19,24),(24,4),(25,2)]):=b (by decide +kernel)
def s107:B (S 0 4 125 2692743168 3774742528 2310663341742301201 2147483648=P [(0,33),(1,33),(6,86),(7,86),(12,77),(13,77),(18,28),(19,28),(24,4),(25,4)]):=b (by decide +kernel)
def s108:B (S 0 4 125 4840226816 8069709824 2382722035308634385 4294967296=P [(0,120),(1,109),(6,350),(7,313),(12,344),(13,299),(18,118),(19,95),(24,4)]):=b (by decide +kernel)
def s109:B (S 0 4 125 9135194112 16659644416 3535379653098221840 8589934592=P [(0,7),(1,7),(6,23),(7,23),(12,27),(13,27),(18,13),(19,13),(24,2),(25,2)]):=b (by decide +kernel)
def s110:B (S 0 4 125 17725128704 33839513600 3530875984750326016 17179869184=P [(0,24),(1,24),(6,70),(7,70),(12,70),(13,70),(18,26),(19,26),(24,2),(25,2)]):=b (by decide +kernel)
def s111:B (S 0 4 125 34904997888 68199251968 3458817291183992832 0=P [(0,5),(1,5),(6,12),(7,12),(12,9),(13,9),(18,2),(19,2)]):=b (by decide +kernel)
def s112:B (S 0 4 126 545259520 553517056 2305878194122661888 0=P [(0,244),(1,210),(6,694),(7,588),(12,672),(13,556),(18,238),(19,188),(24,16),(25,10)]):=b (cw (.c s106 (.c s107 (.c s108 (.c s109 (.c s110 (.c s111 .n)))))) (by decide +kernel) (by decide +kernel))
def s113:B (S 0 4 127 8388608 16515072 1152939097061330944 8388608=P [(0,269),(1,231),(6,764),(7,646),(12,737),(13,609),(18,258),(19,204),(24,16),(25,10)]):=b (ci (.c s105 (.c s112 .n)) (by decide +kernel) (by decide +kernel))
theorem cert_0_4 : q7 0 4 = P [(0,2542), (1,2185), (6,7583), (7,6447), (12,7975), (13,6699), (18,3405), (19,2833), (24,507), (25,432), (30,36), (31,36)] := cw (.c s94 (.c s98 (.c s99 (.c s100 (.c s104 (.c s113 .n)))))) (by decide +kernel) (by decide +kernel)
def s114:B (S 0 5 126 266240 266240 281483566776322 0=P [(0,9),(1,9),(6,31),(7,31),(12,39),(13,39),(18,21),(19,21),(24,4),(25,4)]):=b (by decide +kernel)
def s115:B (S 0 5 126 786432 790528 5066626891382802 0=P [(0,104),(1,88),(6,410),(7,346),(12,606),(13,510),(18,398),(19,334),(24,98),(25,82)]):=b (by decide +kernel)
def s116:B (S 0 5 126 17039360 17567744 562958543486978 0=P [(0,212),(1,195),(6,708),(7,638),(12,866),(13,758),(18,456),(19,382),(24,86),(25,67)]):=b (by decide +kernel)
def s117:B (S 0 5 127 262144 262144 281479271743489 262144=P [(0,325),(1,292),(6,1149),(7,1015),(12,1511),(13,1307),(18,875),(19,737),(24,188),(25,153)]):=b (ci (.c s114 (.c s115 (.c s116 .n))) (by decide +kernel) (by decide +kernel))
def s118:B (S 0 5 126 532480 794624 4785220635197474 0=P [(0,14),(1,14),(6,48),(7,48),(12,60),(13,60),(18,32),(19,32),(24,6),(25,6)]):=b (by decide +kernel)
def s119:B (S 0 5 126 1572864 1843200 81628988805611810 0=P [(0,84),(1,84),(6,330),(7,330),(12,486),(13,486),(18,318),(19,318),(24,78),(25,78)]):=b (by decide +kernel)
def s120:B (S 0 5 126 34078720 35397632 9570295239278626 0=P [(0,214),(1,210),(6,705),(7,689),(12,846),(13,822),(18,433),(19,417),(24,78),(25,74)]):=b (by decide +kernel)
def s121:B (S 0 5 127 524288 786432 4785147619639313 524288=P [(0,312),(1,308),(6,1083),(7,1067),(12,1392),(13,1368),(18,783),(19,767),(24,162),(25,158)]):=b (ci (.c s118 (.c s119 (.c s120 .n))) (by decide +kernel) (by decide +kernel))
def s122:B (S 0 5 127 1048576 1835008 76843841185972497 1048576=P [(0,236),(1,198),(6,803),(7,649),(12,1007),(13,773),(18,549),(19,391),(24,109),(25,69)]):=b (by decide +kernel)
def s123:B (S 0 5 127 2097152 3932160 1229501458975559952 2097152=P [(0,255),(1,249),(6,886),(7,864),(12,1142),(13,1112),(18,646),(19,628),(24,135),(25,131)]):=b (by decide +kernel)
def s124:B (S 0 5 126 4259840 8192000 1225016482610553344 0=P [(0,14),(1,14),(6,48),(7,48),(12,60),(13,60),(18,32),(19,32),(24,6),(25,6)]):=b (by decide +kernel)
def s125:B (S 0 5 126 12582912 16580608 2377936887688995072 0=P [(0,82),(1,66),(6,324),(7,260),(12,480),(13,384),(18,316),(19,252),(24,78),(25,62)]):=b (by decide +kernel)
def s126:B (S 0 5 126 272629760 285016064 2449995581255328256 0=P [(0,186),(1,182),(6,613),(7,597),(12,738),(13,714),(18,381),(19,365),(24,70),(25,66)]):=b (by decide +kernel)
def s127:B (S 0 5 127 4194304 8126464 1224997790627664128 4194304=P [(0,282),(1,262),(6,985),(7,905),(12,1278),(13,1158),(18,729),(19,649),(24,154),(25,134)]):=b (ci (.c s124 (.c s125 (.c s126 .n))) (by decide +kernel) (by decide +kernel))
def s128:B (S 0 5 126 8519680 16646144 1152956689515814912 0=P [(0,7),(1,7),(6,23),(7,23),(12,27),(13,27),(18,13),(19,13),(24,2),(25,2)]):=b (by decide +kernel)
def s129:B (S 0 5 126 545259520 553517056 2305878194122661888 0=P [(0,181),(1,166),(6,607),(7,545),(12,749),(13,653),(18,401),(19,335),(24,78),(25,61)]):=b (by decide +kernel)
def s130:B (S 0 5 127 8388608 16515072 1152939097061330944 8388608=P [(0,188),(1,173),(6,630),(7,568),(12,776),(13,680),(18,414),(19,348),(24,80),(25,63)]):=b (ci (.c s128 (.c s129 .n)) (by decide +kernel) (by decide +kernel))
theorem cert_0_5 : q7 0 5 = P [(0,1598), (1,1482), (6,5536), (7,5068), (12,7106), (13,6398), (18,3996), (19,3520), (24,828), (25,708)] := cw (.c s117 (.c s121 (.c s122 (.c s123 (.c s127 (.c s130 .n)))))) (by decide +kernel) (by decide +kernel)
def s131:B (S 0 6 126 266240 266240 281483566776322 0=P [(0,1),(1,1),(6,4),(7,4),(12,6),(13,6),(18,4),(19,4),(24,1),(25,1)]):=b (by decide +kernel)
def s132:B (S 0 6 126 786432 790528 5066626891382802 0=P [(0,28),(1,28),(6,136),(7,136),(12,264),(13,264),(18,256),(19,256),(24,124),(25,124),(30,24),(31,24)]):=b (by decide +kernel)
def s133:B (S 0 6 126 17039360 17567744 562958543486978 0=P [(0,114),(1,113),(6,433),(7,426),(12,633),(13,615),(18,441),(19,419),(24,145),(25,132),(30,18),(31,15)]):=b (by decide +kernel)
def s134:B (S 0 6 127 262144 262144 281479271743489 262144=P [(0,143),(1,142),(6,573),(7,566),(12,903),(13,885),(18,701),(19,679),(24,270),(25,257),(30,42),(31,39)]):=b (ci (.c s131 (.c s132 (.c s133 .n))) (by decide +kernel) (by decide +kernel))
def s135:B (S 0 6 127 524288 786432 4785147619639313 524288=P [(0,146),(1,146),(6,584),(7,584),(12,918),(13,918),(18,710),(19,710),(24,272),(25,272),(30,42),(31,42)]):=b (by decide +kernel)
def s136:B (S 0 6 127 1048576 1835008 76843841185972497 1048576=P [(0,116),(1,112),(6,444),(7,422),(12,657),(13,609),(18,467),(19,415),(24,159),(25,131),(30,21),(31,15)]):=b (by decide +kernel)
def s137:B (S 0 6 127 2097152 3932160 1229501458975559952 2097152=P [(0,132),(1,132),(6,526),(7,526),(12,825),(13,825),(18,639),(19,639),(24,247),(25,247),(30,39),(31,39)]):=b (by decide +kernel)
def s138:B (S 0 6 127 4194304 8126464 1224997790627664128 4194304=P [(0,136),(1,136),(6,544),(7,544),(12,858),(13,858),(18,670),(19,670),(24,262),(25,262),(30,42),(31,42)]):=b (by decide +kernel)
def s139:B (S 0 6 127 8388608 16515072 1152939097061330944 8388608=P [(0,103),(1,102),(6,389),(7,382),(12,567),(13,549),(18,397),(19,375),(24,134),(25,121),(30,18),(31,15)]):=b (by decide +kernel)
theorem cert_0_6 : q7 0 6 = P [(0,776), (1,770), (6,3060), (7,3024), (12,4728), (13,4644), (18,3584), (19,3488), (24,1344), (25,1290), (30,204), (31,192)] := cw (.c s134 (.c s135 (.c s136 (.c s137 (.c s138 (.c s139 .n)))))) (by decide +kernel) (by decide +kernel)
def s140:B (S 0 7 126 266240 266240 281483566776322 0=0):=b (by decide +kernel)
def s141:B (S 0 7 126 786432 790528 5066626891382802 0=0):=b (by decide +kernel)
def s142:B (S 0 7 126 17039360 17567744 562958543486978 0=P [(0,42),(1,42),(6,168),(7,168),(12,252),(13,252),(18,168),(19,168),(24,42),(25,42)]):=b (by decide +kernel)
def s143:B (S 0 7 127 262144 262144 281479271743489 262144=P [(0,42),(1,42),(6,168),(7,168),(12,252),(13,252),(18,168),(19,168),(24,42),(25,42)]):=b (ci (.c s140 (.c s141 (.c s142 .n))) (by decide +kernel) (by decide +kernel))
def s144:B (S 0 7 127 524288 786432 4785147619639313 524288=P [(0,42),(1,42),(6,168),(7,168),(12,252),(13,252),(18,168),(19,168),(24,42),(25,42)]):=b (by decide +kernel)
def s145:B (S 0 7 127 1048576 1835008 76843841185972497 1048576=P [(0,42),(1,42),(6,168),(7,168),(12,252),(13,252),(18,168),(19,168),(24,42),(25,42)]):=b (by decide +kernel)
def s146:B (S 0 7 127 2097152 3932160 1229501458975559952 2097152=P [(0,42),(1,42),(6,168),(7,168),(12,252),(13,252),(18,168),(19,168),(24,42),(25,42)]):=b (by decide +kernel)
def s147:B (S 0 7 127 4194304 8126464 1224997790627664128 4194304=P [(0,42),(1,42),(6,168),(7,168),(12,252),(13,252),(18,168),(19,168),(24,42),(25,42)]):=b (by decide +kernel)
def s148:B (S 0 7 127 8388608 16515072 1152939097061330944 8388608=P [(0,42),(1,42),(6,168),(7,168),(12,252),(13,252),(18,168),(19,168),(24,42),(25,42)]):=b (by decide +kernel)
theorem cert_0_7 : q7 0 7 = P [(0,252), (1,252), (6,1008), (7,1008), (12,1512), (13,1512), (18,1008), (19,1008), (24,252), (25,252)] := cw (.c s143 (.c s144 (.c s145 (.c s146 (.c s147 (.c s148 .n)))))) (by decide +kernel) (by decide +kernel)
def s149:B (S 0 8 126 266240 266240 281483566776322 0=0):=b (by decide +kernel)
def s150:B (S 0 8 126 786432 790528 5066626891382802 0=0):=b (by decide +kernel)
def s151:B (S 0 8 126 17039360 17567744 562958543486978 0=P [(0,15),(1,15),(6,75),(7,75),(12,150),(13,150),(18,150),(19,150),(24,75),(25,75),(30,15),(31,15)]):=b (by decide +kernel)
def s152:B (S 0 8 127 262144 262144 281479271743489 262144=P [(0,15),(1,15),(6,75),(7,75),(12,150),(13,150),(18,150),(19,150),(24,75),(25,75),(30,15),(31,15)]):=b (ci (.c s149 (.c s150 (.c s151 .n))) (by decide +kernel) (by decide +kernel))
def s153:B (S 0 8 127 524288 786432 4785147619639313 524288=P [(0,15),(1,15),(6,75),(7,75),(12,150),(13,150),(18,150),(19,150),(24,75),(25,75),(30,15),(31,15)]):=b (by decide +kernel)
def s154:B (S 0 8 127 1048576 1835008 76843841185972497 1048576=P [(0,15),(1,15),(6,75),(7,75),(12,150),(13,150),(18,150),(19,150),(24,75),(25,75),(30,15),(31,15)]):=b (by decide +kernel)
def s155:B (S 0 8 127 2097152 3932160 1229501458975559952 2097152=P [(0,15),(1,15),(6,75),(7,75),(12,150),(13,150),(18,150),(19,150),(24,75),(25,75),(30,15),(31,15)]):=b (by decide +kernel)
def s156:B (S 0 8 127 4194304 8126464 1224997790627664128 4194304=P [(0,15),(1,15),(6,75),(7,75),(12,150),(13,150),(18,150),(19,150),(24,75),(25,75),(30,15),(31,15)]):=b (by decide +kernel)
def s157:B (S 0 8 127 8388608 16515072 1152939097061330944 8388608=P [(0,15),(1,15),(6,75),(7,75),(12,150),(13,150),(18,150),(19,150),(24,75),(25,75),(30,15),(31,15)]):=b (by decide +kernel)
theorem cert_0_8 : q7 0 8 = P [(0,90), (1,90), (6,450), (7,450), (12,900), (13,900), (18,900), (19,900), (24,450), (25,450), (30,90), (31,90)] := cw (.c s152 (.c s153 (.c s154 (.c s155 (.c s156 (.c s157 .n)))))) (by decide +kernel) (by decide +kernel)
def s158:B (S 1 1 126 2113536 2113536 281483566776322 0=P [(0,138),(1,165),(2,31),(6,123),(7,142),(8,23),(12,2),(13,4),(14,2)]):=b (by decide +kernel)
def s159:B (S 1 1 126 6291456 6307840 5066626891382802 0=P [(0,135),(1,146),(2,36),(6,233),(7,256),(8,72),(12,98),(13,110),(14,36)]):=b (by decide +kernel)
def s160:B (S 1 1 126 270532608 274743296 562958543486977 0=P [(0,115),(1,129),(2,17),(6,108),(7,122),(8,17)]):=b (by decide +kernel)
def s161:B (S 1 1 127 2097152 2097152 281479271743489 2097152=P [(0,388),(1,440),(2,84),(6,464),(7,520),(8,112),(12,100),(13,114),(14,38)]):=b (ci (.c s158 (.c s159 (.c s160 .n))) (by decide +kernel) (by decide +kernel))
def s162:B (S 1 1 126 4227072 6324224 4785220635197474 0=P [(0,111),(1,140),(2,34),(6,102),(7,123),(8,26),(12,5),(13,7),(14,2)]):=b (by decide +kernel)
def s163:B (S 1 1 126 12582912 14712832 81628988805611810 0=P [(0,79),(1,117),(2,38),(6,142),(7,218),(8,76),(12,63),(13,101),(14,38)]):=b (by decide +kernel)
def s164:B (S 1 1 126 541065216 551583744 9570295239278609 0=P [(0,90),(1,105),(2,20),(6,86),(7,101),(8,20)]):=b (by decide +kernel)
def s165:B (S 1 1 127 4194304 6291456 4785147619639313 4194304=P [(0,280),(1,362),(2,92),(6,330),(7,442),(8,122),(12,68),(13,108),(14,40)]):=b (ci (.c s162 (.c s163 (.c s164 .n))) (by decide +kernel) (by decide +kernel))
def s166:B (S 1 1 127 8388608 14680064 76843841185972497 8388608=P [(0,233),(1,252),(2,38),(6,264),(7,266),(8,30),(12,53),(13,44)]):=b (by decide +kernel)
def s167:B (S 1 1 127 16777216 31457280 1229782938247303441 16777216=P [(0,168),(1,252),(2,84),(6,204),(7,280),(8,76),(12,44),(13,44)]):=b (by decide +kernel)
def s168:B (S 1 1 127 33554432 65011712 1229501458975559952 33554432=P [(0,114),(1,143),(2,31),(6,174),(7,226),(8,54),(12,63),(13,89),(14,26)]):=b (by decide +kernel)
def s169:B (S 1 1 126 67633152 132644864 1225016482610553344 0=P [(0,51),(1,58),(2,12),(6,50),(7,51),(8,8),(12,4),(13,3),(14,1)]):=b (by decide +kernel)
def s170:B (S 1 1 126 201326592 266862592 2377936887688995072 0=P [(0,66),(1,75),(2,23),(6,117),(7,135),(8,46),(12,51),(13,60),(14,23)]):=b (by decide +kernel)
def s171:B (S 1 1 126 8657043456 8856797184 2449995581255323904 0=P [(0,37),(1,40),(2,6),(6,37),(7,40),(8,6)]):=b (by decide +kernel)
def s172:B (S 1 1 127 67108864 132120576 1224997790627664128 67108864=P [(0,154),(1,173),(2,41),(6,204),(7,226),(8,60),(12,55),(13,63),(14,24)]):=b (ci (.c s169 (.c s170 (.c s171 .n))) (by decide +kernel) (by decide +kernel))
def s173:B (S 1 1 126 135266304 267386880 1152956689515814912 0=P [(0,53),(1,62),(2,9),(6,48),(7,52),(8,4)]):=b (by decide +kernel)
def s174:B (S 1 1 126 17314086912 17447256064 2305878194122657792 0=P [(0,48),(1,52),(2,4),(6,48),(7,52),(8,4)]):=b (by decide +kernel)
def s175:B (S 1 1 127 134217728 266338304 1152939097061330944 134217728=P [(0,101),(1,114),(2,13),(6,96),(7,104),(8,8)]):=b (ci (.c s173 (.c s174 .n)) (by decide +kernel) (by decide +kernel))
theorem cert_1_1 : q7 1 1 = P [(0,1438), (1,1736), (2,383), (6,1736), (7,2064), (8,462), (12,383), (13,462), (14,128)] := cw (.c s161 (.c s165 (.c s166 (.c s167 (.c s168 (.c s172 (.c s175 .n))))))) (by decide +kernel) (by decide +kernel)
def s176:B (S 1 2 126 2113536 2113536 281483566776322 0=P [(0,55),(1,60),(2,5),(6,79),(7,87),(8,8),(12,25),(13,29),(14,4),(18,1),(19,2),(20,1)]):=b (by decide +kernel)
def s177:B (S 1 2 126 6291456 6307840 5066626891382802 0=P [(0,110),(1,115),(2,18),(6,251),(7,261),(8,49),(12,185),(13,190),(14,44),(18,44),(19,44),(20,13)]):=b (by decide +kernel)
def s178:B (S 1 2 126 270532608 274743296 562958543486978 0=P [(0,101),(1,140),(2,39),(6,170),(7,245),(8,75),(12,69),(13,105),(14,36)]):=b (by decide +kernel)
def s179:B (S 1 2 127 2097152 2097152 281479271743489 2097152=P [(0,266),(1,315),(2,62),(6,500),(7,593),(8,132),(12,279),(13,324),(14,84),(18,45),(19,46),(20,14)]):=b (ci (.c s176 (.c s177 (.c s178 .n))) (by decide +kernel) (by decide +kernel))
def s180:B (S 1 2 127 4194304 6291456 4785147619639313 4194304=P [(0,187),(1,250),(2,63),(6,334),(7,465),(8,131),(12,165),(13,247),(14,82),(18,18),(19,32),(20,14)]):=b (by decide +kernel)
def s181:B (S 1 2 127 8388608 14680064 76843841185972497 8388608=P [(0,145),(1,179),(2,41),(6,268),(7,323),(8,76),(12,144),(13,158),(14,35),(18,21),(19,14)]):=b (by decide +kernel)
def s182:B (S 1 2 127 16777216 31457280 1229782938247303441 16777216=P [(0,127),(1,217),(2,90),(6,265),(7,445),(8,180),(12,152),(13,242),(14,90),(18,14),(19,14)]):=b (by decide +kernel)
def s183:B (S 1 2 127 33554432 65011712 1229501458975559952 33554432=P [(0,87),(1,121),(2,34),(6,181),(7,261),(8,80),(12,119),(13,179),(14,60),(18,25),(19,39),(20,14)]):=b (by decide +kernel)
def s184:B (S 1 2 127 67108864 132120576 1224997790627664128 67108864=P [(0,134),(1,157),(2,35),(6,277),(7,322),(8,81),(12,176),(13,200),(14,60),(18,33),(19,35),(20,14)]):=b (by decide +kernel)
def s185:B (S 1 2 126 135266304 267386880 1152956689515814912 0=P [(0,29),(1,30),(2,1),(6,45),(7,46),(8,1),(12,16),(13,16)]):=b (by decide +kernel)
def s186:B (S 1 2 126 17314086912 17447256064 2305878194122661888 0=P [(0,60),(1,81),(2,21),(6,100),(7,141),(8,41),(12,40),(13,60),(14,20)]):=b (by decide +kernel)
def s187:B (S 1 2 127 134217728 266338304 1152939097061330944 134217728=P [(0,89),(1,111),(2,22),(6,145),(7,187),(8,42),(12,56),(13,76),(14,20)]):=b (ci (.c s185 (.c s186 .n)) (by decide +kernel) (by decide +kernel))
theorem cert_1_2 : q7 1 2 = P [(0,1035), (1,1350), (2,347), (6,1970), (7,2596), (8,722), (12,1091), (13,1426), (14,431), (18,156), (19,180), (20,56)] := cw (.c s179 (.c s180 (.c s181 (.c s182 (.c s183 (.c s184 (.c s187 .n))))))) (by decide +kernel) (by decide +kernel)
def s188:B (S 1 3 126 2113536 2113536 281483566776322 0=P [(0,23),(1,27),(2,4),(6,45),(7,53),(8,8),(12,24),(13,28),(14,4),(18,2),(19,2)]):=b (by decide +kernel)
def s189:B (S 1 3 126 6291456 6307840 5066626891382802 0=P [(0,41),(1,46),(2,7),(6,113),(7,126),(8,21),(12,110),(13,119),(14,21),(18,44),(19,43),(20,7),(24,6),(25,4)]):=b (by decide +kernel)
def s190:B (S 1 3 126 270532608 274743296 562958543486978 0=P [(0,70),(1,89),(2,19),(6,151),(7,189),(8,38),(12,96),(13,115),(14,19),(18,15),(19,15)]):=b (by decide +kernel)
def s191:B (S 1 3 127 2097152 2097152 281479271743489 2097152=P [(0,134),(1,162),(2,30),(6,309),(7,368),(8,67),(12,230),(13,262),(14,44),(18,61),(19,60),(20,7),(24,6),(25,4)]):=b (ci (.c s188 (.c s189 (.c s190 .n))) (by decide +kernel) (by decide +kernel))
def s192:B (S 1 3 127 4194304 6291456 4785147619639313 4194304=P [(0,116),(1,148),(2,32),(6,258),(7,329),(8,71),(12,169),(13,215),(14,46),(18,27),(19,34),(20,7)]):=b (by decide +kernel)
def s193:B (S 1 3 127 8388608 14680064 76843841185972497 8388608=P [(0,96),(1,117),(2,23),(6,223),(7,261),(8,46),(12,168),(13,179),(14,23),(18,45),(19,37),(24,4),(25,2)]):=b (by decide +kernel)
def s194:B (S 1 3 127 16777216 31457280 1229782938247303441 16777216=P [(0,74),(1,112),(2,38),(6,197),(7,293),(8,96),(12,174),(13,252),(14,78),(18,53),(19,73),(20,20),(24,2),(25,2)]):=b (by decide +kernel)
def s195:B (S 1 3 127 33554432 65011712 1229501458975559952 33554432=P [(0,62),(1,88),(2,26),(6,142),(7,199),(8,57),(12,103),(13,139),(14,36),(18,25),(19,30),(20,5),(24,2),(25,2)]):=b (by decide +kernel)
def s196:B (S 1 3 127 67108864 132120576 1224997790627664128 67108864=P [(0,104),(1,130),(2,28),(6,233),(7,286),(8,61),(12,160),(13,186),(14,38),(18,35),(19,32),(20,5),(24,4),(25,2)]):=b (by decide +kernel)
def s197:B (S 1 3 127 134217728 266338304 1152939097061330944 134217728=P [(0,72),(1,93),(2,21),(6,154),(7,196),(8,42),(12,96),(13,117),(14,21),(18,14),(19,14)]):=b (by decide +kernel)
theorem cert_1_3 : q7 1 3 = P [(0,658), (1,850), (2,198), (6,1516), (7,1932), (8,440), (12,1100), (13,1350), (14,286), (18,260), (19,280), (20,44), (24,18), (25,12)] := cw (.c s191 (.c s192 (.c s193 (.c s194 (.c s195 (.c s196 (.c s197 .n))))))) (by decide +kernel) (by decide +kernel)
def s198:B (S 1 4 127 2097152 2097152 281479271743489 2097152=P [(0,59),(1,82),(2,23),(6,170),(7,239),(8,69),(12,170),(13,241),(14,71),(18,66),(19,93),(20,27),(24,7),(25,9),(26,2)]):=b (by decide +kernel)
def s199:B (S 1 4 127 4194304 6291456 4785147619639313 4194304=P [(0,63),(1,86),(2,23),(6,192),(7,261),(8,69),(12,201),(13,272),(14,71),(18,78),(19,105),(20,27),(24,6),(25,8),(26,2)]):=b (by decide +kernel)
def s200:B (S 1 4 127 8388608 14680064 76843841185972497 8388608=P [(0,54),(1,75),(2,21),(6,154),(7,215),(8,61),(12,152),(13,211),(14,59),(18,58),(19,77),(20,19),(24,6),(25,6)]):=b (by decide +kernel)
def s201:B (S 1 4 127 16777216 31457280 1229782938247303441 16777216=P [(0,48),(1,77),(2,29),(6,148),(7,233),(8,85),(12,162),(13,249),(14,87),(18,72),(19,107),(20,35),(24,10),(25,14),(26,4)]):=b (by decide +kernel)
def s202:B (S 1 4 127 33554432 65011712 1229501458975559952 33554432=P [(0,40),(1,61),(2,21),(6,113),(7,176),(8,63),(12,112),(13,177),(14,65),(18,45),(19,70),(20,25),(24,6),(25,8),(26,2)]):=b (by decide +kernel)
def s203:B (S 1 4 127 67108864 132120576 1224997790627664128 67108864=P [(0,64),(1,85),(2,21),(6,192),(7,255),(8,63),(12,196),(13,261),(14,65),(18,72),(19,97),(20,25),(24,4),(25,6),(26,2)]):=b (by decide +kernel)
def s204:B (S 1 4 127 134217728 266338304 1152939097061330944 134217728=P [(0,39),(1,58),(2,19),(6,108),(7,163),(8,55),(12,102),(13,155),(14,53),(18,36),(19,53),(20,17),(24,3),(25,3)]):=b (by decide +kernel)
theorem cert_1_4 : q7 1 4 = P [(0,367), (1,524), (2,157), (6,1077), (7,1542), (8,465), (12,1095), (13,1566), (14,471), (18,427), (19,602), (20,175), (24,42), (25,54), (26,12)] := cw (.c s198 (.c s199 (.c s200 (.c s201 (.c s202 (.c s203 (.c s204 .n))))))) (by decide +kernel) (by decide +kernel)
def s205:B (S 1 5 127 2097152 2097152 281479271743489 2097152=P [(0,14),(1,18),(2,4),(6,43),(7,55),(8,12),(12,46),(13,58),(14,12),(18,19),(19,23),(20,4),(24,2),(25,2)]):=b (by decide +kernel)
def s206:B (S 1 5 127 4194304 6291456 4785147619639313 4194304=P [(0,10),(1,14),(2,4),(6,36),(7,48),(8,12),(12,48),(13,60),(14,12),(18,28),(19,32),(20,4),(24,6),(25,6)]):=b (by decide +kernel)
def s207:B (S 1 5 127 8388608 14680064 76843841185972497 8388608=P [(0,19),(1,23),(2,4),(6,60),(7,72),(8,12),(12,67),(13,79),(14,12),(18,30),(19,34),(20,4),(24,4),(25,4)]):=b (by decide +kernel)
def s208:B (S 1 5 127 16777216 31457280 1229782938247303441 16777216=P [(0,18),(1,30),(2,12),(6,58),(7,94),(8,36),(12,66),(13,102),(14,36),(18,30),(19,42),(20,12),(24,4),(25,4)]):=b (by decide +kernel)
def s209:B (S 1 5 127 33554432 65011712 1229501458975559952 33554432=P [(0,12),(1,16),(2,4),(6,35),(7,47),(8,12),(12,34),(13,46),(14,12),(18,11),(19,15),(20,4)]):=b (by decide +kernel)
def s210:B (S 1 5 127 67108864 132120576 1224997790627664128 67108864=P [(0,12),(1,16),(2,4),(6,44),(7,56),(8,12),(12,60),(13,72),(14,12),(18,36),(19,40),(20,4),(24,8),(25,8)]):=b (by decide +kernel)
def s211:B (S 1 5 127 134217728 266338304 1152939097061330944 134217728=P [(0,11),(1,15),(2,4),(6,32),(7,44),(8,12),(12,31),(13,43),(14,12),(18,10),(19,14),(20,4)]):=b (by decide +kernel)
theorem cert_1_5 : q7 1 5 = P [(0,96), (1,132), (2,36), (6,308), (7,416), (8,108), (12,352), (13,460), (14,108), (18,164), (19,200), (20,36), (24,24), (25,24)] := cw (.c s205 (.c s206 (.c s207 (.c s208 (.c s209 (.c s210 (.c s211 .n))))))) (by decide +kernel) (by decide +kernel)
def s212:B (S 1 6 127 2097152 2097152 281479271743489 2097152=P [(0,5),(1,7),(2,2),(6,19),(7,27),(8,8),(12,27),(13,39),(14,12),(18,17),(19,25),(20,8),(24,4),(25,6),(26,2)]):=b (by decide +kernel)
def s213:B (S 1 6 127 4194304 6291456 4785147619639313 4194304=P [(0,2),(1,4),(2,2),(6,8),(7,16),(8,8),(12,12),(13,24),(14,12),(18,8),(19,16),(20,8),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s214:B (S 1 6 127 8388608 14680064 76843841185972497 8388608=P [(0,7),(1,9),(2,2),(6,27),(7,35),(8,8),(12,39),(13,51),(14,12),(18,25),(19,33),(20,8),(24,6),(25,8),(26,2)]):=b (by decide +kernel)
def s215:B (S 1 6 127 16777216 31457280 1229782938247303441 16777216=P [(0,8),(1,14),(2,6),(6,32),(7,56),(8,24),(12,48),(13,84),(14,36),(18,32),(19,56),(20,24),(24,8),(25,14),(26,6)]):=b (by decide +kernel)
def s216:B (S 1 6 127 33554432 65011712 1229501458975559952 33554432=P [(0,5),(1,7),(2,2),(6,19),(7,27),(8,8),(12,27),(13,39),(14,12),(18,17),(19,25),(20,8),(24,4),(25,6),(26,2)]):=b (by decide +kernel)
def s217:B (S 1 6 127 67108864 132120576 1224997790627664128 67108864=P [(0,2),(1,4),(2,2),(6,8),(7,16),(8,8),(12,12),(13,24),(14,12),(18,8),(19,16),(20,8),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s218:B (S 1 6 127 134217728 266338304 1152939097061330944 134217728=P [(0,5),(1,7),(2,2),(6,19),(7,27),(8,8),(12,27),(13,39),(14,12),(18,17),(19,25),(20,8),(24,4),(25,6),(26,2)]):=b (by decide +kernel)
theorem cert_1_6 : q7 1 6 = P [(0,34), (1,52), (2,18), (6,132), (7,204), (8,72), (12,192), (13,300), (14,108), (18,124), (19,196), (20,72), (24,30), (25,48), (26,18)] := cw (.c s212 (.c s213 (.c s214 (.c s215 (.c s216 (.c s217 (.c s218 .n))))))) (by decide +kernel) (by decide +kernel)
def s219:B (S 1 7 127 2097152 2097152 281479271743489 2097152=0):=b (by decide +kernel)
def s220:B (S 1 7 127 4194304 6291456 4785147619639313 4194304=0):=b (by decide +kernel)
def s221:B (S 1 7 127 8388608 14680064 76843841185972497 8388608=0):=b (by decide +kernel)
def s222:B (S 1 7 127 16777216 31457280 1229782938247303441 16777216=0):=b (by decide +kernel)
def s223:B (S 1 7 127 33554432 65011712 1229501458975559952 33554432=0):=b (by decide +kernel)
def s224:B (S 1 7 127 67108864 132120576 1224997790627664128 67108864=0):=b (by decide +kernel)
def s225:B (S 1 7 127 134217728 266338304 1152939097061330944 134217728=0):=b (by decide +kernel)
theorem cert_1_7 : q7 1 7 = 0 := cw (.c s219 (.c s220 (.c s221 (.c s222 (.c s223 (.c s224 (.c s225 .n))))))) (by decide +kernel) (by decide +kernel)
def s226:B (S 2 2 127 16777216 16777216 281479271743489 16777216=P [(0,109),(1,221),(2,128),(3,16),(6,220),(7,459),(8,275),(9,36),(12,136),(13,292),(14,180),(15,24),(18,25),(19,54),(20,33),(21,4)]):=b (by decide +kernel)
def s227:B (S 2 2 127 33554432 50331648 4785147619639313 33554432=P [(0,86),(1,177),(2,107),(3,16),(6,191),(7,399),(8,244),(9,36),(12,130),(13,276),(14,170),(15,24),(18,25),(19,54),(20,33),(21,4)]):=b (by decide +kernel)
def s228:B (S 2 2 127 67108864 117440512 76843841185972497 67108864=P [(0,74),(1,148),(2,86),(3,12),(6,134),(7,274),(8,164),(9,24),(12,60),(13,126),(14,78),(15,12)]):=b (by decide +kernel)
def s229:B (S 2 2 127 134217728 251658240 1229782938247303441 134217728=P [(0,57),(1,133),(2,95),(3,19),(6,131),(7,300),(8,207),(9,38),(12,91),(13,201),(14,129),(15,19),(18,17),(19,34),(20,17)]):=b (by decide +kernel)
def s230:B (S 2 2 127 268435456 520093696 1229782938247303441 268435456=P [(0,38),(1,92),(2,72),(3,18),(6,75),(7,182),(8,143),(9,36),(12,37),(13,90),(14,71),(15,18)]):=b (by decide +kernel)
def s231:B (S 2 2 127 536870912 1056964608 1229501458975559952 536870912=P [(0,61),(1,128),(2,79),(3,12),(6,142),(7,301),(8,187),(9,28),(12,104),(13,223),(14,139),(15,20),(18,23),(19,50),(20,31),(21,4)]):=b (by decide +kernel)
def s232:B (S 2 2 127 1073741824 2130706432 1224997790627664128 1073741824=P [(0,59),(1,120),(2,73),(3,12),(6,139),(7,287),(8,176),(9,28),(12,103),(13,217),(14,134),(15,20),(18,23),(19,50),(20,31),(21,4)]):=b (by decide +kernel)
def s233:B (S 2 2 127 2147483648 4278190080 1152939097061330944 2147483648=P [(0,46),(1,94),(2,56),(3,8),(6,81),(7,170),(8,105),(9,16),(12,35),(13,76),(14,49),(15,8)]):=b (by decide +kernel)
theorem cert_2_2 : q7 2 2 = P [(0,530), (1,1113), (2,696), (3,113), (6,1113), (7,2372), (8,1501), (9,242), (12,696), (13,1501), (14,950), (15,145), (18,113), (19,242), (20,145), (21,16)] := cw (.c s226 (.c s227 (.c s228 (.c s229 (.c s230 (.c s231 (.c s232 (.c s233 .n)))))))) (by decide +kernel) (by decide +kernel)
def s234:B (S 2 3 127 16777216 16777216 281479271743489 16777216=P [(0,38),(1,76),(2,42),(3,4),(6,82),(7,165),(8,91),(9,8),(12,53),(13,107),(14,58),(15,4),(18,11),(19,22),(20,11),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s235:B (S 2 3 127 33554432 50331648 4785147619639313 33554432=P [(0,31),(1,64),(2,37),(3,4),(6,69),(7,142),(8,81),(9,8),(12,47),(13,96),(14,53),(15,4),(18,11),(19,22),(20,11),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s236:B (S 2 3 127 67108864 117440512 76843841185972497 67108864=P [(0,35),(1,70),(2,39),(3,4),(6,72),(7,145),(8,81),(9,8),(12,40),(13,81),(14,45),(15,4),(18,3),(19,6),(20,3)]):=b (by decide +kernel)
def s237:B (S 2 3 127 134217728 251658240 1229782938247303441 134217728=P [(0,29),(1,59),(2,31),(3,1),(6,84),(7,170),(8,88),(9,2),(12,85),(13,171),(14,87),(15,1),(18,34),(19,68),(20,34),(24,4),(25,8),(26,4)]):=b (by decide +kernel)
def s238:B (S 2 3 127 268435456 520093696 1229782938247303441 268435456=P [(0,4),(1,9),(2,6),(3,1),(6,9),(7,20),(8,13),(9,2),(12,6),(13,13),(14,8),(15,1),(18,1),(19,2),(20,1)]):=b (by decide +kernel)
def s239:B (S 2 3 127 536870912 1056964608 1229501458975559952 536870912=P [(0,34),(1,68),(2,38),(3,4),(6,73),(7,147),(8,82),(9,8),(12,47),(13,95),(14,52),(15,4),(18,10),(19,20),(20,10),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s240:B (S 2 3 127 1073741824 2130706432 1224997790627664128 1073741824=P [(0,29),(1,60),(2,35),(3,4),(6,64),(7,132),(8,76),(9,8),(12,43),(13,88),(14,49),(15,4),(18,10),(19,20),(20,10),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s241:B (S 2 3 127 2147483648 4278190080 1152939097061330944 2147483648=P [(0,34),(1,68),(2,38),(3,4),(6,69),(7,139),(8,78),(9,8),(12,37),(13,75),(14,42),(15,4),(18,2),(19,4),(20,2)]):=b (by decide +kernel)
theorem cert_2_3 : q7 2 3 = P [(0,234), (1,474), (2,266), (3,26), (6,522), (7,1060), (8,590), (9,52), (12,358), (13,726), (14,394), (15,26), (18,82), (19,164), (20,82), (24,12), (25,24), (26,12)] := cw (.c s234 (.c s235 (.c s236 (.c s237 (.c s238 (.c s239 (.c s240 (.c s241 .n)))))))) (by decide +kernel) (by decide +kernel)
def s242:B (S 2 4 127 16777216 16777216 281479271743489 16777216=P [(0,25),(1,53),(2,32),(3,4),(6,74),(7,158),(8,96),(9,12),(12,73),(13,157),(14,96),(15,12),(18,24),(19,52),(20,32),(21,4)]):=b (by decide +kernel)
def s243:B (S 2 4 127 33554432 50331648 4785147619639313 33554432=P [(0,24),(1,52),(2,32),(3,4),(6,72),(7,156),(8,96),(9,12),(12,72),(13,156),(14,96),(15,12),(18,24),(19,52),(20,32),(21,4)]):=b (by decide +kernel)
def s244:B (S 2 4 127 67108864 117440512 76843841185972497 67108864=P [(0,25),(1,53),(2,32),(3,4),(6,74),(7,158),(8,96),(9,12),(12,73),(13,157),(14,96),(15,12),(18,24),(19,52),(20,32),(21,4)]):=b (by decide +kernel)
def s245:B (S 2 4 127 134217728 251658240 1229782938247303441 134217728=P [(0,10),(1,21),(2,12),(3,1),(6,30),(7,63),(8,36),(9,3),(12,30),(13,63),(14,36),(15,3),(18,10),(19,21),(20,12),(21,1)]):=b (by decide +kernel)
def s246:B (S 2 4 127 268435456 520093696 1229782938247303441 268435456=P [(0,1),(1,3),(2,3),(3,1),(6,3),(7,9),(8,9),(9,3),(12,3),(13,9),(14,9),(15,3),(18,1),(19,3),(20,3),(21,1)]):=b (by decide +kernel)
def s247:B (S 2 4 127 536870912 1056964608 1229501458975559952 536870912=P [(0,24),(1,51),(2,31),(3,4),(6,71),(7,152),(8,93),(9,12),(12,70),(13,151),(14,93),(15,12),(18,23),(19,50),(20,31),(21,4)]):=b (by decide +kernel)
def s248:B (S 2 4 127 1073741824 2130706432 1224997790627664128 1073741824=P [(0,23),(1,50),(2,31),(3,4),(6,69),(7,150),(8,93),(9,12),(12,69),(13,150),(14,93),(15,12),(18,23),(19,50),(20,31),(21,4)]):=b (by decide +kernel)
def s249:B (S 2 4 127 2147483648 4278190080 1152939097061330944 2147483648=P [(0,24),(1,51),(2,31),(3,4),(6,71),(7,152),(8,93),(9,12),(12,70),(13,151),(14,93),(15,12),(18,23),(19,50),(20,31),(21,4)]):=b (by decide +kernel)
theorem cert_2_4 : q7 2 4 = P [(0,156), (1,334), (2,204), (3,26), (6,464), (7,998), (8,612), (9,78), (12,460), (13,994), (14,612), (15,78), (18,152), (19,330), (20,204), (21,26)] := cw (.c s242 (.c s243 (.c s244 (.c s245 (.c s246 (.c s247 (.c s248 (.c s249 .n)))))))) (by decide +kernel) (by decide +kernel)
def s250:B (S 2 5 127 16777216 16777216 281479271743489 16777216=P [(0,2),(1,4),(2,2),(6,8),(7,16),(8,8),(12,12),(13,24),(14,12),(18,8),(19,16),(20,8),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s251:B (S 2 5 127 33554432 50331648 4785147619639313 33554432=P [(0,2),(1,4),(2,2),(6,8),(7,16),(8,8),(12,12),(13,24),(14,12),(18,8),(19,16),(20,8),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s252:B (S 2 5 127 67108864 117440512 76843841185972497 67108864=P [(0,2),(1,4),(2,2),(6,8),(7,16),(8,8),(12,12),(13,24),(14,12),(18,8),(19,16),(20,8),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s253:B (S 2 5 127 134217728 251658240 1229782938247303441 134217728=P [(0,6),(1,12),(2,6),(6,24),(7,48),(8,24),(12,36),(13,72),(14,36),(18,24),(19,48),(20,24),(24,6),(25,12),(26,6)]):=b (by decide +kernel)
def s254:B (S 2 5 127 268435456 520093696 1229782938247303441 268435456=0):=b (by decide +kernel)
def s255:B (S 2 5 127 536870912 1056964608 1229501458975559952 536870912=P [(0,2),(1,4),(2,2),(6,8),(7,16),(8,8),(12,12),(13,24),(14,12),(18,8),(19,16),(20,8),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s256:B (S 2 5 127 1073741824 2130706432 1224997790627664128 1073741824=P [(0,2),(1,4),(2,2),(6,8),(7,16),(8,8),(12,12),(13,24),(14,12),(18,8),(19,16),(20,8),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
def s257:B (S 2 5 127 2147483648 4278190080 1152939097061330944 2147483648=P [(0,2),(1,4),(2,2),(6,8),(7,16),(8,8),(12,12),(13,24),(14,12),(18,8),(19,16),(20,8),(24,2),(25,4),(26,2)]):=b (by decide +kernel)
theorem cert_2_5 : q7 2 5 = P [(0,18), (1,36), (2,18), (6,72), (7,144), (8,72), (12,108), (13,216), (14,108), (18,72), (19,144), (20,72), (24,18), (25,36), (26,18)] := cw (.c s250 (.c s251 (.c s252 (.c s253 (.c s254 (.c s255 (.c s256 (.c s257 .n)))))))) (by decide +kernel) (by decide +kernel)
def s258:B (S 2 6 127 16777216 16777216 281479271743489 16777216=0):=b (by decide +kernel)
def s259:B (S 2 6 127 33554432 50331648 4785147619639313 33554432=0):=b (by decide +kernel)
def s260:B (S 2 6 127 67108864 117440512 76843841185972497 67108864=0):=b (by decide +kernel)
def s261:B (S 2 6 127 134217728 251658240 1229782938247303441 134217728=0):=b (by decide +kernel)
def s262:B (S 2 6 127 268435456 520093696 1229782938247303441 268435456=0):=b (by decide +kernel)
def s263:B (S 2 6 127 536870912 1056964608 1229501458975559952 536870912=0):=b (by decide +kernel)
def s264:B (S 2 6 127 1073741824 2130706432 1224997790627664128 1073741824=0):=b (by decide +kernel)
def s265:B (S 2 6 127 2147483648 4278190080 1152939097061330944 2147483648=0):=b (by decide +kernel)
theorem cert_2_6 : q7 2 6 = 0 := cw (.c s258 (.c s259 (.c s260 (.c s261 (.c s262 (.c s263 (.c s264 (.c s265 .n)))))))) (by decide +kernel) (by decide +kernel)
def s266:B (S 3 3 127 134217728 134217728 281479271743489 134217728=P [(0,9),(1,17),(2,8),(6,17),(7,32),(8,15),(12,8),(13,15),(14,7)]):=b (by decide +kernel)
def s267:B (S 3 3 127 268435456 402653184 4785147619639313 268435456=P [(0,8),(1,16),(2,8),(6,16),(7,32),(8,16),(12,8),(13,16),(14,8)]):=b (by decide +kernel)
def s268:B (S 3 3 127 536870912 939524096 76843841185972497 536870912=P [(0,9),(1,17),(2,8),(6,17),(7,32),(8,15),(12,8),(13,15),(14,7)]):=b (by decide +kernel)
def s269:B (S 3 3 127 1073741824 2013265920 1229782938247303441 1073741824=P [(0,2),(1,6),(2,6),(3,2),(6,6),(7,18),(8,18),(9,6),(12,6),(13,18),(14,18),(15,6),(18,2),(19,6),(20,6),(21,2)]):=b (by decide +kernel)
def s270:B (S 3 3 127 2147483648 4160749568 1229782938247303441 2147483648=P [(0,1),(1,3),(2,3),(3,1),(6,3),(7,9),(8,9),(9,3),(12,3),(13,9),(14,9),(15,3),(18,1),(19,3),(20,3),(21,1)]):=b (by decide +kernel)
def s271:B (S 3 3 127 4294967296 8455716864 1229782938247303441 4294967296=P [(0,1),(1,3),(2,3),(3,1),(6,3),(7,9),(8,9),(9,3),(12,3),(13,9),(14,9),(15,3),(18,1),(19,3),(20,3),(21,1)]):=b (by decide +kernel)
def s272:B (S 3 3 127 8589934592 17045651456 1229501458975559952 8589934592=P [(0,9),(1,17),(2,8),(6,17),(7,32),(8,15),(12,8),(13,15),(14,7)]):=b (by decide +kernel)
def s273:B (S 3 3 127 17179869184 34225520640 1224997790627664128 17179869184=P [(0,8),(1,16),(2,8),(6,16),(7,32),(8,16),(12,8),(13,16),(14,8)]):=b (by decide +kernel)
def s274:B (S 3 3 127 34359738368 68585259008 1152939097061330944 34359738368=P [(0,9),(1,17),(2,8),(6,17),(7,32),(8,15),(12,8),(13,15),(14,7)]):=b (by decide +kernel)
theorem cert_3_3 : q7 3 3 = P [(0,56), (1,112), (2,60), (3,4), (6,112), (7,228), (8,128), (9,12), (12,60), (13,128), (14,80), (15,12), (18,4), (19,12), (20,12), (21,4)] := cw (.c s266 (.c s267 (.c s268 (.c s269 (.c s270 (.c s271 (.c s272 (.c s273 (.c s274 .n))))))))) (by decide +kernel) (by decide +kernel)
def s275:B (S 3 4 127 134217728 134217728 281479271743489 134217728=P [(0,7),(1,14),(2,7),(6,20),(7,40),(8,20),(12,19),(13,38),(14,19),(18,6),(19,12),(20,6)]):=b (by decide +kernel)
def s276:B (S 3 4 127 268435456 402653184 4785147619639313 268435456=P [(0,6),(1,12),(2,6),(6,18),(7,36),(8,18),(12,18),(13,36),(14,18),(18,6),(19,12),(20,6)]):=b (by decide +kernel)
def s277:B (S 3 4 127 536870912 939524096 76843841185972497 536870912=P [(0,7),(1,14),(2,7),(6,20),(7,40),(8,20),(12,19),(13,38),(14,19),(18,6),(19,12),(20,6)]):=b (by decide +kernel)
def s278:B (S 3 4 127 1073741824 2013265920 1229782938247303441 1073741824=0):=b (by decide +kernel)
def s279:B (S 3 4 127 2147483648 4160749568 1229782938247303441 2147483648=0):=b (by decide +kernel)
def s280:B (S 3 4 127 4294967296 8455716864 1229782938247303441 4294967296=0):=b (by decide +kernel)
def s281:B (S 3 4 127 8589934592 17045651456 1229501458975559952 8589934592=P [(0,7),(1,14),(2,7),(6,20),(7,40),(8,20),(12,19),(13,38),(14,19),(18,6),(19,12),(20,6)]):=b (by decide +kernel)
def s282:B (S 3 4 127 17179869184 34225520640 1224997790627664128 17179869184=P [(0,6),(1,12),(2,6),(6,18),(7,36),(8,18),(12,18),(13,36),(14,18),(18,6),(19,12),(20,6)]):=b (by decide +kernel)
def s283:B (S 3 4 127 34359738368 68585259008 1152939097061330944 34359738368=P [(0,7),(1,14),(2,7),(6,20),(7,40),(8,20),(12,19),(13,38),(14,19),(18,6),(19,12),(20,6)]):=b (by decide +kernel)
theorem cert_3_4 : q7 3 4 = P [(0,40), (1,80), (2,40), (6,116), (7,232), (8,116), (12,112), (13,224), (14,112), (18,36), (19,72), (20,36)] := cw (.c s275 (.c s276 (.c s277 (.c s278 (.c s279 (.c s280 (.c s281 (.c s282 (.c s283 .n))))))))) (by decide +kernel) (by decide +kernel)
def s284:B (S 3 5 127 134217728 134217728 281479271743489 134217728=0):=b (by decide +kernel)
def s285:B (S 3 5 127 268435456 402653184 4785147619639313 268435456=0):=b (by decide +kernel)
def s286:B (S 3 5 127 536870912 939524096 76843841185972497 536870912=0):=b (by decide +kernel)
def s287:B (S 3 5 127 1073741824 2013265920 1229782938247303441 1073741824=0):=b (by decide +kernel)
def s288:B (S 3 5 127 2147483648 4160749568 1229782938247303441 2147483648=0):=b (by decide +kernel)
def s289:B (S 3 5 127 4294967296 8455716864 1229782938247303441 4294967296=0):=b (by decide +kernel)
def s290:B (S 3 5 127 8589934592 17045651456 1229501458975559952 8589934592=0):=b (by decide +kernel)
def s291:B (S 3 5 127 17179869184 34225520640 1224997790627664128 17179869184=0):=b (by decide +kernel)
def s292:B (S 3 5 127 34359738368 68585259008 1152939097061330944 34359738368=0):=b (by decide +kernel)
theorem cert_3_5 : q7 3 5 = 0 := cw (.c s284 (.c s285 (.c s286 (.c s287 (.c s288 (.c s289 (.c s290 (.c s291 (.c s292 .n))))))))) (by decide +kernel) (by decide +kernel)
def s293:B (S 4 4 127 1073741824 1073741824 281479271743489 1073741824=P [(0,6),(1,18),(2,18),(3,6),(6,18),(7,54),(8,54),(9,18),(12,18),(13,54),(14,54),(15,18),(18,6),(19,18),(20,18),(21,6)]):=b (by decide +kernel)
def s294:B (S 4 4 127 2147483648 3221225472 4785147619639313 2147483648=P [(0,6),(1,18),(2,18),(3,6),(6,18),(7,54),(8,54),(9,18),(12,18),(13,54),(14,54),(15,18),(18,6),(19,18),(20,18),(21,6)]):=b (by decide +kernel)
def s295:B (S 4 4 127 4294967296 7516192768 76843841185972497 4294967296=P [(0,6),(1,18),(2,18),(3,6),(6,18),(7,54),(8,54),(9,18),(12,18),(13,54),(14,54),(15,18),(18,6),(19,18),(20,18),(21,6)]):=b (by decide +kernel)
def s296:B (S 4 4 127 8589934592 16106127360 1229782938247303441 8589934592=0):=b (by decide +kernel)
def s297:B (S 4 4 127 17179869184 33285996544 1229782938247303441 17179869184=0):=b (by decide +kernel)
def s298:B (S 4 4 127 34359738368 67645734912 1229782938247303441 34359738368=0):=b (by decide +kernel)
def s299:B (S 4 4 127 68719476736 136365211648 1229782938247303441 68719476736=0):=b (by decide +kernel)
def s300:B (S 4 4 127 137438953472 273804165120 1229501458975559952 137438953472=P [(0,6),(1,18),(2,18),(3,6),(6,18),(7,54),(8,54),(9,18),(12,18),(13,54),(14,54),(15,18),(18,6),(19,18),(20,18),(21,6)]):=b (by decide +kernel)
def s301:B (S 4 4 127 274877906944 548682072064 1224997790627664128 274877906944=P [(0,6),(1,18),(2,18),(3,6),(6,18),(7,54),(8,54),(9,18),(12,18),(13,54),(14,54),(15,18),(18,6),(19,18),(20,18),(21,6)]):=b (by decide +kernel)
def s302:B (S 4 4 127 549755813888 1098437885952 1152939097061330944 549755813888=P [(0,6),(1,18),(2,18),(3,6),(6,18),(7,54),(8,54),(9,18),(12,18),(13,54),(14,54),(15,18),(18,6),(19,18),(20,18),(21,6)]):=b (by decide +kernel)
theorem cert_4_4 : q7 4 4 = P [(0,36), (1,108), (2,108), (3,36), (6,108), (7,324), (8,324), (9,108), (12,108), (13,324), (14,324), (15,108), (18,36), (19,108), (20,108), (21,36)] := cw (.c s293 (.c s294 (.c s295 (.c s296 (.c s297 (.c s298 (.c s299 (.c s300 (.c s301 (.c s302 .n)))))))))) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem fastCount_table (n : Nat) (h6 : 6 ≤ n) (h16 : n ≤ 16) :
    q123 n = ([540, 4120, 12188, 31000, 67216, 129464, 228136, 375388, 585140, 873076, 1256644] : List Nat).getD (n - 6) 0 := by
  unfold q123
  rw [cert_6, cert_0_0, cert_0_1, cert_0_2, cert_0_3, cert_0_4, cert_0_5, cert_0_6, cert_0_7, cert_0_8, cert_1_1, cert_1_2, cert_1_3, cert_1_4, cert_1_5, cert_1_6, cert_1_7, cert_2_2, cert_2_3, cert_2_4, cert_2_5, cert_2_6, cert_3_3, cert_3_4, cert_3_5, cert_4_4]
  have hcases : n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end OeisA146123R1H2

private theorem h2_solution : OMA.R_oeis_a146123_R1.H2 := by
  intro n h6 h16
  exact (OeisA146123R1H2.card_validH2_eq_fastCount h6 h16).trans
    (OeisA146123R1H2.fastCount_table n h6 h16)
end StepH2

theorem OMA.solution : type_of% @OMA.S_oeis_a146123.main :=
  OMA.R_oeis_a146123_R1.main h1_solution h2_solution
