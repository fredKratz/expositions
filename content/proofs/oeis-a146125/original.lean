import OMAStatements.S_oeis_a146125

/-!
R. H. Hardin introduced the arrays in OEIS A146125. Václav Kotešovec
proposed their eventual quartic and Colin Barker proposed the generating
function and recurrence proved here. Source: https://oeis.org/A146125

Two equal adjacent squares lie together in a block of sum five, forcing all
entries to be zero or one. Delete empty interior rows and columns and record
which gaps were nonempty. Adjacency and the four block sums can then be
checked on a finite pattern. Counting the ways to expand each gap gives
the binomial factors.
-/

namespace ArrayRank

open Finset

abbrev Gap (r : ℕ) := Finset (Fin (r+1))
abbrev Grid (r c : ℕ) := Finset (Fin r × Fin c)

def touch {r : ℕ} (g : Gap r) (i j : Fin r) : Prop :=
  (i.val+1=j.val ∧ j.castSucc ∉ g) ∨ (j.val+1=i.val ∧ i.castSucc ∉ g)

def rankAdj {r c : ℕ} (R : Gap r) (C : Gap c) (p q : Fin r × Fin c) : Prop :=
  (p.1=q.1 ∧ touch C p.2 q.2) ∨ (p.2=q.2 ∧ touch R p.1 q.1)

def door {r c : ℕ} (R : Gap r) (C : Gap c) (p : Fin r × Fin c) : Prop :=
  p.1.castSucc ∈ R ∨ p.1.succ ∈ R ∨ p.2.castSucc ∈ C ∨ p.2.succ ∈ C

def Valid {r c : ℕ} (S : Grid r c) (R : Gap r) (C : Gap c) : Prop :=
  ∀ p, (p ∉ S ∧ door R C p) ∨ ∃ q, rankAdj R C p q ∧ (q ∈ S ↔ p ∈ S)

instance {r c : ℕ} (S : Grid r c) (R : Gap r) (C : Gap c) : Decidable (Valid S R C) := by
  unfold Valid rankAdj touch door
  infer_instance

def BoundaryGap {r : ℕ} (G : Gap r) : Prop := (0 : Fin (r+1)) ∉ G ∧ Fin.last r ∉ G

def interiorIndex {r : ℕ} (i : Fin (r+2)) : Prop := 0 < i.val ∧ i.val+1 < r+2

def FullInterior {r c : ℕ} (S : Grid (r+2) (c+2)) : Prop :=
  (∀ i, interiorIndex i → i ∈ S.image Prod.fst) ∧
  (∀ j, interiorIndex j → j ∈ S.image Prod.snd)

def keep {n : ℕ} (s : Fin 2) (i : Fin n) : Prop :=
  if s.val = 0 then i.val + 1 < n else 0 < i.val

instance {n} (s : Fin 2) (i : Fin n) : Decidable (keep s i) := by unfold keep; infer_instance

def Blocks {r c : ℕ} (S : Grid r c) : Prop := ∀ u v : Fin 2,
  (S.filter (fun p => keep u p.1 ∧ keep v p.2)).card = 5

instance {r} (G : Gap r) : Decidable (BoundaryGap G) := by unfold BoundaryGap; infer_instance
instance {r c} (S : Grid r c) : Decidable (Blocks S) := by unfold Blocks; infer_instance
instance {r c} (S : Grid (r+2) (c+2)) : Decidable (FullInterior S) := by
  unfold FullInterior interiorIndex
  infer_instance

def Shapes (r c : ℕ) : Finset (Grid (r+2) (c+2)) :=
  univ.filter (fun S => FullInterior S ∧ Blocks S)

def embedWeight (n r b : ℕ) : ℕ :=
  if b=0 then (if n=r then 1 else 0)
  else if r+b≤n then (n-r-1).choose (b-1) else 0

def patternCount (n : ℕ) : ℕ :=
  ∑ r : Fin 11, ∑ c : Fin 11, if r.val + c.val ≤ 10 then
    ∑ S ∈ Shapes r c, ∑ R : Gap (r.val+2), ∑ C : Gap (c.val+2),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        embedWeight n (r.val+2) R.card * embedWeight n (c.val+2) C.card else 0
    else 0

end ArrayRank

namespace ArrayRank

open Finset

/-- Extend the list of occupied coordinates by the right boundary. -/
def point {n r : ℕ} (e : Fin r ↪o Fin n) (j : ℕ) : ℕ :=
  if h : j < r then (e ⟨j,h⟩).val else n

def previous {n r : ℕ} (e : Fin r ↪o Fin n) : ℕ → ℕ
  | 0 => 0
  | j+1 => point e j + 1

def gapLength {n r : ℕ} (e : Fin r ↪o Fin n) (j : Fin (r+1)) : ℕ :=
  point e j - previous e j

def gapMask {n r : ℕ} (e : Fin r ↪o Fin n) : Gap r :=
  univ.filter (fun j => 0 < gapLength e j)

theorem mem_gapMask {n r} (e : Fin r ↪o Fin n) (j : Fin (r+1)) :
    j ∈ gapMask e ↔ previous e j < point e j := by simp [gapMask, gapLength]

private theorem point_lt_next {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j < r) :
    point e j < point e (j+1) := by
  simp only [point, dif_pos h]
  split <;> rename_i hj
  · exact e.strictMono (show (⟨j,h⟩ : Fin r) < ⟨j+1,hj⟩ by exact Nat.lt_succ_self _)
  · exact (e ⟨j,h⟩).isLt

private theorem prev_le {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j ≤ r) :
    previous e j ≤ point e j := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => exact point_lt_next e j (by omega)

private def extGap {r : ℕ} (g : Fin (r+1) → ℕ) (j : ℕ) : ℕ :=
  if h : j ≤ r then g ⟨j,by omega⟩ else 0

private def pos {r : ℕ} (g : Fin (r+1) → ℕ) (j : ℕ) : ℕ :=
  j + ∑ i ∈ range (j+1), extGap g i

private theorem pos_succ {r : ℕ} (g : Fin (r+1) → ℕ) (j : ℕ) :
    pos g (j+1) = pos g j + 1 + extGap g (j+1) := by
  simp only [pos, sum_range_succ _ (j+1)]; omega

private theorem pos_strict {r : ℕ} (g : Fin (r+1) → ℕ) : StrictMono (pos g) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [pos_succ]; omega

private theorem pos_last {r : ℕ} (g : Fin (r+1) → ℕ) : pos g r = r + ∑ i, g i := by
  unfold pos
  rw [← Fin.sum_univ_eq_sum_range (extGap g) (r+1)]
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

private def GapVector (n r : ℕ) := {g : Fin (r+1) → ℕ // r + ∑ i, g i = n}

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
    obtain ⟨j,hj⟩ := i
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

private def expand {r : ℕ} (s : Gap r) (f : s → ℕ) (i : Fin (r+1)) :=
  if h : i ∈ s then f ⟨i,h⟩ + 1 else 0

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

private def extraEquiv {n r} (s : Gap r) (hn : r+s.card ≤ n) :
    Fixed n r s ≃ {f : s → ℕ // ∑ i, f i = n-r-s.card} where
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

theorem count_gapMask (n r : ℕ) (s : Gap r) :
    Nat.card {e : Fin r ↪o Fin n // gapMask e = s} = embedWeight n r s.card := by
  classical
  rw [Nat.card_congr (restrictCoord n r s)]
  by_cases hn : r+s.card ≤ n
  · let e := (extraEquiv s hn).trans (Sym.equivNatSumOfFintype s (n-r-s.card)).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]
    simp only [Fintype.card_coe]
    unfold embedWeight
    by_cases hb : s.card = 0
    · simp only [hb, zero_add, Nat.sub_zero, ↓reduceIte]
      by_cases he : n = r
      · simp [he]
      · rw [if_neg he, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [if_neg hb, if_pos hn]
      have h := Nat.choose_symm (n := s.card + (n-r-s.card)-1) (k := n-r-s.card) (by omega)
      rw [← h]; congr 1 <;> omega
  · have : IsEmpty (Fixed n r s) := ⟨fun g => by have h := total_eq g; omega⟩
    simp only [Nat.card_of_isEmpty, embedWeight, if_neg hn]
    split_ifs <;> omega


private theorem point_index {n r} (e : Fin r ↪o Fin n) (i : Fin r) : point e i = (e i).val := by
  simp [point,i.isLt]

private theorem no_point_in_gap {n r} (e : Fin r ↪o Fin n) (j : Fin (r+1)) (v : Fin n)
    (hlo : previous e j ≤ v.val) (hhi : v.val < point e j) : v ∉ Set.range e := by
  rintro ⟨u,rfl⟩
  by_cases h : j.val ≤ u.val
  · have hj : j.val < r := lt_of_le_of_lt h u.isLt
    have hh := e.monotone (show (⟨j.val,hj⟩ : Fin r) ≤ u from h)
    simp only [point, dif_pos hj] at hhi
    exact (not_lt_of_ge hh) hhi
  · obtain ⟨j,hj⟩ := j
    cases j with
    | zero => simp at h
    | succ j =>
      change ¬ j+1 ≤ u.val at h
      have hjr : j < r := by omega
      have hh := e.monotone (show u ≤ (⟨j,hjr⟩ : Fin r) from by change u.val ≤ j; omega)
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
    let v : Fin n := ⟨(e i).val-1, by have := (e i).isLt; omega⟩
    have hv : v.val+1 = (e i).val := by dsimp [v]; omega
    refine ⟨v, no_point_in_gap e i.castSucc v ?_ ?_, hv⟩
    · change previous e i.val ≤ v.val; omega
    · change v.val < point e i.val; rw [point_index]; omega
  · rintro ⟨v,hn,hv⟩
    obtain ⟨k,hk⟩ := i
    cases k with
    | zero => change 0 < _; omega
    | succ k =>
      have hkr : k < r := by omega
      let l : Fin r := ⟨k,hkr⟩
      have hlt : (e l).val < (e ⟨k+1,hk⟩).val := e.strictMono (Nat.lt_succ_self k)
      change point e k + 1 < _
      rw [point, dif_pos hkr]
      by_contra! he
      apply hn
      exact ⟨l, Fin.ext (by change (e l).val + 1 ≥ (e ⟨k+1,hk⟩).val at he; omega)⟩

private theorem right_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    i.succ ∈ gapMask e ↔ ∃ v : Fin n, v ∉ Set.range e ∧ (e i).val + 1 = v.val := by
  rw [mem_gapMask]
  change point e i.val + 1 < point e (i.val + 1) ↔ _
  rw [point_index]
  constructor
  · intro h
    have hb : point e (i.val+1) ≤ n := by unfold point; split <;> first | exact Nat.le_of_lt (Fin.isLt _) | exact le_rfl
    let v : Fin n := ⟨(e i).val+1, by omega⟩
    exact ⟨v, no_point_in_gap e i.succ v (by change point e i.val + 1 ≤ _; rw [point_index]) h, rfl⟩
  · rintro ⟨v,hn,hv⟩
    have hh := point_lt_next e i.val i.isLt
    rw [point_index] at hh
    by_contra! he
    have heq : point e (i.val+1) = v.val := by omega
    by_cases hs : i.val+1 < r
    · exact hn ⟨⟨i.val+1,hs⟩, Fin.ext (by simpa [point,hs] using heq)⟩
    · simp [point,hs] at heq; have := v.isLt; omega

theorem gap_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    (i.castSucc ∈ gapMask e ∨ i.succ ∈ gapMask e) ↔
      ∃ k : Fin n, k ∉ Set.range e ∧ ((e i).val+1=k.val ∨ k.val+1=(e i).val) := by
  rw [left_door, right_door]; grind

private theorem forward_touch {n r} (e : Fin r ↪o Fin n) (i j : Fin r) :
    (i.val + 1 = j.val ∧ j.castSucc ∉ gapMask e) ↔ (e i).val + 1 = (e j).val := by
  rw [mem_gapMask]
  change (i.val+1=j.val ∧ ¬ previous e j.val < point e j.val) ↔ _
  rw [point_index]
  constructor
  · rintro ⟨h,hg⟩
    rw [← h] at hg
    change ¬ point e i.val + 1 < (e j).val at hg
    rw [point_index] at hg
    have hh : (e i).val < (e j).val := e.strictMono (show i < j from by change i.val < j.val; omega)
    omega
  · intro h
    have hij : i < j := e.lt_iff_lt.mp (show e i < e j by change (e i).val < (e j).val; omega)
    have hval : i.val < j.val := hij
    have hrank : i.val + 1 = j.val := by
      by_contra! hg
      let u : Fin r := ⟨i.val+1, by have := j.isLt; omega⟩
      have ha : (e i).val < (e u).val := e.strictMono (Nat.lt_succ_self _)
      have hb : (e u).val < (e j).val := e.strictMono (show u < j from by change i.val+1 < j.val; omega)
      omega
    refine ⟨hrank,?_⟩
    rw [← hrank]; change ¬ point e i.val + 1 < (e j).val; rw [point_index]; omega

theorem gap_touch {n r} (e : Fin r ↪o Fin n) (i j : Fin r) :
    touch (gapMask e) i j ↔ (e i).val+1=(e j).val ∨ (e j).val+1=(e i).val := by
  simp only [touch, forward_touch]

end ArrayRank

namespace ArrayRank

open Finset

def drawGrid {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) : Grid n n :=
  S.image fun p => (er p.1, ec p.2)

theorem draw_inj {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n) :
    Function.Injective (fun p : Fin r × Fin c => (er p.1, ec p.2)) :=
  fun _ _ h => Prod.ext (er.injective (congrArg Prod.fst h)) (ec.injective (congrArg Prod.snd h))

theorem draw_card {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) : (drawGrid er ec S).card = S.card :=
  card_image_of_injective _ (draw_inj er ec)


end ArrayRank

namespace ArrayRank
open Finset

def marked {m} (s : Finset (Fin (m+2))) : Finset (Fin (m+2)) :=
  insert 0 (insert (Fin.last (m+1)) s)

def Ends {r m} (e : Fin (r+2) ↪o Fin (m+2)) : Prop :=
  e 0 = 0 ∧ e (Fin.last (r+1)) = Fin.last (m+1)

instance {r m} (e : Fin (r+2) ↪o Fin (m+2)) : Decidable (Ends e) := by unfold Ends; infer_instance

theorem ends_gap {r m} (e : Fin (r+2) ↪o Fin (m+2)) :
    BoundaryGap (gapMask e) ↔ Ends e := by
  have hi : 0 < r+2 := by omega
  have hfirst : point e 0 = (e 0).val := by simp [point,hi]
  have hlast : point e (r+1) = (e (Fin.last (r+1))).val := by simp only [point, dif_pos (by omega : r+1 < r+2)]; rfl
  have hprevious : previous e (r+2) = (e (Fin.last (r+1))).val + 1 := by
    simp only [previous, hlast]
  change (¬ (0 : Fin (r+2+1)) ∈ gapMask e) ∧ (¬ Fin.last (r+2) ∈ gapMask e) ↔ _
  simp only [mem_gapMask, Fin.val_zero, Fin.val_last, hfirst, hprevious]
  have hend : point e (r+2) = m+2 := by simp only [point, dif_neg (Nat.lt_irrefl _)]
  rw [hend]
  change (¬ 0 < (e 0).val) ∧ (¬ (e (Fin.last (r+1))).val + 1 < m+2) ↔ Ends e
  simp only [Ends, Fin.ext_iff, Fin.val_last, Fin.val_zero]
  omega

theorem keep_image {r m} (e : Fin (r+2) ↪o Fin (m+2)) (he : Ends e) (s : Fin 2) (i : Fin (r+2)) :
    keep s (e i) ↔ keep s i := by
  have h0 : e i = 0 ↔ i = 0 := by rw [← he.1, e.injective.eq_iff]
  have h1 : e i = Fin.last (m+1) ↔ i = Fin.last (r+1) := by rw [← he.2, e.injective.eq_iff]
  simp only [Fin.ext_iff,Fin.val_zero,Fin.val_last] at h0 h1
  unfold keep
  split <;> omega

theorem ends_of_image {r m} (e : Fin (r+2) ↪o Fin (m+2)) (s : Finset (Fin (m+2)))
    (hr : univ.image e = marked s) : Ends e := by
  have hl : (0 : Fin (m+2)) ∈ univ.image e := by simp [hr, marked]
  have hh : Fin.last (m+1) ∈ univ.image e := by simp [hr, marked]
  obtain ⟨i,_,hi⟩ := mem_image.mp hl
  obtain ⟨j,_,hj⟩ := mem_image.mp hh
  constructor
  · refine le_antisymm ?_ (Fin.zero_le _)
    exact hi ▸ e.monotone (Fin.zero_le i)
  · refine le_antisymm (Fin.le_last _) ?_
    exact hj ▸ e.monotone (Fin.le_last j)

theorem full_iff_marked {r} (s : Finset (Fin (r+2))) :
    (∀ i, interiorIndex i → i ∈ s) ↔ marked s = univ := by
  constructor
  · intro h
    apply eq_univ_of_forall
    intro i
    by_cases hi : i=0
    · simp [hi,marked]
    by_cases hl : i=Fin.last (r+1)
    · simp [hl,marked]
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last] at hi hl
    exact mem_insert_of_mem (mem_insert_of_mem (h i (by unfold interiorIndex; omega)))
  · intro h i hi
    have hm : i ∈ marked s := h ▸ mem_univ i
    simp only [marked, mem_insert, Fin.ext_iff, Fin.val_zero, Fin.val_last] at hm
    unfold interiorIndex at hi
    rcases hm with h|h|h <;> first | exact h | omega

theorem marked_project {r m} (s : Finset (Fin (r+2))) (e : Fin (r+2) ↪o Fin (m+2))
    (he : Ends e) : marked (s.image e) = (marked s).image e := by
  simp [marked,he.1,he.2]

end ArrayRank

namespace ArrayRank

open Finset

def ir (n : ℕ) (s : Finset (Fin n)) :=
  s.filter (fun i => 0 < i.val ∧ i.val + 1 < n)

private theorem image_interior_le {n : ℕ} (T : Grid n n) (f : Fin n × Fin n → Fin n) :
    (ir n (T.image f)).card ≤ (T.filter (fun p => 0 < (f p).val ∧ (f p).val+1<n)).card := by
  have eq : ir n (T.image f) = (T.filter (fun p => 0 < (f p).val ∧ (f p).val+1<n)).image f := by
    ext i
    constructor
    · intro h
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h1
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,h2⟩,rfl⟩
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hi⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,hi⟩
  rw [eq]
  exact card_image_le

theorem axes_bound {n : ℕ} (T : Grid n n) (hn : 3 ≤ n) (hT : Blocks T) :
    (ir n (T.image Prod.fst)).card + (ir n (T.image Prod.snd)).card ≤ 10 := by
  have hr := image_interior_le T Prod.fst
  have hc := image_interior_le T Prod.snd
  apply (Nat.add_le_add hr hc).trans
  have tl := hT 0 0
  have br := hT 1 1
  have total : (T.filter (fun p => keep 0 p.1 ∧ keep 0 p.2)).card +
      (T.filter (fun p => keep 1 p.1 ∧ keep 1 p.2)).card = 10 := by rw [tl,br]
  rw [← total]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hi := p.1.isLt
  have hj := p.2.isLt
  simp only [keep, Fin.val_zero, Fin.val_one, one_ne_zero, if_true, if_false]
  split <;> split <;> split <;> split <;> omega

end ArrayRank

namespace ArrayRank
open Finset

theorem marked_size {m} (s : Finset (Fin (m+2))) : (marked s).card = (ir (m+2) s).card + 2 := by
  have h : marked s = insert 0 (insert (Fin.last (m+1)) (ir (m+2) s)) := by
    ext i
    simp only [marked, ir, mem_insert, mem_filter, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    constructor <;> intro H
    · rcases H with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases h0 : i.val = 0
        · exact Or.inl h0
        by_cases hl : i.val = m+1
        · exact Or.inr (Or.inl hl)
        exact Or.inr (Or.inr ⟨h,by omega,by omega⟩)
    · rcases H with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.1)
  rw [h, card_insert_of_notMem, card_insert_of_notMem]
  · simp [ir]
  · simp [ir]

theorem marked_projects {r c m} (er : Fin (r+2) ↪o Fin (m+2)) (ec : Fin (c+2) ↪o Fin (m+2))
    (her : Ends er) (hec : Ends ec) (S : Grid (r+2) (c+2)) (h : FullInterior S) :
    marked ((drawGrid er ec S).image Prod.fst) = univ.image er ∧
    marked ((drawGrid er ec S).image Prod.snd) = univ.image ec := by
  have hr := (full_iff_marked _).mp h.1
  have hc := (full_iff_marked _).mp h.2
  constructor
  · rw [← hr, ← marked_project _ _ her]
    simp only [drawGrid, image_image, Function.comp_def]
  · rw [← hc, ← marked_project _ _ hec]
    simp only [drawGrid, image_image, Function.comp_def]

theorem blocks_draw {r c m} (er : Fin (r+2) ↪o Fin (m+2)) (ec : Fin (c+2) ↪o Fin (m+2))
    (her : Ends er) (hec : Ends ec) (S : Grid (r+2) (c+2)) :
    Blocks (drawGrid er ec S) ↔ Blocks S := by
  have h (u v : Fin 2) :
      (drawGrid er ec S).filter (fun p => keep u p.1 ∧ keep v p.2) =
        drawGrid er ec (S.filter (fun p => keep u p.1 ∧ keep v p.2)) := by
    classical
    simp only [drawGrid,filter_image,keep_image er her,keep_image ec hec]
  unfold Blocks
  simp_rw [h,draw_card]

abbrev EndEmb (r m : ℕ) := {e : Fin (r+2) ↪o Fin (m+2) // Ends e}

abbrev Placement (m : ℕ) := (r : Fin 11) × (c : Fin 11) ×
  (S : {S : Grid (r.val+2) (c.val+2) // S ∈ Shapes r c ∧ r.val+c.val≤10}) × (EndEmb r m × EndEmb c m)

def placedGrid {m} (x : Placement m) : Grid (m+2) (m+2) :=
  drawGrid x.2.2.2.1.val x.2.2.2.2.val x.2.2.1.val

theorem placed_blocks {m} (u : Placement m) : Blocks (placedGrid u) :=
  (blocks_draw _ _ u.2.2.2.1.property u.2.2.2.2.property _).mpr
    ((mem_filter.mp u.2.2.1.property.1).2.2)

theorem placed_injective {m} : Function.Injective (@placedGrid m) := by
  rintro ⟨r,c,⟨S,hS⟩,⟨er,her⟩,⟨ec,hec⟩⟩ ⟨r',c',⟨T,hT⟩,⟨fr,hfr⟩,⟨fc,hfc⟩⟩ he
  change drawGrid er ec S = drawGrid fr fc T at he
  obtain ⟨hr,hc⟩ := marked_projects er ec her hec S (mem_filter.mp hS.1).2.1
  obtain ⟨hr',hc'⟩ := marked_projects fr fc hfr hfc T (mem_filter.mp hT.1).2.1
  rw [he,hr'] at hr
  rw [he,hc'] at hc
  have rr : r=r' := by
    apply Fin.ext
    have eq := congrArg card hr
    simp only [card_image_of_injective _ er.injective,card_image_of_injective _ fr.injective,
      card_univ,Fintype.card_fin] at eq
    omega
  have cc : c=c' := by
    apply Fin.ext
    have eq := congrArg card hc
    simp only [card_image_of_injective _ ec.injective,card_image_of_injective _ fc.injective,
      card_univ,Fintype.card_fin] at eq
    omega
  subst r'
  subst c'
  have uniqueMap {k : ℕ} (f g : Fin k ↪o Fin (m+2)) (hg : univ.image f = univ.image g) : f = g := by
    have hcard : (univ.image f).card = k := by simp [card_image_of_injective _ f.injective]
    apply (orderEmbOfFin_unique' hcard (f := f) (by simp)).trans
    symm
    apply orderEmbOfFin_unique' hcard
    rw [hg]
    simp
  obtain rfl := uniqueMap fr er hr
  obtain rfl := uniqueMap fc ec hc
  have st : S=T := Finset.image_injective (draw_inj fr fc) he
  subst T
  rfl
end ArrayRank

namespace ArrayRank
open Finset

theorem exists_placement {m : ℕ} (hm : 1 ≤ m) (T : Grid (m+2) (m+2)) (ht : Blocks T) :
    ∃ u : Placement m, placedGrid u = T := by
  let rows := marked (T.image Prod.fst)
  let cols := marked (T.image Prod.snd)
  have hsum := axes_bound T (by omega) ht
  let r : Fin 11 := ⟨(ir (m+2) (T.image Prod.fst)).card,by omega⟩
  let c : Fin 11 := ⟨(ir (m+2) (T.image Prod.snd)).card,by omega⟩
  have hr : rows.card = r.val+2 := marked_size _
  have hc : cols.card = c.val+2 := marked_size _
  let er := rows.orderEmbOfFin hr
  let ec := cols.orderEmbOfFin hc
  have erange : univ.image er = rows := image_orderEmbOfFin_univ ..
  have ecrange : univ.image ec = cols := image_orderEmbOfFin_univ ..
  have her := ends_of_image er _ erange
  have hec := ends_of_image ec _ ecrange
  let S : Grid (r.val+2) (c.val+2) := univ.filter fun p => (er p.1, ec p.2) ∈ T
  have rang {a b : Fin (m+2)} (h : (a,b) ∈ T) :
      (∃ i, er i = a) ∧ (∃ j, ec j = b) := by
    constructor
    · have ha : a ∈ rows := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem Prod.fst h))
      simpa [← erange] using ha
    · have hb : b ∈ cols := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem Prod.snd h))
      simpa [← ecrange] using hb
  have same : drawGrid er ec S = T := by
    ext ⟨a,b⟩
    constructor
    · rintro hp
      rcases mem_image.mp hp with ⟨⟨i,j⟩,h,he⟩
      rw [← he]
      exact (mem_filter.mp h).2
    · intro h
      obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := rang h
      exact mem_image.mpr ⟨(i,j), mem_filter.mpr ⟨mem_univ _,h⟩, rfl⟩
  have marked_mem {k} {e : Fin (k+2) ↪o Fin (m+2)} {Z : Finset (Fin (m+2))}
      (he : Ends e) (i : Fin (k+2)) (hi : interiorIndex i) (hs : e i ∈ marked Z) : e i ∈ Z := by
    rcases mem_insert.mp hs with h|h
    · have : i = 0 := e.injective (h.trans he.1.symm)
      rw [this] at hi
      simp [interiorIndex] at hi
    rcases mem_insert.mp h with h|h
    · have : i = Fin.last (k+1) := e.injective (h.trans he.2.symm)
      rw [this] at hi
      simp [interiorIndex] at hi
    exact h
  have full : FullInterior S := by
    constructor
    · intro i hi
      have hrm : er i ∈ rows := erange ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨⟨a,b⟩,htab,ha⟩ := mem_image.mp (marked_mem her i hi hrm)
      change a = er i at ha
      subst a
      obtain ⟨_, ⟨j,rfl⟩⟩ := rang htab
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,htab⟩,rfl⟩
    · intro j hj
      have hcm : ec j ∈ cols := ecrange ▸ mem_image_of_mem _ (mem_univ j)
      obtain ⟨⟨a,b⟩,htab,hb⟩ := mem_image.mp (marked_mem hec j hj hcm)
      change b = ec j at hb
      subst b
      obtain ⟨⟨i,rfl⟩, _⟩ := rang htab
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,htab⟩,rfl⟩
  have hblock := (blocks_draw er ec her hec S).mp (same.symm ▸ ht)
  exact ⟨⟨r,c,⟨S,by simpa [Shapes,full,hblock] using hsum⟩,⟨er,her⟩,⟨ec,hec⟩⟩,same⟩

noncomputable def placementEquiv {m : ℕ} (hm : 1 ≤ m) :
    Placement m ≃ {T : Grid (m+2) (m+2) // Blocks T} :=
  Equiv.ofBijective (fun u => ⟨placedGrid u, placed_blocks u⟩)
    ⟨fun _ _ he => placed_injective (congrArg Subtype.val he), fun ⟨T,hT⟩ => by
      obtain ⟨u,hu⟩ := exists_placement hm T hT
      exact ⟨u, Subtype.ext hu⟩⟩
end ArrayRank

namespace ArrayCorners

open Finset OMA.S_oeis_a146125

abbrev Grid (r c : ℕ) := Finset (Fin r × Fin c)

def inAxis {n : ℕ} (s : Fin 2) (i : Fin n) : Prop :=
  if s.val = 0 then i.val + 1 < n else 0 < i.val

instance {n : ℕ} (s : Fin 2) (i : Fin n) : Decidable (inAxis s i) := by
  unfold inAxis
  infer_instance

def FourBlocks {n : ℕ} (S : Grid n n) : Prop :=
  ∀ r c : Fin 2, (S.filter (fun p => inAxis r p.1 ∧ inAxis c p.2)).card = 5

instance {n : ℕ} (S : Grid n n) : Decidable (FourBlocks S) := by
  unfold FourBlocks
  infer_instance

def SameNeighbor {n : ℕ} (S : Grid n n) : Prop :=
  ∀ p, ∃ q, Adj p q ∧ (q ∈ S ↔ p ∈ S)

instance {n : ℕ} (S : Grid n n) : Decidable (SameNeighbor S) := by
  unfold SameNeighbor Adj
  infer_instance

private abbrev Arrangement (n : ℕ) :=
  {x : Fin n → Fin n → ℕ //
    (∀ i j, IsSquare (x i j)) ∧ BlockSums (n-1) 5 x ∧
      ∀ p : Fin n × Fin n, ∃ q, Adj p q ∧ x q.1 q.2 = x p.1 p.2}

private theorem axis_iff {n : ℕ} (hn : 3 ≤ n) (r : Fin 2) (i : Fin n) :
    (r.val ≤ i.val ∧ i.val < r.val + (n-1)) ↔ inAxis r i := by
  have hi := i.isLt
  have hr := r.isLt
  unfold inAxis
  split <;> omega

private theorem blocks_iff {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Fin n → ℕ) :
    BlockSums (n-1) 5 x ↔ ∀ r c : Fin 2,
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => inAxis r p.1 ∧ inAxis c p.2), x p.1 p.2 = 5 := by
  constructor
  · intro h r c
    have hr := r.isLt
    have hc := c.isLt
    have e := h r.val c.val (by omega) (by omega)
    simpa only [← axis_iff hn, and_assoc] using e
  · intro h r c hr hc
    let r' : Fin 2 := ⟨r, by omega⟩
    let c' : Fin 2 := ⟨c, by omega⟩
    have e := h r' c'
    simpa only [← axis_iff hn, and_assoc, r', c'] using e

private theorem common_axis {n : ℕ} (hn : 3 ≤ n) (i j : Fin n)
    (h : i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1) :
    ∃ r : Fin 2, inAxis r i ∧ inAxis r j := by
  by_cases hz : i.val = 0 ∨ j.val = 0
  · refine ⟨0, ?_⟩
    simp only [inAxis, Fin.val_zero, if_true]
    omega
  · refine ⟨1, ?_⟩
    simp only [inAxis, Fin.val_one, one_ne_zero, if_false]
    omega

private theorem small_entry {n : ℕ} (hn : 3 ≤ n) (x : Arrangement n) (p : Fin n × Fin n) :
    x.val p.1 p.2 ≤ 1 := by
  obtain ⟨q,hpq,he⟩ := x.property.2.2 p
  have hne : p ≠ q := by
    rintro rfl
    rcases hpq with ⟨_,h|h⟩ | ⟨_,h|h⟩ <;> omega
  have near : (p.1.val ≤ q.1.val+1 ∧ q.1.val ≤ p.1.val+1) ∧
      (p.2.val ≤ q.2.val+1 ∧ q.2.val ≤ p.2.val+1) := by
    rcases hpq with ⟨h,h'|h'⟩ | ⟨h,h'|h'⟩ <;> simp only [h] <;> omega
  obtain ⟨r,hrp,hrq⟩ := common_axis hn _ _ near.1
  obtain ⟨c,hcp,hcq⟩ := common_axis hn _ _ near.2
  have sub : ({p,q} : Grid n n) ⊆ univ.filter (fun z => inAxis r z.1 ∧ inAxis c z.2) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h|h
    · subst z
      exact mem_filter.mpr ⟨mem_univ _,hrp,hcp⟩
    · have hzq := mem_singleton.mp h
      subst z
      exact mem_filter.mpr ⟨mem_univ _,hrq,hcq⟩
  have hle := sum_le_sum_of_subset (f := fun z : Fin n × Fin n => x.val z.1 z.2) sub
  rw [sum_pair hne, he, (blocks_iff hn x.val).mp x.property.2.1 r c] at hle
  obtain ⟨v,hv⟩ := x.property.1 p.1 p.2
  by_cases h : v ≤ 1
  · interval_cases v <;> simp_all
  · have htwo : 2 ≤ v := by omega
    nlinarith [Nat.mul_le_mul htwo htwo]

private def support {n : ℕ} (x : Arrangement n) : Grid n n :=
  univ.filter fun p => x.val p.1 p.2 = 1

private theorem entry_support {n : ℕ} (hn : 3 ≤ n) (x : Arrangement n) (p : Fin n × Fin n) :
    (if p ∈ support x then 1 else 0) = x.val p.1 p.2 := by
  have hx := small_entry hn x p
  simp only [support, mem_filter, mem_univ, true_and]
  split <;> omega

private theorem sum_support {n : ℕ} (S : Grid n n) (r c : Fin 2) :
    (∑ p ∈ univ.filter (fun p : Fin n × Fin n => inAxis r p.1 ∧ inAxis c p.2),
      if p ∈ S then 1 else 0) = (S.filter (fun p => inAxis r p.1 ∧ inAxis c p.2)).card := by
  rw [sum_boole]
  simp only [Nat.cast_id]
  apply congrArg Finset.card
  ext p
  simp [and_comm, and_left_comm, and_assoc]

private theorem support_ok {n : ℕ} (hn : 3 ≤ n) (x : Arrangement n) :
    FourBlocks (support x) ∧ SameNeighbor (support x) := by
  constructor
  · intro r c
    rw [← sum_support]
    simp_rw [entry_support hn]
    exact (blocks_iff hn x.val).mp x.property.2.1 r c
  · intro p
    obtain ⟨q,hq,he⟩ := x.property.2.2 p
    exact ⟨q,hq,by simp [support,he]⟩

theorem support_card {n : ℕ} (hn : 3 ≤ n) :
    a n = (univ.filter (fun S : Grid n n => FourBlocks S ∧ SameNeighbor S)).card := by
  classical
  let choices := univ.filter (fun S : Grid n n => FourBlocks S ∧ SameNeighbor S)
  let back (T : choices) : Arrangement n := by
    have hT : FourBlocks T.val ∧ SameNeighbor T.val := (mem_filter.mp T.property).2
    refine ⟨fun i j => if (i,j) ∈ T.val then 1 else 0, ?_, ?_, ?_⟩
    · intro i j
      by_cases h : (i,j) ∈ T.val <;> simp [h]
    · apply (blocks_iff hn _).mpr
      intro r c
      simpa only [Prod.mk.eta, sum_support] using hT.1 r c
    · intro p
      obtain ⟨q,hq,he⟩ := hT.2 p
      exact ⟨q,hq,by simp only [he]⟩
  let eqv : Arrangement n ≃ choices :=
    { toFun := fun x => ⟨support x,mem_filter.mpr ⟨mem_univ _, support_ok hn x⟩⟩
      invFun := back
      left_inv := by
        intro x
        apply Subtype.ext
        funext i j
        exact entry_support hn x (i,j)
      right_inv := by
        intro T
        apply Subtype.ext
        ext p
        simp [support,back] }
  change Nat.card (Arrangement n) = choices.card
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_coe]

end ArrayCorners

namespace ArrayRank

open Finset OMA.S_oeis_a146125

private def atRank {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p : Fin r × Fin c) := (er p.1, ec p.2)

private theorem atRank_mem {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) (p : Fin r × Fin c) : atRank er ec p ∈ drawGrid er ec S ↔ p ∈ S := by
  constructor
  · intro h
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    have h1 := er.injective (congrArg Prod.fst he)
    have h2 := ec.injective (congrArg Prod.snd he)
    exact (Prod.ext h1 h2 : q = p) ▸ hq
  · exact fun h => mem_image.mpr ⟨_,h,rfl⟩

private theorem atRank_adj {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p q : Fin r × Fin c) :
    Adj (atRank er ec p) (atRank er ec q) ↔ rankAdj (gapMask er) (gapMask ec) p q := by
  simp only [Adj, atRank, rankAdj, gap_touch, er.injective.eq_iff, ec.injective.eq_iff]

private theorem outside_empty {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) (q : Fin n × Fin n)
    (hout : q.1 ∉ Set.range er ∨ q.2 ∉ Set.range ec) : q ∉ drawGrid er ec S := by
  rintro h
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  exact hout.elim (fun h => h ⟨p.1,rfl⟩) (fun h => h ⟨p.2,rfl⟩)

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
  · rintro (⟨k,hk,hd⟩ | ⟨k,hk,hd⟩)
    · exact ⟨(k,ec p.2),Or.inr ⟨rfl,hd⟩,Or.inl hk⟩
    · exact ⟨(er p.1,k),Or.inl ⟨rfl,hd⟩,Or.inr hk⟩
  · rintro ⟨⟨u,v⟩,ha,hout⟩
    change ((er p.1 = u ∧ _) ∨ (ec p.2 = v ∧ _)) at ha
    rcases ha with ⟨rfl,hd⟩ | ⟨rfl,hd⟩
    · exact Or.inr ⟨v,hout.resolve_left (fun h => h ⟨_,rfl⟩),hd⟩
    · exact Or.inl ⟨u,hout.resolve_right (fun h => h ⟨_,rfl⟩),hd⟩

private theorem next_coordinate {n : ℕ} (hn : 2≤n) (x : Fin n) :
    ∃ y : Fin n, x.val+1=y.val ∨ y.val+1=x.val := by
  by_cases h : x.val+1<n
  · exact ⟨⟨_,h⟩,Or.inl rfl⟩
  · exact ⟨⟨x.val-1,by omega⟩,Or.inr (by simp; omega)⟩

theorem draw_valid_iff {n r c : ℕ} (hn : 2≤n) (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) : ArrayCorners.SameNeighbor (drawGrid er ec S) ↔ Valid S (gapMask er) (gapMask ec) := by
  constructor
  · intro h p
    obtain ⟨q,had,hm⟩ := h (atRank er ec p)
    by_cases hr : q.1 ∈ Set.range er
    · by_cases hc : q.2 ∈ Set.range ec
      · obtain ⟨i,hi⟩ := hr
        obtain ⟨j,hj⟩ := hc
        have hq : atRank er ec (i,j) = q := Prod.ext hi hj
        rw [← hq] at had hm
        exact Or.inr ⟨(i,j),(atRank_adj er ec _ _).mp had,
          by simpa only [atRank_mem] using hm⟩
      · have hout := Or.inr (a := q.1 ∉ Set.range er) hc
        exact Or.inl ⟨fun hp => outside_empty er ec S q hout
          (hm.mpr ((atRank_mem er ec S p).mpr hp)),
          (door_iff_outside er ec p).mpr ⟨q,had,hout⟩⟩
    · have hout := Or.inl (b := q.2 ∉ Set.range ec) hr
      exact Or.inl ⟨fun hp => outside_empty er ec S q hout
        (hm.mpr ((atRank_mem er ec S p).mpr hp)),
        (door_iff_outside er ec p).mpr ⟨q,had,hout⟩⟩
  · intro hv ⟨x,y⟩
    by_cases hx : x ∈ Set.range er
    · by_cases hy : y ∈ Set.range ec
      · obtain ⟨i,rfl⟩ := hx
        obtain ⟨j,rfl⟩ := hy
        change ∃ q, Adj (atRank er ec (i,j)) q ∧ (_ ↔ atRank er ec (i,j) ∈ _)
        rcases hv (i,j) with ⟨hp,hd⟩ | ⟨q,hq,hm⟩
        · obtain ⟨q,hq,hout⟩ := (door_iff_outside er ec _).mp hd
          exact ⟨q,hq,by simp [outside_empty er ec S q hout,atRank_mem,hp]⟩
        · exact ⟨atRank er ec q,(atRank_adj er ec _ _).mpr hq,
            by simpa only [atRank_mem] using hm⟩
      · obtain ⟨z,hz⟩ := next_coordinate hn x
        exact ⟨(z,y),Or.inr ⟨rfl,hz⟩,by
          simp [outside_empty er ec S (z,y) (Or.inr hy),outside_empty er ec S (x,y) (Or.inr hy)]⟩
    · obtain ⟨z,hz⟩ := next_coordinate hn y
      exact ⟨(x,z),Or.inl ⟨rfl,hz⟩,by
        simp [outside_empty er ec S (x,z) (Or.inl hx),outside_empty er ec S (x,y) (Or.inl hx)]⟩

end ArrayRank

/- Count the original arrays by their compressed supports and the lengths of their empty gaps. -/

namespace ArrayRank
open Finset OMA.S_oeis_a146125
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

private theorem end_sum {m r} (f : Gap (r+2) → ℕ) :
    (∑ e : EndEmb r m, f (gapMask e.val)) =
      ∑ g : Gap (r+2), embedWeight (m+2) (r+2) g.card * (if BoundaryGap g then f g else 0) := by
  classical
  change (∑ e : {e : Fin (r+2) ↪o Fin (m+2) // Ends e}, f (gapMask e.val)) = _
  rw [subtype_sum Ends (fun e => f (gapMask e))]
  simpa only [ends_gap] using gap_sum (n := m+2) (r := r+2) (fun g => if BoundaryGap g then f g else 0)

private theorem end_count {r c m} (S : Grid (r+2) (c+2)) :
    (∑ er : EndEmb r m, ∑ ec : EndEmb c m,
      if Valid S (gapMask er.val) (gapMask ec.val) then 1 else 0) =
    ∑ R : Gap (r+2), ∑ C : Gap (c+2),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        embedWeight (m+2) (r+2) R.card * embedWeight (m+2) (c+2) C.card else 0 := by
  classical
  rw [end_sum (m := m) (r := r) (fun R => ∑ ec : EndEmb c m,
      if Valid S R (gapMask ec.val) then 1 else 0)]
  apply sum_congr rfl
  intro R _
  by_cases hr : BoundaryGap R
  · simp only [hr,if_true,true_and]
    rw [end_sum (m := m) (r := c) (fun C => if Valid S R C then 1 else 0),mul_sum]
    apply sum_congr rfl
    intro C _
    by_cases hc : BoundaryGap C <;> by_cases hv : Valid S R C <;> simp [hc,hv]
  · simp [hr]

theorem a_eq_patternCount (n : ℕ) (hn : 3 ≤ n) : a n = patternCount n := by
  classical
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  let ind (T : Grid (m+2) (m+2)) : ℕ := if ArrayCorners.SameNeighbor T then 1 else 0
  calc
    _ = ∑ T : {T : Grid (m+2) (m+2) // Blocks T}, ind T.val := by
      rw [ArrayCorners.support_card hn, subtype_sum]
      change (univ.filter (fun T : Grid (m+2) (m+2) => Blocks T ∧ ArrayCorners.SameNeighbor T)).card = _
      rw [card_filter]
      apply sum_congr rfl
      intro T _
      by_cases h : Blocks T <;> by_cases h' : ArrayCorners.SameNeighbor T <;> simp [ind,h,h']
    _ = ∑ u : Placement m, ind (placedGrid u) :=
      ((placementEquiv (m := m) (by omega)).sum_comp (fun T => ind T.val)).symm
    _ = patternCount (m+2) := by
      unfold patternCount Placement
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro r _
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro c _
      rw [Fintype.sum_sigma]
      let count (S : Grid (r.val+2) (c.val+2)) := ∑ R : Gap (r.val+2), ∑ C : Gap (c.val+2),
        if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
          embedWeight (m+2) (r.val+2) R.card * embedWeight (m+2) (c.val+2) C.card else 0
      calc
        _ = ∑ S : {S : Grid (r.val+2) (c.val+2) // S ∈ Shapes r c ∧ r.val+c.val≤10}, count S.val := by
          apply sum_congr rfl
          intro S _
          rw [Fintype.sum_prod_type]
          simpa only [ind, placedGrid, draw_valid_iff (show 2 ≤ m + 2 by omega)] using end_count (m := m) S.val
        _ = _ := by
          rw [subtype_sum]
          by_cases h : r.val+c.val≤10
          · simp only [h, and_true, if_pos]
            exact Fintype.sum_extend_by_zero (Shapes r c) count
          · simp [h]
end ArrayRank

namespace ArrayRank
abbrev GapBin := Fin 12 × Fin 12 × ℕ

private def binRows : Array (List GapBin) := #[
  [],
  [],
  [],
  [],
  [(0,0,1),(0,1,5),(0,2,10),(0,3,10),(0,4,5),(0,5,1),(1,0,1),(1,1,3),(1,2,1)],
  [(0,0,1),(0,1,14),(0,2,87),(0,3,140),(0,4,71),(0,5,6),(0,6,1),(1,0,13),(1,1,20),(1,2,7),(1,3,2)],
  [(0,0,14),(0,1,112),(0,2,416),(0,3,674),(0,4,352),(0,5,68),(1,0,40),(1,1,94),(1,2,68),(1,3,18)],
  [(0,0,36),(0,1,344),(0,2,1150),(0,3,1628),(0,4,978),(0,5,240),(0,6,20),(1,0,70),(1,1,204),(1,2,194),(1,3,68),(1,4,6)],
  [(0,0,58),(0,1,474),(0,2,1382),(0,3,1812),(0,4,1104),(0,5,258),(1,0,76),(1,1,280),(1,2,370),(1,3,208),(1,4,42)],
  [(0,0,52),(0,1,340),(0,2,872),(0,3,1124),(0,4,762),(0,5,252),(0,6,30),(1,0,44),(1,1,192),(1,2,312),(1,3,224),(1,4,60)],
  [(0,0,14),(0,1,78),(0,2,174),(0,3,194),(0,4,108),(0,5,24),(1,0,14),(1,1,78),(1,2,174),(1,3,194),(1,4,108),(1,5,24)],
  [],
  [],
  [(0,1,10),(0,2,18),(0,3,6),(1,0,6),(1,1,10),(1,2,4),(2,0,4)],
  [(0,0,26),(0,1,136),(0,2,170),(0,3,52),(0,4,6),(1,0,82),(1,1,160),(1,2,66),(1,3,8),(2,0,22),(2,1,20),(2,2,6)],
  [(0,0,165),(0,1,547),(0,2,595),(0,3,244),(0,4,24),(1,0,266),(1,1,558),(1,2,374),(1,3,88),(2,0,49),(2,1,71),(2,2,25)],
  [(0,0,285),(0,1,928),(0,2,1103),(0,3,554),(0,4,96),(1,0,394),(1,1,1032),(1,2,922),(1,3,316),(1,4,24),(2,0,61),(2,1,124),(2,2,77),(2,3,14)],
  [(0,0,290),(0,1,1060),(0,2,1452),(0,3,910),(0,4,252),(0,5,24),(1,0,380),(1,1,1220),(1,2,1404),(1,3,684),(1,4,120),(2,0,48),(2,1,126),(2,2,108),(2,3,30)],
  [(0,0,166),(0,1,696),(0,2,1086),(0,3,748),(0,4,192),(1,0,224),(1,1,884),(1,2,1300),(1,3,844),(1,4,204),(2,0,22),(2,1,72),(2,2,84),(2,3,40),(2,4,6)],
  [(0,0,62),(0,1,324),(0,2,672),(0,3,692),(0,4,354),(0,5,72),(1,0,72),(1,1,360),(1,2,720),(1,3,720),(1,4,360),(1,5,72),(2,0,6),(2,1,24),(2,2,36),(2,3,24),(2,4,6)],
  [],
  [],
  [],
  [(0,1,6),(0,2,4),(1,0,10),(1,1,10),(2,0,18),(2,1,4),(3,0,6)],
  [(0,0,81),(0,1,189),(0,2,101),(0,3,10),(1,0,189),(1,1,281),(1,2,79),(2,0,101),(2,1,79),(2,2,16),(3,0,10)],
  [(0,0,325),(0,1,710),(0,2,503),(0,3,126),(0,4,6),(1,0,583),(1,1,1036),(1,2,547),(1,3,102),(2,0,241),(2,1,330),(2,2,113),(2,3,8),(3,0,30),(3,1,28),(3,2,4)],
  [(0,0,392),(0,1,1008),(0,2,912),(0,3,336),(0,4,42),(1,0,660),(1,1,1562),(1,2,1258),(1,3,398),(1,4,42),(2,0,278),(2,1,560),(2,2,352),(2,3,70),(3,0,30),(3,1,46),(3,2,16)],
  [(0,0,282),(0,1,892),(0,2,1010),(0,3,476),(0,4,78),(1,0,482),(1,1,1428),(1,2,1480),(1,3,612),(1,4,78),(2,0,196),(2,1,520),(2,2,452),(2,3,128),(3,0,16),(3,1,36),(3,2,24),(3,3,4)],
  [(0,0,118),(0,1,482),(0,2,756),(0,3,560),(0,4,192),(0,5,24),(1,0,198),(1,1,770),(1,2,1138),(1,3,782),(1,4,240),(1,5,24),(2,0,82),(2,1,294),(2,2,390),(2,3,226),(2,4,48),(3,0,4),(3,1,12),(3,2,12),(3,3,4)],
  [(0,0,6),(0,1,24),(0,2,36),(0,3,24),(0,4,6),(1,0,12),(1,1,48),(1,2,72),(1,3,48),(1,4,12),(2,0,6),(2,1,24),(2,2,36),(2,3,24),(2,4,6)],
  [],
  [],
  [],
  [],
  [(0,0,26),(0,1,82),(0,2,22),(1,0,136),(1,1,160),(1,2,20),(2,0,170),(2,1,66),(2,2,6),(3,0,52),(3,1,8),(4,0,6)],
  [(0,0,325),(0,1,583),(0,2,241),(0,3,30),(1,0,710),(1,1,1036),(1,2,330),(1,3,28),(2,0,503),(2,1,547),(2,2,113),(2,3,4),(3,0,126),(3,1,102),(3,2,8),(4,0,6)],
  [(0,0,371),(0,1,776),(0,2,517),(0,3,110),(0,4,12),(1,0,776),(1,1,1512),(1,2,884),(1,3,156),(1,4,12),(2,0,517),(2,1,884),(2,2,425),(2,3,46),(3,0,110),(3,1,156),(3,2,46),(4,0,12),(4,1,12)],
  [(0,0,202),(0,1,530),(0,2,474),(0,3,150),(0,4,6),(1,0,432),(1,1,1116),(1,2,960),(1,3,288),(1,4,12),(2,0,282),(2,1,690),(2,2,564),(2,3,162),(2,4,6),(3,0,44),(3,1,108),(3,2,84),(3,3,20),(4,0,6),(4,1,12),(4,2,6)],
  [(0,0,64),(0,1,216),(0,2,268),(0,3,144),(0,4,30),(1,0,140),(1,1,456),(1,2,544),(1,3,288),(1,4,60),(2,0,78),(2,1,240),(2,2,276),(2,3,144),(2,4,30)],
  [(0,0,6),(0,1,22),(0,2,28),(0,3,12),(1,0,16),(1,1,56),(1,2,64),(1,3,24),(2,0,12),(2,1,36),(2,2,36),(2,3,12)],
  [],
  [],
  [],
  [],
  [(0,0,1),(0,1,1),(1,0,5),(1,1,3),(2,0,10),(2,1,1),(3,0,10),(4,0,5),(5,0,1)],
  [(0,0,165),(0,1,266),(0,2,49),(1,0,547),(1,1,558),(1,2,71),(2,0,595),(2,1,374),(2,2,25),(3,0,244),(3,1,88),(4,0,24)],
  [(0,0,392),(0,1,660),(0,2,278),(0,3,30),(1,0,1008),(1,1,1562),(1,2,560),(1,3,46),(2,0,912),(2,1,1258),(2,2,352),(2,3,16),(3,0,336),(3,1,398),(3,2,70),(4,0,42),(4,1,42)],
  [(0,0,202),(0,1,432),(0,2,282),(0,3,44),(0,4,6),(1,0,530),(1,1,1116),(1,2,690),(1,3,108),(1,4,12),(2,0,474),(2,1,960),(2,2,564),(2,3,84),(2,4,6),(3,0,150),(3,1,288),(3,2,162),(3,3,20),(4,0,6),(4,1,12),(4,2,6)],
  [(0,0,78),(0,1,196),(0,2,172),(0,3,52),(1,0,196),(1,1,482),(1,2,384),(1,3,96),(2,0,172),(2,1,384),(2,2,256),(2,3,44),(3,0,52),(3,1,96),(3,2,44)],
  [(0,0,18),(0,1,52),(0,2,52),(0,3,16),(1,0,58),(1,1,168),(1,2,160),(1,3,48),(2,0,64),(2,1,180),(2,2,164),(2,3,48),(3,0,24),(3,1,64),(3,2,56),(3,3,16)],
  [(0,0,2),(0,1,6),(0,2,8),(0,3,4),(1,0,6),(1,1,22),(1,2,28),(1,3,12),(2,0,8),(2,1,28),(2,2,32),(2,3,12),(3,0,4),(3,1,12),(3,2,12),(3,3,4)],
  [],
  [],
  [],
  [],
  [(0,0,1),(0,1,13),(1,0,14),(1,1,20),(2,0,87),(2,1,7),(3,0,140),(3,1,2),(4,0,71),(5,0,6),(6,0,1)],
  [(0,0,285),(0,1,394),(0,2,61),(1,0,928),(1,1,1032),(1,2,124),(2,0,1103),(2,1,922),(2,2,77),(3,0,554),(3,1,316),(3,2,14),(4,0,96),(4,1,24)],
  [(0,0,282),(0,1,482),(0,2,196),(0,3,16),(1,0,892),(1,1,1428),(1,2,520),(1,3,36),(2,0,1010),(2,1,1480),(2,2,452),(2,3,24),(3,0,476),(3,1,612),(3,2,128),(3,3,4),(4,0,78),(4,1,78)],
  [(0,0,64),(0,1,140),(0,2,78),(1,0,216),(1,1,456),(1,2,240),(2,0,268),(2,1,544),(2,2,276),(3,0,144),(3,1,288),(3,2,144),(4,0,30),(4,1,60),(4,2,30)],
  [(0,0,18),(0,1,58),(0,2,64),(0,3,24),(1,0,52),(1,1,168),(1,2,180),(1,3,64),(2,0,52),(2,1,160),(2,2,164),(2,3,56),(3,0,16),(3,1,48),(3,2,48),(3,3,16)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0,0,14),(0,1,40),(1,0,112),(1,1,94),(2,0,416),(2,1,68),(3,0,674),(3,1,18),(4,0,352),(5,0,68)],
  [(0,0,290),(0,1,380),(0,2,48),(1,0,1060),(1,1,1220),(1,2,126),(2,0,1452),(2,1,1404),(2,2,108),(3,0,910),(3,1,684),(3,2,30),(4,0,252),(4,1,120),(5,0,24)],
  [(0,0,118),(0,1,198),(0,2,82),(0,3,4),(1,0,482),(1,1,770),(1,2,294),(1,3,12),(2,0,756),(2,1,1138),(2,2,390),(2,3,12),(3,0,560),(3,1,782),(3,2,226),(3,3,4),(4,0,192),(4,1,240),(4,2,48),(5,0,24),(5,1,24)],
  [(0,0,6),(0,1,16),(0,2,12),(1,0,22),(1,1,56),(1,2,36),(2,0,28),(2,1,64),(2,2,36),(3,0,12),(3,1,24),(3,2,12)],
  [(0,0,2),(0,1,6),(0,2,8),(0,3,4),(1,0,6),(1,1,22),(1,2,28),(1,3,12),(2,0,8),(2,1,28),(2,2,32),(2,3,12),(3,0,4),(3,1,12),(3,2,12),(3,3,4)],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0,0,36),(0,1,70),(1,0,344),(1,1,204),(2,0,1150),(2,1,194),(3,0,1628),(3,1,68),(4,0,978),(4,1,6),(5,0,240),(6,0,20)],
  [(0,0,166),(0,1,224),(0,2,22),(1,0,696),(1,1,884),(1,2,72),(2,0,1086),(2,1,1300),(2,2,84),(3,0,748),(3,1,844),(3,2,40),(4,0,192),(4,1,204),(4,2,6)],
  [(0,0,6),(0,1,12),(0,2,6),(1,0,24),(1,1,48),(1,2,24),(2,0,36),(2,1,72),(2,2,36),(3,0,24),(3,1,48),(3,2,24),(4,0,6),(4,1,12),(4,2,6)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0,0,58),(0,1,76),(1,0,474),(1,1,280),(2,0,1382),(2,1,370),(3,0,1812),(3,1,208),(4,0,1104),(4,1,42),(5,0,258)],
  [(0,0,62),(0,1,72),(0,2,6),(1,0,324),(1,1,360),(1,2,24),(2,0,672),(2,1,720),(2,2,36),(3,0,692),(3,1,720),(3,2,24),(4,0,354),(4,1,360),(4,2,6),(5,0,72),(5,1,72)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0,0,52),(0,1,44),(1,0,340),(1,1,192),(2,0,872),(2,1,312),(3,0,1124),(3,1,224),(4,0,762),(4,1,60),(5,0,252),(6,0,30)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0,0,14),(0,1,14),(1,0,78),(1,1,78),(2,0,174),(2,1,174),(3,0,194),(3,1,194),(4,0,108),(4,1,108),(5,0,24),(5,1,24)],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  []]

def rankRow (r c : ℕ) : List GapBin := binRows[r*11+c]?.getD []

def rankBin (r c b d : ℕ) : ℕ :=
  ((rankRow r c).map fun p => if b = p.1.val ∧ d = p.2.1.val then p.2.2 else 0).sum

end ArrayRank

namespace ArrayRank
open PowerSeries OMA.S_oeis_a146125

def quartic (n : ℤ) : ℤ := 70*n^4 - 752*n^3 + 3059*n^2 - 5680*n + 4357

def formula (n : ℕ) : ℤ :=
  if n < 4 then 0 else if n = 4 then 93 else if n = 5 then 2046
  else if n = 6 then 8675 else quartic n

private theorem difference (n : ℕ) (hn : 11 < n) :
    formula n = 5*formula (n-1)-10*formula (n-2)+10*formula (n-3)-5*formula (n-4)+formula (n-5) := by
  have general (i : ℕ) (hi : 7 ≤ i) : formula i = quartic i := by
    simp only [formula, if_neg (by omega : ¬i<4), if_neg (by omega : i≠4), if_neg (by omega : i≠5), if_neg (by omega : i≠6)]
  rw [general n (by omega), general (n-1) (by omega), general (n-2) (by omega), general (n-3) (by omega), general (n-4) (by omega), general (n-5) (by omega)]
  unfold quartic
  push_cast [Nat.cast_sub (by omega : 1≤n), Nat.cast_sub (by omega : 2≤n), Nat.cast_sub (by omega : 3≤n), Nat.cast_sub (by omega : 4≤n), Nat.cast_sub (by omega : 5≤n)]
  ring

theorem endpoint (hcount : ∀ n, 3 ≤ n → (a n : ℤ) = formula n) :
    type_of% @OMA.S_oeis_a146125.main := by
  have hq (n : ℕ) : (if n < 3 then (0 : ℚ) else a n) = (formula n : ℚ) := by
    by_cases hn : n < 3
    · interval_cases n <;> norm_num [formula]
    · rw [if_neg hn, ← hcount n (by omega)]
      norm_cast
  refine ⟨?_,?_⟩
  · simp_rw [hq]
    let F : PowerSeries ℚ := mk (fun n => (formula n : ℚ))
    change F * _ = _
    have c5 : C (5 : ℚ) = (5 : PowerSeries ℚ) := map_natCast C 5
    have c10 : C (10 : ℚ) = (10 : PowerSeries ℚ) := map_natCast C 10
    have c93 : C (93 : ℚ) = (93 : PowerSeries ℚ) := map_natCast C 93
    have c1581 : C (1581 : ℚ) = (1581 : PowerSeries ℚ) := map_natCast C 1581
    have c625 : C (625 : ℚ) = (625 : PowerSeries ℚ) := map_natCast C 625
    have c777 : C (777 : ℚ) = (777 : PowerSeries ℚ) := map_natCast C 777
    have c34 : C (34 : ℚ) = (34 : PowerSeries ℚ) := map_natCast C 34
    have c260 : C (260 : ℚ) = (260 : PowerSeries ℚ) := map_natCast C 260
    have c66 : C (66 : ℚ) = (66 : PowerSeries ℚ) := map_natCast C 66
    have c14 : C (14 : ℚ) = (14 : PowerSeries ℚ) := map_natCast C 14
    have hd : F*(1-X)^5 = F - C (5 : ℚ)*(F*X^1) + C (10 : ℚ)*(F*X^2) - C (10 : ℚ)*(F*X^3) + C (5 : ℚ)*(F*X^4) - (F*X^5) := by
      rw [c5,c10]
      ring
    have hh : (93*X^4 + 1581*X^5 - 625*X^6 + 777*X^7 + 34*X^8 - 260*X^9 + 66*X^10 + 14*X^11 : PowerSeries ℚ) = C (93 : ℚ)*X^4 + C (1581 : ℚ)*X^5 - C (625 : ℚ)*X^6 + C (777 : ℚ)*X^7 + C (34 : ℚ)*X^8 - C (260 : ℚ)*X^9 + C (66 : ℚ)*X^10 + C (14 : ℚ)*X^11 := by
      rw [c93, c1581, c625, c777, c34, c260, c66, c14]
    rw [hd,hh]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, F, coeff_mk]
    by_cases hn : n ≤ 11
    · interval_cases n <;> norm_num [formula, quartic]
    · have h : (formula n : ℚ) = 5*formula (n-1)-10*formula (n-2)+10*formula (n-3)-5*formula (n-4)+formula (n-5) := by
        exact_mod_cast difference n (by omega)
      simp only [if_pos (by omega : 1 ≤ n), if_pos (by omega : 2 ≤ n), if_pos (by omega : 3 ≤ n), if_pos (by omega : 4 ≤ n), if_pos (by omega : 5 ≤ n), if_pos (by omega : 6 ≤ n), if_pos (by omega : 7 ≤ n), if_pos (by omega : 8 ≤ n), if_pos (by omega : 9 ≤ n), if_pos (by omega : 10 ≤ n), if_pos (by omega : 11 ≤ n), if_neg (by omega : n-4 ≠ 0), if_neg (by omega : n-5 ≠ 0), if_neg (by omega : n-6 ≠ 0), if_neg (by omega : n-7 ≠ 0), if_neg (by omega : n-8 ≠ 0), if_neg (by omega : n-9 ≠ 0), if_neg (by omega : n-10 ≠ 0), if_neg (by omega : n-11 ≠ 0)]
      linarith
  · intro n hn
    simp only [hcount n (by omega), hcount (n-1) (by omega), hcount (n-2) (by omega), hcount (n-3) (by omega), hcount (n-4) (by omega), hcount (n-5) (by omega)]
    exact difference n hn
end ArrayRank

/- Evaluate the binomial weights in the histogram. The sum is a quartic for large boards. Check the small boards individually. -/

namespace ArrayRank

open Finset

private def binSum {α : Type} [AddCommMonoid α] (f : Fin 11 → Fin 11 → GapBin → α) : α :=
  ∑ r : Fin 11, ∑ c : Fin 11, ((rankRow r c).map (f r c)).sum

private def squareCount (n : ℕ) : ℕ :=
  binSum fun r c p => p.2.2 * (embedWeight n (r.val+2) p.1 * embedWeight n (c.val+2) p.2.1)

private theorem sum_row (L : List GapBin) (w : Fin 12 → Fin 12 → ℕ) :
    (∑ b : Fin 12, ∑ d : Fin 12,
      (L.map (fun p => if b.val=p.1.val ∧ d.val=p.2.1.val then p.2.2 else 0)).sum * w b d) =
      (L.map (fun p => p.2.2 * w p.1 p.2.1)).sum := by
  induction L with
  | nil => simp only [List.map_nil,List.sum_nil,zero_mul,sum_const_zero]
  | cons v L ih =>
    have one : (∑ b : Fin 12, ∑ d : Fin 12,
        (if b.val=v.1.val ∧ d.val=v.2.1.val then v.2.2 else 0) * w b d) = v.2.2 * w v.1 v.2.1 := by
      simp only [Fin.val_inj,ite_and,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,
        sum_ite_eq', mem_univ, if_true]
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,one,ih]

private theorem dense_eq_square (n : ℕ) :
    (∑ r : Fin 11, ∑ c : Fin 11, ∑ b : Fin 12, ∑ d : Fin 12,
      rankBin r c b d * (embedWeight n (r.val+2) b * embedWeight n (c.val+2) d)) = squareCount n := by
  unfold squareCount binSum rankBin
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro c _
  exact sum_row _ _

private def scaledGap (z : ℤ) (r b : ℕ) : ℤ :=
  let x := z-r-1
  match b with
  | 1 => 24
  | 2 => 24*x
  | 3 => 12*x*(x-1)
  | 4 => 4*x*(x-1)*(x-2)
  | 5 => x*(x-1)*(x-2)*(x-3)
  | _ => 0

private theorem scaledGap_eq (n r b : ℕ) (hn : 17≤n) (hr : r≤12) (hb : b≤5) :
    24*(embedWeight n r b : ℤ) = scaledGap n r b := by
  have hle : r+b ≤ n := by omega
  have he := congrArg (Nat.cast : ℕ → ℤ) (Nat.descFactorial_eq_factorial_mul_choose (n-r-1) (b-1))
  interval_cases b <;>
    simp only [scaledGap,embedWeight,if_pos hle] <;>
    norm_num [Nat.descFactorial, Nat.factorial, Nat.cast_sub (by omega : r≤n),
      Nat.cast_sub (by omega : 1≤n-r), Nat.cast_sub (by omega : 1≤n-r-1),
      Nat.cast_sub (by omega : 2≤n-r-1), Nat.cast_sub (by omega : 3≤n-r-1),
      show n≠r by omega] at he ⊢ <;> first | (solve | ring) | linear_combination -24*he | linear_combination -12*he | linear_combination -4*he | linear_combination -he



private theorem goodBins : ∀ r c : Fin 11, ∀ p ∈ rankRow r c,
    p.1.val = 0 ∨ p.2.1.val = 0 ∨ p.1.val+p.2.1.val ≤ 6 := by decide +kernel

private def weighted (z : ℤ) (r c : Fin 11) (p : GapBin) : ℤ :=
  p.2.2 * (scaledGap z (r.val+2) p.1 * scaledGap z (c.val+2) p.2.1)

private theorem lift_pair (n : ℕ) (hn : 17≤n) (r c : Fin 11) (p : GapBin) (hp : p∈rankRow r c) :
    576*((p.2.2 * (embedWeight n (r.val+2) p.1 * embedWeight n (c.val+2) p.2.1) : ℕ) : ℤ) =
        weighted n r c p := by
  have hr : r.val+2 ≤ 12 := by omega
  have hc : c.val+2 ≤ 12 := by omega
  rcases goodBins r c p hp with hb|hd|hbd
  · simp [hb,embedWeight,weighted,scaledGap, show n≠r.val+2 by omega]
  · simp [hd,embedWeight,weighted,scaledGap, show n≠c.val+2 by omega]
  · by_cases hb : p.1.val=0
    · simp [hb,embedWeight,weighted,scaledGap, show n≠r.val+2 by omega]
    by_cases hd : p.2.1.val=0
    · simp [hd,embedWeight,weighted,scaledGap, show n≠c.val+2 by omega]
    simp only [weighted,Nat.cast_mul,← scaledGap_eq n _ _ hn hr (by omega : p.1.val≤5),
      ← scaledGap_eq n _ _ hn hc (by omega : p.2.1.val≤5)]
    ring

private theorem scale_square (n : ℕ) (hn : 17≤n) :
    576*(squareCount n : ℤ) = binSum (weighted n) := by
  unfold squareCount binSum
  simp only [Nat.cast_sum,Nat.cast_list_sum,List.map_map,mul_sum,
    ← List.sum_map_mul_left, Function.comp_apply]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro c _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  exact lift_pair n hn r c p hp

private def L0 (n : ℤ) := (n-1)*(n-2)*(n-3)*(n-4)
private def L1 (n : ℤ) := -4*n*(n-2)*(n-3)*(n-4)
private def L2 (n : ℤ) := 6*n*(n-1)*(n-3)*(n-4)
private def L3 (n : ℤ) := -4*n*(n-1)*(n-2)*(n-4)
private def L4 (n : ℤ) := n*(n-1)*(n-2)*(n-3)

private theorem inter_pair (n : ℤ) (r c b d : ℕ) (h : b=0 ∨ d=0 ∨ b+d≤6) :
    24*(scaledGap n r b * scaledGap n c d) =
      L0 n*(scaledGap 0 r b * scaledGap 0 c d)
    + L1 n*(scaledGap 1 r b * scaledGap 1 c d)
    + L2 n*(scaledGap 2 r b * scaledGap 2 c d)
    + L3 n*(scaledGap 3 r b * scaledGap 3 c d)
    + L4 n*(scaledGap 4 r b * scaledGap 4 c d) := by
  rcases h with rfl|rfl|h
  · simp [scaledGap]
  · simp [scaledGap]
  · have hb : b≤6 := by omega
    have hd : d≤6 := by omega
    interval_cases b <;> interval_cases d <;> first | omega | (simp only [scaledGap,L0,L1,L2,L3,L4]; ring)

private theorem inter_total (n : ℤ) :
    24*binSum (weighted n) = L0 n*binSum (weighted 0) + L1 n*binSum (weighted 1) +
      L2 n*binSum (weighted 2) + L3 n*binSum (weighted 3) + L4 n*binSum (weighted 4) := by
  unfold binSum
  simp only [mul_sum,← sum_add_distrib,← List.sum_map_mul_left,← List.sum_map_add]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro c _
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  unfold weighted
  linear_combination (p.2.2:ℤ) * inter_pair n (r.val+2) (c.val+2) p.1 p.2.1 (goodBins r c p hp)

private theorem end_polynomial (n : ℤ) : binSum (weighted n) = 576*quartic n := by
  have h0 : binSum (weighted 0) = (2509632 : ℤ) := by decide +kernel
  have h1 : binSum (weighted 1) = (607104 : ℤ) := by decide +kernel
  have h2 : binSum (weighted 2) = (194112 : ℤ) := by decide +kernel
  have h3 : binSum (weighted 3) = (123264 : ℤ) := by decide +kernel
  have h4 : binSum (weighted 4) = (214848 : ℤ) := by decide +kernel
  have hh := inter_total n
  rw [h0,h1,h2,h3,h4] at hh
  unfold L0 L1 L2 L3 L4 at hh
  unfold quartic
  apply (mul_left_cancel₀ (show (24:ℤ)≠0 by decide))
  linear_combination hh

private theorem smallSquare : ∀ n : Fin 17, 3≤n.val → (squareCount n : ℤ) = formula n := by
  decide +kernel

theorem patternCount_formula_of_bins (n : ℕ) (hn : 3≤n)
    (h : patternCount n = ∑ r : Fin 11, ∑ c : Fin 11, ∑ b : Fin 12, ∑ d : Fin 12,
      rankBin r c b d * (embedWeight n (r.val+2) b * embedWeight n (c.val+2) d)) :
    (patternCount n : ℤ) = formula n := by
  rw [h, dense_eq_square]
  by_cases ht : n<17
  · exact smallSquare ⟨n,ht⟩ hn
  · have hh := scale_square n (by omega)
    rw [end_polynomial] at hh
    simp only [formula,if_neg (by omega : ¬ n<4),if_neg (by omega : n≠4),
      if_neg (by omega : n≠5), if_neg (by omega : n≠6)]
    linarith

end ArrayRank

namespace ArrayRank
open Finset

def rankGapGroup (r b : ℕ) : Finset (Gap r) :=
  univ.filter fun R => BoundaryGap R ∧ R.card = b

def rankHistogram (r c b d : ℕ) : ℕ :=
  ∑ S ∈ Shapes r c, ∑ R ∈ rankGapGroup (r+2) b,
    ∑ C ∈ rankGapGroup (c+2) d, if Valid S R C then 1 else 0

private theorem boundedGap {r} (hr : r ≤ 10) (g : Gap (r+2)) (h : BoundaryGap g) :
    g.card < 12 := by
  have hsub : g ⊆ (univ.erase (0 : Fin (r+2+1))).erase (Fin.last (r+2)) := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => h.2 (e ▸ hx),mem_erase.mpr ⟨fun e => h.1 (e ▸ hx),mem_univ _⟩⟩
  have hne : Fin.last (r+2) ≠ (0 : Fin (r+2+1)) := by
    intro e
    have := congrArg Fin.val e
    simp at this
  have hh := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hne,mem_univ _⟩),card_erase_of_mem (mem_univ _)] at hh
  simp only [card_univ,Fintype.card_fin] at hh
  omega

private theorem groupedGaps {r} (hr : r ≤ 10) (f : Gap (r+2) → ℕ) :
    (∑ b : Fin 12, ∑ g ∈ rankGapGroup (r+2) b, f g) =
    ∑ g, if BoundaryGap g then f g else 0 := by
  unfold rankGapGroup
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro g _
  by_cases hg : BoundaryGap g
  · let b : Fin 12 := ⟨g.card,boundedGap hr g hg⟩
    have he (z : Fin 12) : (g.card=z.val) ↔ b=z := (Fin.ext_iff (a:=b) (b:=z)).symm
    simp [hg,he]
  · simp [hg]

theorem patternCount_histogram (n : ℕ) : patternCount n =
    ∑ r : Fin 11, ∑ c : Fin 11, if r.val+c.val≤10 then
    ∑ b : Fin 12, ∑ d : Fin 12, rankHistogram r c b d *
      (embedWeight n (r.val+2) b * embedWeight n (c.val+2) d) else 0 := by
  unfold patternCount
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro c _
  split <;> [skip; rfl]
  let f (S : Grid (r.val+2) (c.val+2)) (R : Gap (r.val+2)) (C : Gap (c.val+2)) :=
    if Valid S R C then embedWeight n (r.val+2) R.card * embedWeight n (c.val+2) C.card else 0
  have grouped (b d : Fin 12) :
      rankHistogram r c b d * (embedWeight n (r.val+2) b * embedWeight n (c.val+2) d) =
        ∑ S ∈ Shapes r c, ∑ R ∈ rankGapGroup (r.val+2) b, ∑ C ∈ rankGapGroup (c.val+2) d, f S R C := by
    simp only [rankHistogram, sum_mul]
    apply sum_congr rfl
    intro S hS
    apply sum_congr rfl
    intro R hR
    apply sum_congr rfl
    intro C hC
    have h₁ := (mem_filter.mp hR).2.2
    have h₂ := (mem_filter.mp hC).2.2
    dsimp only [f]
    rw [h₁,h₂]
    split <;> simp
  simp_rw [grouped]
  have row (b : Fin 12) :
      (∑ d : Fin 12, ∑ S ∈ Shapes r c, ∑ R ∈ rankGapGroup (r.val+2) b,
        ∑ C ∈ rankGapGroup (c.val+2) d, f S R C) =
      ∑ S ∈ Shapes r c, ∑ R ∈ rankGapGroup (r.val+2) b, ∑ C, if BoundaryGap C then f S R C else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro S hS
    rw [sum_comm]
    apply sum_congr rfl
    intro R hR
    exact groupedGaps (by omega : c.val ≤ 10) _
  simp_rw [row]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [groupedGaps (by omega : r.val ≤ 10)]
  apply sum_congr rfl
  intro R _
  by_cases hR : BoundaryGap R
  · simp only [hR,true_and,if_true]
    apply sum_congr rfl
    intro C _
    by_cases hC : BoundaryGap C <;> simp [hC,f]
  · simp [hR]

end ArrayRank

namespace ArrayRank
open Finset

def rowLimit (c : ℕ) := 2^(c+2)
def rowMask (c : ℕ) := rowLimit c-1
def innerMask (c : ℕ) := rowMask c-1-2^(c+1)
def bitCount (w x : ℕ) : ℕ := (univ.filter fun j : Fin w => x.testBit j).card
def leftCost (c x : ℕ) := bitCount (c+1) x
def rightCost (c x : ℕ) := bitCount (c+1) (x >>> 1)
def oneNeeds (c gap x : ℕ) : ℕ :=
  let allowed := (2^(c+1)-1) ^^^ gap
  let same := ((x &&& allowed) <<< 1) ||| ((x >>> 1) &&& allowed)
  x &&& (rowMask c ^^^ same)
def zeroNeeds (c gap x : ℕ) : ℕ :=
  let allowed := (2^(c+1)-1) ^^^ gap
  let z := rowMask c ^^^ x
  let same := ((z &&& allowed) <<< 1) ||| ((z >>> 1) &&& allowed) ||| gap ||| (gap <<< 1)
  z &&& (rowMask c ^^^ same)

/-- Whether the marked row's horizontal and vertical neighbors support each cell.
Missing outer rows are encoded as none; an expanded gap is an all-zero neighbor row. -/
def goodRow (c gap x : ℕ) (up down : Option ℕ) : Prop :=
  let vo := up.getD 0 ||| down.getD 0
  let vz := (rowMask c ^^^ up.getD (rowMask c)) ||| (rowMask c ^^^ down.getD (rowMask c))
  (oneNeeds c gap x &&& vo = oneNeeds c gap x) ∧
    (zeroNeeds c gap x &&& vz = zeroNeeds c gap x)

instance (c gap x : ℕ) (up down : Option ℕ) : Decidable (goodRow c gap x up down) := by
  unfold goodRow
  infer_instance

def rowBefore {r c} (rows : Fin (r+2) → Fin (rowLimit c)) (rg : ℕ) (i : Fin (r+2)) : Option ℕ :=
  if h : 0 < i.val then
    some (if rg.testBit (i.val-1) then 0 else (rows ⟨i.val-1,by omega⟩).val)
  else none
def rowAfter {r c} (rows : Fin (r+2) → Fin (rowLimit c)) (rg : ℕ) (i : Fin (r+2)) : Option ℕ :=
  if h : i.val+1 < r+2 then
    some (if rg.testBit i.val then 0 else (rows ⟨i.val+1,h⟩).val)
  else none

def RowOK {r c} (rows : Fin (r+2) → Fin (rowLimit c)) (rg cg : ℕ) : Prop :=
  (∀ i : Fin r, (rows i.succ.castSucc).val ≠ 0) ∧
  (∀ j : Fin c, ∃ i, (rows i).val.testBit (j.val+1) = true) ∧
  (∀ i, goodRow c cg (rows i) (rowBefore rows rg i) (rowAfter rows rg i)) ∧
  (leftCost c (rows 0) + ∑ i : Fin r, leftCost c (rows i.succ.castSucc) = 5) ∧
  (rightCost c (rows 0) + ∑ i : Fin r, rightCost c (rows i.succ.castSucc) = 5) ∧
  leftCost c (rows 0) = leftCost c (rows (Fin.last (r+1))) ∧
  rightCost c (rows 0) = rightCost c (rows (Fin.last (r+1)))

instance {r c} (rows : Fin (r+2) → Fin (rowLimit c)) (rg cg : ℕ) : Decidable (RowOK rows rg cg) := by
  unfold RowOK
  infer_instance

def rowHistogram (r c b d : ℕ) : ℕ :=
  ∑ cg : Fin (2^(c+1)), if bitCount (c+1) cg = d then
    ∑ rows : Fin (r+2) → Fin (rowLimit c), ∑ rg : Fin (2^(r+1)),
      if bitCount (r+1) rg = b ∧ RowOK rows rg cg then 1 else 0
  else 0

end ArrayRank

namespace ArrayRank
open Finset

structure RowState where
  prev : Option ℕ
  curr : ℕ
  covered : ℕ
  left : ℕ
  right : ℕ
  deriving DecidableEq

def gapNeighbor (cut : Bool) (x : ℕ) : Option ℕ := some (if cut then 0 else x)

def initialRow (c x : ℕ) : RowState :=
  ⟨none,x,x,5-leftCost c x,5-rightCost c x⟩

def startOK (c x : ℕ) : Prop := leftCost c x ≤ 5 ∧ rightCost c x ≤ 5
instance (c x : ℕ) : Decidable (startOK c x) := by unfold startOK; infer_instance

def nextOK (c cg : ℕ) (s : RowState) (x : ℕ) (cut : Bool) : Prop :=
  x ≠ 0 ∧ leftCost c x ≤ s.left ∧ rightCost c x ≤ s.right ∧
    goodRow c cg s.curr s.prev (gapNeighbor cut x)
instance (c cg : ℕ) (s : RowState) (x : ℕ) (cut : Bool) : Decidable (nextOK c cg s x cut) := by
  unfold nextOK; infer_instance

def advance (c : ℕ) (s : RowState) (x : ℕ) (cut : Bool) : RowState :=
  ⟨gapNeighbor cut s.curr,x,s.covered ||| x,s.left-leftCost c x,s.right-rightCost c x⟩

def finishOK (c cg first : ℕ) (s : RowState) (x : ℕ) (cut : Bool) : Prop :=
  s.left=0 ∧ s.right=0 ∧
  leftCost c x = leftCost c first ∧ rightCost c x = rightCost c first ∧
  (∀ j : Fin c, (s.covered ||| x).testBit (j.val+1)=true) ∧
  goodRow c cg s.curr s.prev (gapNeighbor cut x) ∧
  goodRow c cg x (gapNeighbor cut s.curr) none
instance (c cg first : ℕ) (s : RowState) (x : ℕ) (cut : Bool) : Decidable (finishOK c cg first s x cut) := by
  unfold finishOK; infer_instance

def cutNum (b : Bool) : ℕ := if b then 1 else 0

def runRows {c : ℕ} (cg first : ℕ) : (k : ℕ) →
    RowState → (Fin (k+1) → Fin (rowLimit c)) → (Fin (k+1) → Bool) → Prop
  | 0, s, xs, cuts => finishOK c cg first s (xs 0) (cuts 0)
  | k+1, s, xs, cuts =>
    nextOK c cg s (xs 0) (cuts 0) ∧
      runRows cg first k (advance c s (xs 0) (cuts 0)) (Fin.tail xs) (Fin.tail cuts)

instance {c : ℕ} (cg first k : ℕ) (s : RowState) (xs : Fin (k+1) → Fin (rowLimit c))
    (cuts : Fin (k+1) → Bool) : Decidable (runRows cg first k s xs cuts) := by
  induction k generalizing s with
  | zero => unfold runRows; infer_instance
  | succ k ih => unfold runRows; letI := ih (advance c s (xs 0) (cuts 0)) (Fin.tail xs) (Fin.tail cuts); infer_instance

def walk (r c b cg first : ℕ) (s : RowState) : ℕ :=
  match r with
  | 0 => if s.left=0 ∧ s.right=0 then
      ∑ x : Fin (rowLimit c), ∑ cut : Bool,
       if cutNum cut=b ∧ finishOK c cg first s x cut then 1 else 0
    else 0
  | k+1 => if s.left+s.right < k+1 then 0 else
      ∑ x : Fin (rowLimit c), if x.val ≠ 0 ∧ leftCost c x ≤ s.left ∧ rightCost c x ≤ s.right then
        ∑ cut : Bool, if cutNum cut ≤ b ∧ goodRow c cg s.curr s.prev (gapNeighbor cut x) then
          walk k c (b-cutNum cut) cg first (advance c s x cut) else 0
      else 0

def transfer (r c b d : ℕ) : ℕ :=
  ∑ cg : Fin (2^(c+1)), if bitCount (c+1) cg=d then
    ∑ first : Fin (rowLimit c), if startOK c first then
      walk r c b cg first (initialRow c first) else 0
  else 0

end ArrayRank

namespace ArrayRank

def fastPop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x%2 + fastPop k (x/2)

def masksWith (c l r : ℕ) (last : Bool) : List ℕ :=
  (List.range (2^(c+2))).filter fun x =>
    let a := fastPop (c+1) x
    let b := fastPop (c+1) (x/2)
    if last then a==l && b==r else x != 0 && a≤l && b≤r

def sumNatList (xs : List ℕ) (f : ℕ → ℕ) : ℕ :=
  xs.foldr (fun x a => f x + a) 0

def packUnit : ℕ := 2^160

def fastWalk (c gap topL topR : ℕ) : (remaining curr needO needZ used l r : ℕ) → ℕ
  | 0, curr, one, off, used, l, r =>
    if l+r != 0 then 0 else
    sumNatList (masksWith c topL topR true) fun x =>
      if ((used ||| x) &&& innerMask c)!=innerMask c then 0 else
      let no := oneNeeds c gap x
      let nz := zeroNeeds c gap x
      (if (one &&& x) == one && (off &&& x) == 0 &&
           (no &&& curr) == no && (nz &&& curr)==0 then 1 else 0) +
      (if one == 0 && no == 0 then packUnit else 0)
  | k+1, curr, one, off, used, l, r =>
    if l+r<k+1 then 0 else
    sumNatList (masksWith c l r false) fun x =>
      let a := fastPop (c+1) x
      let b := fastPop (c+1) (x/2)
      let no := oneNeeds c gap x
      let nz := zeroNeeds c gap x
      let covered := used ||| x
      (if (one &&& x) == one && (off &&& x) == 0 then
        fastWalk c gap topL topR k x (no &&& (rowMask c ^^^ curr)) (nz &&& curr) covered (l-a) (r-b)
       else 0) +
      (if one == 0 then
        packUnit * fastWalk c gap topL topR k x no 0 covered (l-a) (r-b)
       else 0)

def fastFirst (r c gap x : ℕ) : ℕ :=
  let a := fastPop (c+1) x
  let b := fastPop (c+1) (x/2)
  if a≤5 && b≤5 then
    fastWalk c gap a b r x (oneNeeds c gap x) (zeroNeeds c gap x) x (5-a) (5-b)
  else 0

def fastColumn (r c gap : ℕ) : ℕ :=
  sumNatList (List.range (2^(c+2))) (fastFirst r c gap)

end ArrayRank

namespace ArrayRank
structure EvalContext where
  rows : ℕ → ℕ → Bool → List ℕ
  needs : ℕ → ℕ
  emptyNeeds : ℕ → ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ

def exactContext (c gap : ℕ) : EvalContext where
  rows := masksWith c
  needs := oneNeeds c gap
  emptyNeeds := zeroNeeds c gap
  left := fastPop (c+1)
  right := fun x => fastPop (c+1) (x/2)
def tableWalk (ctx : EvalContext) (c topL topR : ℕ) : (remaining curr needO needZ used l r : ℕ) → ℕ
  | 0, curr, one, off, used, l, r =>
    if l+r != 0 then 0 else
    sumNatList (ctx.rows topL topR true) fun x =>
      if ((used ||| x) &&& innerMask c)!=innerMask c then 0 else
      let no := ctx.needs x
      let nz := ctx.emptyNeeds x
      (if (one &&& x) == one && (off &&& x) == 0 &&
           (no &&& curr) == no && (nz &&& curr)==0 then 1 else 0) +
      (if one == 0 && no == 0 then packUnit else 0)
  | k+1, curr, one, off, used, l, r =>
    if l+r<k+1 then 0 else
    sumNatList (ctx.rows l r false) fun x =>
      let a := ctx.left x
      let b := ctx.right x
      let no := ctx.needs x
      let nz := ctx.emptyNeeds x
      let covered := used ||| x
      (if (one &&& x) == one && (off &&& x) == 0 then
        tableWalk ctx c topL topR k x (no &&& (rowMask c ^^^ curr)) (nz &&& curr) covered (l-a) (r-b)
       else 0) +
      (if one == 0 then
        packUnit * tableWalk ctx c topL topR k x no 0 covered (l-a) (r-b)
       else 0)


theorem tableWalk_exact (c gap topL topR k curr one off used l r) :
    tableWalk (exactContext c gap) c topL topR k curr one off used l r =
    fastWalk c gap topL topR k curr one off used l r := by
  induction k generalizing curr one off used l r with
  | zero => rfl
  | succ k ih => simp only [tableWalk, fastWalk, ih] <;> rfl

def tableFirst (ctx : EvalContext) (r c x : ℕ) : ℕ :=
  let a := ctx.left x
  let b := ctx.right x
  if a≤5 && b≤5 then tableWalk ctx c a b r x (ctx.needs x) (ctx.emptyNeeds x) x (5-a) (5-b) else 0

theorem tableFirst_exact (r c gap x) :
    tableFirst (exactContext c gap) r c x = fastFirst r c gap x := by
  unfold tableFirst fastFirst
  simp only [tableWalk_exact]
  rfl

end ArrayRank

namespace ArrayRank
private def rows0 : Array (List ℕ) := #[
  [],
  [0],
  [2],
  [2],
  [2],
  [],
  [2],
  [],
  [2],
  [],
  [2],
  [],
  [1],
  [1],
  [1,2,3],
  [3],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  [],
  [1,2,3],
  []
]
private def rows1 : Array (List ℕ) := #[
  [],
  [0],
  [4],
  [4],
  [4],
  [],
  [4],
  [],
  [4],
  [],
  [4],
  [],
  [1],
  [1],
  [1,2,4,5],
  [2,5],
  [1,2,4,5,6],
  [6],
  [1,2,4,5,6],
  [],
  [1,2,4,5,6],
  [],
  [1,2,4,5,6],
  [],
  [1],
  [],
  [1,2,3,4,5],
  [3],
  [1,2,3,4,5,6,7],
  [7],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1],
  [],
  [1,2,3,4,5],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1],
  [],
  [1,2,3,4,5],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1],
  [],
  [1,2,3,4,5],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  [],
  [1,2,3,4,5,6,7],
  []
]
private def rows2 : Array (List ℕ) := #[
  [],
  [0],
  [8],
  [8],
  [8],
  [],
  [8],
  [],
  [8],
  [],
  [8],
  [],
  [1],
  [1],
  [1,2,4,8,9],
  [2,4,9],
  [1,2,4,8,9,10,12],
  [10,12],
  [1,2,4,8,9,10,12],
  [],
  [1,2,4,8,9,10,12],
  [],
  [1,2,4,8,9,10,12],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9],
  [3,5],
  [1,2,3,4,5,6,8,9,10,11,12,13],
  [6,11,13],
  [1,2,3,4,5,6,8,9,10,11,12,13,14],
  [14],
  [1,2,3,4,5,6,8,9,10,11,12,13,14],
  [],
  [1,2,3,4,5,6,8,9,10,11,12,13,14],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13],
  [7],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  [15],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],
  []
]
private def rows3 : Array (List ℕ) := #[
  [],
  [0],
  [16],
  [16],
  [16],
  [],
  [16],
  [],
  [16],
  [],
  [16],
  [],
  [1],
  [1],
  [1,2,4,8,16,17],
  [2,4,8,17],
  [1,2,4,8,16,17,18,20,24],
  [18,20,24],
  [1,2,4,8,16,17,18,20,24],
  [],
  [1,2,4,8,16,17,18,20,24],
  [],
  [1,2,4,8,16,17,18,20,24],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9,16,17],
  [3,5,9],
  [1,2,3,4,5,6,8,9,10,12,16,17,18,19,20,21,24,25],
  [6,10,12,19,21,25],
  [1,2,3,4,5,6,8,9,10,12,16,17,18,19,20,21,22,24,25,26,28],
  [22,26,28],
  [1,2,3,4,5,6,8,9,10,12,16,17,18,19,20,21,22,24,25,26,28],
  [],
  [1,2,3,4,5,6,8,9,10,12,16,17,18,19,20,21,22,24,25,26,28],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9,16,17],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,18,19,20,21,24,25],
  [7,11,13],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29],
  [14,23,27,29],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30],
  [30],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9,16,17],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,18,19,20,21,24,25],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],
  [15],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
  [31],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9,16,17],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,18,19,20,21,24,25],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],
  []
]
private def rows4 : Array (List ℕ) := #[
  [],
  [0],
  [32],
  [32],
  [32],
  [],
  [32],
  [],
  [32],
  [],
  [32],
  [],
  [1],
  [1],
  [1,2,4,8,16,32,33],
  [2,4,8,16,33],
  [1,2,4,8,16,32,33,34,36,40,48],
  [34,36,40,48],
  [1,2,4,8,16,32,33,34,36,40,48],
  [],
  [1,2,4,8,16,32,33,34,36,40,48],
  [],
  [1,2,4,8,16,32,33,34,36,40,48],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9,16,17,32,33],
  [3,5,9,17],
  [1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,35,36,37,40,41,48,49],
  [6,10,12,18,20,24,35,37,41,49],
  [1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,56],
  [38,42,44,50,52,56],
  [1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,56],
  [],
  [1,2,3,4,5,6,8,9,10,12,16,17,18,20,24,32,33,34,35,36,37,38,40,41,42,44,48,49,50,52,56],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9,16,17,32,33],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,18,19,20,21,24,25,32,33,34,35,36,37,40,41,48,49],
  [7,11,13,19,21,25],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,39,40,41,42,43,44,45,48,49,50,51,52,53,56,57],
  [14,22,26,28,39,43,45,51,53,57],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,48,49,50,51,52,53,54,56,57,58,60],
  [46,54,58,60],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,28,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,48,49,50,51,52,53,54,56,57,58,60],
  [],
  [1],
  [],
  [1,2,3,4,5,8,9,16,17,32,33],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,18,19,20,21,24,25,32,33,34,35,36,37,40,41,48,49],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,33,34,35,36,37,38,39,40,41,42,43,44,45,48,49,50,51,52,53,56,57],
  [15,23,27,29],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61],
  [30,47,55,59,61],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62],
  [62],
  [1],
  [],
  [1,2,3,4,5,8,9,16,17,32,33],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,16,17,18,19,20,21,24,25,32,33,34,35,36,37,40,41,48,49],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,32,33,34,35,36,37,38,39,40,41,42,43,44,45,48,49,50,51,52,53,56,57],
  [],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61],
  [31],
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],
  [63]
]
def cachedLists : ℕ → Array (List ℕ)
  | 0 => rows0
  | 1 => rows1
  | 2 => rows2
  | 3 => rows3
  | 4 => rows4
  | _ => #[]
private def cells0 : Array ℕ := #[
  1346771200,
  1396838656
]
private def cells1 : Array ℕ := #[
  22288097109241495607465742336,
  22307402124976722849413992448,
  22365496677448982819248541696,
  22423487337858622268496941056
]
private def cells2 : Array ℕ := #[
  23068300800017318368764031748984158224415766343497078809689720957345273544704,
  23070067215709786042225096003005306154023544934997584389558186731294748114944,
  23068300853924047666600611614281380300383369503249839666039081545590277996544,
  23073600963759236145179412111641253820483272251177714126030343899975375716352,
  23082435792220055369596870853393287997664691956492501807299470485001588506624,
  23084202207912523043057935107414435927272470547993007387167936258951063076864,
  23089503342225684873360473163061110440385347899525773360220195636934621593600,
  23094803452060873351939273660420983960485250647453647820211457991319719313408
]
private def cells3 : Array ℕ := #[
  588127667631163504049893102393007763391978894021213025572572101699998195628649893911578896384839373855589550777234414513413015926102255428121657259118755730302447729743726972843075462809780224,
  588132018580815907535442684378953194892416406325902425696901621965566040503069853258373255846356101638500293300391192770363766280490884798985245062836902563449352778790566424723778538153443328,
  588127667639462281921323979390300489256506134245694431942402506270174665293553877496745411155284484919597871625479587043825984428540895924534156797072248782297113456964482036384377169515642880,
  588140720753989248585349600048464954357515338722747273686526035472330360843079599115627350077843066842480638934032528219332835636114189529911472308604904747973550501517220855572648613194498048,
  588127667631163519879053892060708017521275647538135476721477421897260169607940507357805596929138861175960978152296466669152381744540219627421853748715185468903976508438619502702512875043291136,
  588132018580815923364603474046653449021713159842824876845806942162828014482360466704599956390655588958871720675453244926103132098928848998285441552433332302050881557485458954583215950386954240,
  588145071985808979850298601779091898040821426432769249431032657010362709573432094995977393043170583612662759389913651420201532496927761940948298310123499579626999570835764449335359219008798720,
  588158125100335946514324222437256363141830630909822091175156186212518405122957816614859331965729165535545526698466592595708383704501055546325613821656155545303436615388503268523630662687653888,
  588197285016550295765791592034552625762119916336304973709044294656913028920921382500776983310827538044149088414519242689332277100274461937179107007020181429159472433464846427653498370039742464,
  588201635966202699251341174020498057262557428640994373833373814922480873795341341847571342772344265827059830937676020946283027454663091308042694810738328262306377482511685879534201445383405568,
  588197285024849073637222469031845351626647156560786380078874699227089498585825366085943498081272649108157409262764415219745245602713102433591606544973674481154138160685601491194800076745605120,
  588210338139376040301248089690009816727656361037839221822998228429245194135351087704825437003831231031040176571317356395252096810286396038968922056506330446830575205238340310383071520424460288,
  588232093709243707452901626479835697460047254227379346274316935557814759833417457715466998298727294869937760360680962838336857147565990265269188554719940610617530830501440178639056260465426432,
  588236444658896110938451208465781128960484766532068746398646455823382604707837417062261357760244022652848502883837741095287607501954619636132776358438087443764435879548279630519759335809089536,
  588249498063889167424146336198219577979593033122013118983872170670917299798909045353638794412759017306639541598298147589386007899953532578795633116128254721340553892898585125271902604430934016,
  588262551178416134088171956856384043080602237599065960727995699873072995348434766972520733335317599229522308906851088764892859107526826184172948627660910687016990937451323944460174048109789184
]
private def cells4 : Array ℕ := #[
  191247945629713618593228294800340427999893270195190452890792892282858375952972977901144031804665865047927388508861833926764079478358099443246326056991281978382709684204791536311713592857266922225181687879657525765703636855740828774701516279208874515160371571041406717286627562687680617173389597379258496750626960144641004353766561854657551955874375941899559004616814561750108590632192005896567591184411276721733437404009414460209566889995185441334760234412933120,
  191248089294981581270243823986594233297484630594966001694088641538504277802227881252439758501322570695945145981812024080344932435864424114669253329176728719142343263989500880143543172478485637483059930101080220053502162082964283684821332267964883074707583153428193534516099345015994726144981975732085259238961963046798128390841934396977717212960061858106246172504619655254060198679957198110017124680527250707862724393695045181362388047937745888218799655473905664,
  191247945629730744827755255929907399432892231253514913006969048034552062343416975274430133395550880943195361584234418272036633265546915236097210756296666574159140882758885116758827717687804782289542678627125429553297299603796959791738148734681190503405095146141546927860734964581745790418153170330381140954055520089908467610615133613539058769580482025294204588520376088755402280635100396173857228855787819399411253874582201489846131300410020225403471040322994176,
  191248376626630716245747854922276579742141541812916033995514615637794274414422131611315166131282941892184974708480653251451716163971695594590605757418463235677848696630401170554261050336721907260024974695910207875784181758505875728145950962604395693152099021581294772842850763780988678379414871684424551717519721251805594578546783977628173782790215886926454559007233996757055893354689838136884673737173318518687763949134270276067021071553508592415428120821104640,
  191247945629713618595269908960808230977640728653335016609620893896785274888796372833411038294324551011221915681497889624430155741886913502363971412461050857356006326732235830561292802096032997405863447651224070412915653956932005042890077138522782936715006596722642983313460059338058615331434581165801844861512800966501877460993004483682410108858044241594593944395292768300791909659752424334598379831118934729462019183142066074576767064247991824421277185785987072,
  191248089294981581272285438147062036275232089053110565412916643152431176738051276184706764990981256659239673154448079778011008699393238173786898684646497598115639906516945174393122381717251712663741689872646764700714179184155459953009893127278791496262218179109429800542931841666372724303026959518628607349847803868659001498068377026002575365943730157801281112283097861804743517707517616548047913327234908715591306172827696795729588222190552271305316606846959616,
  191248520293029014780804931961741287927900020003000170629957459535860207026819794834047893412169946525701935555243049465429808889521427741749239259407525707624166956093573343142736242455818330997440237908983723274144233566940960666908795079362641230487041768740148619574193136736199555940907257801839767542401720192126146135147112616082869557003739139353914972575947379656727896893944422540188378132966204117802948396087720699335486359900902088944701289086844928,
  191248951289928986198797530954110468237149330562401291618503027139102419097824951170932926147902007474691548679489284444844891787946208100242634260529322369142874769965089396938169575104735455967922533977768501596631115721649876603316597307285846420234045644179896464556308935935442443902168959155883178305865921354023273103078762980171984570213473000986164943062805287658381509613533864503215823014351703237079458470639789485556376131044390455956658369584955392,
  191247945629713618593228294800340442506434379652069497033046492775893260681415003443059286906637995251119054396224411320475473708320518299808147185095039578801285527455563250376329477577405013204286235261303198708239717297340797803942081498515225714369800656787894566351096168549753346022442637735858301173596018800824118980754736032960656530454901529275987175101291215609317041625985867804020321424406400525963345214486818428874320603023609674394062591239389184,
  191248089294981581270243823986594247804025740051845045836342242031539162530669906794355013603294700899136811869174601474056326665826842971231074457280486319560919107240272594208159057198623728462164477482725892996038242524564252714061897487271234273917012239174681383580567950878067454994035016088685063661931021702981243017830108575280821787540587445482674342989096309113268649673751060017469854920522374512092632204172449150027141760966170121278102012300361728,
  191247945629730744827755255929907413939433340710393957149222648527586947071859000816345388497523011146387027471596995665748027495509334092659031884400424174577716726009656830823443602407942873268647226008771102495833380045396928820978713953987541702614524231888034776925203570443818519267206210686980945377024578746091582237603307791842163344161007612670632759004852742614610731628894258081309959095782943203641161685059605458510885013438444458462773397149450240,
  191248376626630716245747854922276594248682651269795078137768216130829159142864157153230421233255072095376640595843230645163110393934114451152426885522220836096424539881172884618876935056859998239129522077555880818320262200105844757386516181910746892361528107327782621907319369643061407228467912041024356140488779907988709205534958155931278357370741474302882729491710650616264344348483700044337403977168442322917671759611674244731774784581932825474730477647560704,
  191249094956310158501369261024476022474197415609184575997851352547308209568669708001419998216084207435761196436248857188488460647084377329117159273454359789514510636402085316909705604542348946244484016810376652296718690767708543672188307484023213281339979378548919679685221835326896202492425142931889588484776581767493716036457473296850491810871315370204633112399453249722024680664962715999082679314802844511655656358099096257441243607054940908439920228828184576,
  191249238621578121178384790210729827771788776008960124801147101802954111417924611352715724912740913083778953909199047342069313604590702000540086545639806530274144216186794660741535184163567661502362259031799346584517215994931998582308123472779221840887190960935706496914693617655210311464017521284716350973111584669650840073532845839170657067957001286411320280287258343225976288712727908212532212810918818497784943347784726978594064764997501355323959649889157120,
  191249669619625554686904284025409079424456706958849730018187918186383141706693130002056853333929602950241216309994017029488113794718891568502427120400834639782671265763422829491149044902134279836060807068136305157947270377717499296207025424863071575112014550566425315945954912725037143101897819567927511165665500993117984710611581429250951259017010267963954140580107861077960667899154714204672677616650113899996585571044750882199962902707851172963344332129042432,
  191250100616525526104896883017778259733706017518250851006733485789625353777698286338941886069661663899230829434240252008903196693143671926995822121522631301301379079634938883286582377551051404806543103136921083480434152532426415232614827652786276764859018426006173160928070711924280031063159520921970921929129702155015111678543231793340066272226744129596204111066965769079614280618744156167700122498035613019273095645596819668420852673851339539975301412627152896,
  191252542936099778217625703055011593986120018018588690443714727983539857190735870776519189780150311321586650025456988359302927419343965646483070700184555479389417246049216226656166661505702700087648428092241289990824755533606825605454457889379175527589381238868413204431058943546343366401749354209468666256040264005442257834498493231359344505421068066965776898842053252933466861427054067155057535428950331903676000658442688486908075399924203607978552253868933120,
  191252686601367740894641232241265399283711378418364239247010477239185759039990774127814916476807016969604407498407178512883780376850290317905997972370002220149050825833925570487996241126921415345526670313663984278623280760830280515574273878135184087136592821255200021660530725874657475373341732562295428744375266907599381871573865773679509762506753983172464066729858346437418469474819259368507068925066305889805287648128319208060896557866764054862591674929905664,
  191252542936116904452152664184578565419118979076913150559890883735233543581179868149805291371035327216854623100829572704575481206532781439333955399489940075165848444603309807103280786336240560152009418839709193778418418281662956622491090344851491515834104813968553415005166345440408539646512927160591310459468823950709721091347064990240851319127174150360422482745614779938760551429962457432347173100326874581353817129015475516544639810339038392047263059778994176,
  191252973933016875870145263176947745728368289636314271548436451338475755652185024486690324106767388165844236225075807683990564104957561797827350400611736736684556258474825860898714118985157685122491714908493972100905300436371872558898892572774696705581108689408301259987282144639651427607774628514634721222933025112606848059278715354329966332336908011992672453232472687940414164149551899395374617981712373700630327203567544302765529581482526759059220140277104640,
  191252542936099778219667317215479396963867476476733254162542729597466756126559265708786196269808997284881177198093044056969003682872779705600716055654324358362713888576660520905745870744468775268330187863807834638036772634798001873643018748693083949144016264549649470457891440196721364559794337996012014366926104827303130941724935860384202658404736366660811838620531459484150180454614485593088324075657989911404582437575340101275275574177009991065069205241987072,
  191252686601367740896682846401733202261458836876508802965838478853112657975814169060081922966465702932898934671043234210549856640379104377023643327839771099122347468361369864737575450365687490526208430085230528925835297862021456783762834737449092508691227846936436287687363222525035473531386716348838776855261107729460254978800308402704367915490422282867499006508336552988101788502379677806537857571773963897533869427260970822428096732119570437949108626302959616,
  191253117599415174405202340216412453914126767826398408182879295236541688264582687709423051387654392799361197071838203897968656830507293944985983902600799208630874517937998033487189311104254108859906978121567487499265352244806957497661736689532942242916051436567155106718624517594862305169267014632049937047815024052927399615879043992784662106550431264420132866801186070840086167688806483798678322377505259299745511650520994726033994869829920255588493308542844928,
  191253548596315145823194939208781634223376078385799529171424862839783900335587844046308084123386453748350810196084438877383739728932074303479378903722595870149582331809514087282622643753171233830389274190352265821752234399515873434069538917456147432663055312006902951700740316794105193130528715986093347811279225214824526583810694356873777119760165126052382837288043978841739780408395925761705767258890758419022021725073063512254884640973408622600450389040955392,
  191254841589292858029824407182347191485774501387166853362429245777620611278924566654452364725641754373856877422321500892331919827438519876550296799491799939227300857804201684323883342395588159483306352076895126545117299103465392564802310109485210692415405934776070769282825307100275814760304143891482074720868928319235432698336853109964456195199369665275613799307444829611892003515616821494205933939689868488101972527490037669951673167346357630999746149219303424,
  191254985254560820706839936368600996783365861786942402165724995033266513128179470005748091422298460021874634895271691045912772784944844547973224071677246679986934437588911028155712922016806874741184594298317820832915824330688847474922126098241219251962617517162857586512297089428589923731896522244308837209203931221392556735412225652284621452285055581482300967195249923115843611563382013707655467435805842474231259517175668391104494325288918077883785570280275968,
  191254841589309984264351368311914162918773462445491313478605401529314297669368564027738466316526770269124850497694085237604473614627335669401181498797184535003732056358295264770997467226126019547667342824363030332710961851521523581838942564957526680660129509876210979856932708994340988005067716842604718924297488264502895955185424868845963008905475748670259383211006356617185693518525211771495571611066411165779788998062824699588237577761192415068456955129364480,
  191255272586209955682343967304283343228022773004892434467150969132556509740373720364623499052258831218114463621940320217019556513052116027894576499918981196522439870229811318566430799875043144518149638893147808655197844006230439518246744792880731870407133385315958824839048508193583875966329418196648129687761689426400022923117075232935078022115209610302509353697864264618839306238114653734523016492451910285056299072614893485809127348904680782080414035627474944,
  191255990915889397937965373406482771453537537344281932327234105549035560166179271212813076035087966558499019462345946760344906766202378905859308887851120149940525966750723750857259469360532092523504133625968580133596272573833138433048536094993198259385584656537095882616950973877418671230286649087513362032049491285905029754039590373854291475615783506204259736605606863724599642554593669689268291830086312473794283671102315498518596171377688865045603786808098816,
  191256134581157360614980902592736576751128897744057481130529854804681462015434174564108802731744672206516776935296136913925759723708703577282236160036566890700159546535433094689089048981750807781382375847391274421394797801056593343168352083749206818932796238923882699846422756205732780201879027440340124520384494188062153791114962916174456732701469422410946904493411957228551250602358861902717825326202286459923570660787946219671417329320249311929643207869071360,
  191256565579204794123500396407415828403796828693947086347570671188110492304202693213449931152933362072979039336091106601344559913836893145244576734797595000208686596112061263438702909720317426115080923883728232994824852183842094057067254035833056553157619828554601518877684051275559611839759325723551284712938410511529298428193698506254750923761478403963580764786261475080535629788785667894858290131933581862135212884047970123277315467030599129569027890108956672,
  191256996576104765541492995399785008713046139253348207336116238791352704375207849550334963888665423021968652460337341580759642812261673503737971735919391661727394409983577317234136242369234551085563219952513011317311734338551009993475056263756261742904623703994349363859799850474802499801021027077594695476402611673426425396125348870343865936971212265595830735273119383082189242508375109857885735013319080981411722958600038909498205238174087496580984970607067136
]
def cachedWords : ℕ → Array ℕ
  | 0 => cells0
  | 1 => cells1
  | 2 => cells2
  | 3 => cells3
  | 4 => cells4
  | _ => #[]

def listLookup (c l r : ℕ) (last : Bool) : List ℕ :=
  (cachedLists c)[(l*6+r)*2+last.toNat]?.getD []

def cellLookup (c g x j : ℕ) : ℕ :=
  (((cachedWords c)[g]?.getD 0) >>> ((4*x+j)*(c+2))) &&& rowMask c

def numericalContext (c g : ℕ) : EvalContext where
  rows := fun l r last => if l ≤ 5 ∧ r ≤ 5 then listLookup c l r last else masksWith c l r last
  needs := fun x => if x < rowLimit c then cellLookup c g x 0 else oneNeeds c g x
  emptyNeeds := fun x => if x < rowLimit c then cellLookup c g x 1 else zeroNeeds c g x
  left := fun x => if x < rowLimit c then cellLookup c g x 2 else fastPop (c+1) x
  right := fun x => if x < rowLimit c then cellLookup c g x 3 else fastPop (c+1) (x/2)

def cachedColumn (r c g : ℕ) : ℕ :=
  sumNatList (List.range (rowLimit c)) (tableFirst (numericalContext c g) r c)

end ArrayRank

namespace ArrayRank

private theorem list_tables : ∀ c : Fin 5, ∀ l r : Fin 6, ∀ last : Bool,
    listLookup c l r last = masksWith c l r last := by
  intro c
  fin_cases c <;> decide +kernel

private theorem cell_tables : ∀ c : Fin 5, ∀ g : Fin (2^(c.val+1)), ∀ x : Fin (rowLimit c),
    cellLookup c g x 0 = oneNeeds c g x ∧
    cellLookup c g x 1 = zeroNeeds c g x ∧
    cellLookup c g x 2 = fastPop (c.val+1) x ∧
    cellLookup c g x 3 = fastPop (c.val+1) (x.val/2) := by
  intro c
  fin_cases c <;> decide +kernel

theorem cache_correct {c g : ℕ} (hc : c≤4) (hg : g<2^(c+1)) :
    numericalContext c g = exactContext c g := by
  let c' : Fin 5 := ⟨c,by omega⟩
  let g' : Fin (2^(c'.val+1)) := ⟨g,hg⟩
  unfold numericalContext exactContext
  congr 1
  · funext l r last
    split
    · rename_i h
      exact list_tables c' ⟨l,by omega⟩ ⟨r,by omega⟩ last
    · rfl
  · funext x
    split
    · rename_i h
      exact (cell_tables c' g' ⟨x,h⟩).1
    · rfl
  · funext x
    split
    · rename_i h
      exact (cell_tables c' g' ⟨x,h⟩).2.1
    · rfl
  · funext x
    split
    · rename_i h
      exact (cell_tables c' g' ⟨x,h⟩).2.2.1
    · rfl
  · funext x
    split
    · rename_i h
      exact (cell_tables c' g' ⟨x,h⟩).2.2.2
    · rfl

end ArrayRank

namespace ArrayRank

private def vacancyWord : ℕ → ℕ
  | 0 => 0
  | 1 => 36873
  | 2 => 628440994386
  | 3 => 176891088882564532866983067
  | 4 => 14014755937316186256575062133416399377038151066887763684
  | _ => 0

def vacancies (c used : ℕ) : ℕ := (vacancyWord c >>> (3*used)) % 8

def room (c used k l r topL topR : ℕ) : Prop :=
  let m := vacancies c used
  m ≤ min (l+topL) (r+topR) ∧ m+k ≤ l+r+min topL topR

instance (c used k l r topL topR : ℕ) : Decidable (room c used k l r topL topR) := by
  unfold room
  infer_instance
def prunedWalk (ctx : EvalContext) (c topL topR : ℕ) : (remaining curr needO needZ used l r : ℕ) → ℕ
  | 0, curr, one, off, used, l, r =>
    if l+r != 0 then 0 else
    sumNatList (ctx.rows topL topR true) fun x =>
      if ((used ||| x) &&& innerMask c)!=innerMask c then 0 else
      let no := ctx.needs x
      let nz := ctx.emptyNeeds x
      (if (one &&& x) == one && (off &&& x) == 0 &&
           (no &&& curr) == no && (nz &&& curr)==0 then 1 else 0) +
      (if one == 0 && no == 0 then packUnit else 0)
  | k+1, curr, one, off, used, l, r =>
    if l+r<k+1 ∨ ¬room c used (k+1) l r topL topR then 0 else
    sumNatList (ctx.rows l r false) fun x =>
      let a := ctx.left x
      let b := ctx.right x
      let no := ctx.needs x
      let nz := ctx.emptyNeeds x
      let covered := used ||| x
      (if (one &&& x) == one && (off &&& x) == 0 then
        prunedWalk ctx c topL topR k x (no &&& (rowMask c ^^^ curr)) (nz &&& curr) covered (l-a) (r-b)
       else 0) +
      (if one == 0 then
        packUnit * prunedWalk ctx c topL topR k x no 0 covered (l-a) (r-b)
       else 0)


def prunedFirst (ctx : EvalContext) (r c x : ℕ) : ℕ :=
  let a := ctx.left x
  let b := ctx.right x
  if a≤5 && b≤5 then prunedWalk ctx c a b r x (ctx.needs x) (ctx.emptyNeeds x) x (5-a) (5-b) else 0

end ArrayRank

/- Carry all column-gap choices through a row transition together. Inserting empty rows records a further power of the packing base. -/

namespace ArrayRank

structure VectorContext where
  rows : ℕ → ℕ → Bool → List ℕ
  left : ℕ → ℕ
  right : ℕ → ℕ
  word : ℕ → ℕ → ℕ
  score : ℕ → ℕ

def vectorWalk (v : VectorContext) (c tl tr : ℕ) :
    (k curr miss used l h mask : ℕ) → ℕ
  | 0, curr, miss, used, l, h, mask =>
    if l+h != 0 then 0 else
      sumNatList (v.rows tl tr true) fun x =>
        if ((used ||| x) &&& innerMask c)!=innerMask c then 0 else
          let diff := curr ^^^ x
          let m := mask &&& v.word curr (miss &&& diff)
          let z := mask &&& v.word curr (miss &&& curr)
          v.score (m &&& v.word x diff) + packUnit * v.score (z &&& v.word x x)
  | k+1, curr, miss, used, l, h, mask =>
    if l+h < k+1 ∨ ¬room c used (k+1) l h tl tr then 0 else
      sumNatList (v.rows l h false) fun x =>
        let diff := curr ^^^ x
        let m := mask &&& v.word curr (miss &&& diff)
        let z := mask &&& v.word curr (miss &&& curr)
        let used' := used ||| x
        let l' := l - v.left x
        let h' := h - v.right x
        (if m = 0 then 0 else vectorWalk v c tl tr k x diff used' l' h' m) +
        (if z = 0 then 0 else packUnit * vectorWalk v c tl tr k x x used' l' h' z)

def vectorAll (c : ℕ) : ℕ := 2^(2^(c+1))-1

def vectorFirst (v : VectorContext) (r c top : ℕ) : ℕ :=
  let l := v.left top
  let h := v.right top
  if l ≤ 5 ∧ h ≤ 5 then
    vectorWalk v c l h r top (rowMask c) top (5-l) (5-h) (vectorAll c)
  else 0

def exactScore (c m : ℕ) : ℕ :=
  if m = 0 then 0 else
    sumNatList (List.range (2^(c+1))) fun g =>
      if m.testBit g then packUnit ^ (12*fastPop (c+1) g) else 0

def numericalVector (c : ℕ) (f : ℕ → ℕ → ℕ) (sc : ℕ → ℕ) : VectorContext where
  rows := (numericalContext c 0).rows
  left := (numericalContext c 0).left
  right := (numericalContext c 0).right
  word := f
  score := sc

def wordScalar (v : VectorContext) (c g tl tr : ℕ) :
    (k curr miss used l h : ℕ) → ℕ
  | 0, curr, miss, used, l, h =>
    if l+h != 0 then 0 else
      sumNatList (v.rows tl tr true) fun x =>
        if ((used ||| x) &&& innerMask c)!=innerMask c then 0 else
          let diff := curr ^^^ x
          (if (v.word curr (miss &&& diff)).testBit g &&
               (v.word x diff).testBit g then 1 else 0) +
          (if (v.word curr (miss &&& curr)).testBit g &&
               (v.word x x).testBit g then packUnit else 0)
  | k+1, curr, miss, used, l, h =>
    if l+h < k+1 ∨ ¬room c used (k+1) l h tl tr then 0 else
      sumNatList (v.rows l h false) fun x =>
        let diff := curr ^^^ x
        let used' := used ||| x
        let l' := l - v.left x
        let h' := h - v.right x
        (if (v.word curr (miss &&& diff)).testBit g then
           wordScalar v c g tl tr k x diff used' l' h' else 0) +
        (if (v.word curr (miss &&& curr)).testBit g then
           packUnit * wordScalar v c g tl tr k x x used' l' h' else 0)

def scalarFirst (v : VectorContext) (r c g top : ℕ) : ℕ :=
  let l := v.left top
  let h := v.right top
  if l ≤ 5 ∧ h ≤ 5 then wordScalar v c g l h r top (rowMask c) top (5-l) (5-h)
  else 0

end ArrayRank

namespace ArrayRank
open Finset

private def afterInTail {k : ℕ} (xs : Fin (k+1) → ℕ) (cuts : Fin (k+1) → Bool)
    (i : Fin (k+1)) : Option ℕ :=
  if h : i.val+1<k+1 then gapNeighbor (cuts ⟨i.val+1,h⟩) (xs ⟨i.val+1,h⟩) else none

private def runSpec {k c : ℕ} (cg first : ℕ) (s : RowState)
    (xs : Fin (k+1) → Fin (rowLimit c)) (cuts : Fin (k+1) → Bool) : Prop :=
  (∀ i : Fin k, (xs i.castSucc).val ≠ 0) ∧
  s.left = ∑ i : Fin k, leftCost c (xs i.castSucc) ∧
  s.right = ∑ i : Fin k, rightCost c (xs i.castSucc) ∧
  leftCost c (xs (Fin.last k)) = leftCost c first ∧
  rightCost c (xs (Fin.last k)) = rightCost c first ∧
  (∀ j : Fin c, s.covered.testBit (j.val+1) = true ∨ ∃ i, (xs i).val.testBit (j.val+1) = true) ∧
  goodRow c cg s.curr s.prev (gapNeighbor (cuts 0) (xs 0)) ∧
  ∀ i : Fin (k+1), goodRow c cg (xs i)
    (gapNeighbor (cuts i) (Fin.cons (α := fun _ => ℕ) s.curr (fun a => (xs a).val) i.castSucc))
    (afterInTail (fun a => (xs a).val) cuts i)

private theorem afterInTail_succ {k} (xs : Fin (k+2) → ℕ) (cuts : Fin (k+2) → Bool)
    (i : Fin (k+1)) :
    afterInTail xs cuts i.succ = afterInTail (Fin.tail xs) (Fin.tail cuts) i := by
  unfold afterInTail
  by_cases h : i.val+1<k+1
  · rw [dif_pos (by change i.val+1+1<k+2; omega),dif_pos h]
    rfl
  · rw [dif_neg (by change ¬ i.val+1+1<k+2; omega),dif_neg h]

private theorem runRows_spec {k c} (cg first : ℕ) (s : RowState)
    (xs : Fin (k+1) → Fin (rowLimit c)) (cuts : Fin (k+1) → Bool) :
    runRows cg first k s xs cuts ↔ runSpec cg first s xs cuts := by
  induction k generalizing s with
  | zero =>
    simp [runRows,finishOK,runSpec,afterInTail,Nat.testBit_or,Bool.or_eq_true]
  | succ k ih =>
    rw [runRows,ih]
    unfold nextOK runSpec
    simp only [advance,Fin.forall_fin_succ,Fin.exists_fin_succ,Fin.sum_univ_succ,
      Fin.tail,Fin.cons_succ,Fin.cons_zero,Fin.succ_castSucc,Fin.castSucc_zero,
      Nat.testBit_or,Bool.or_eq_true]
    have after0 : afterInTail (fun a => (xs a).val) cuts 0 =
        gapNeighbor (cuts (Fin.succ 0)) (xs (Fin.succ 0)) := by
      unfold afterInTail
      rw [dif_pos (by change 0+1<k+2; omega)]
      rfl
    simp only [after0,afterInTail_succ,← Fin.succ_castSucc,Fin.cons_succ,
      Fin.cons_zero,Fin.tail,or_assoc]
    constructor
    · rintro ⟨⟨hn,hl,hr,hg⟩,hi,hl',hr',hb,hb',hc,ht,ht',hall⟩
      exact ⟨⟨hn,hi⟩,by omega,by omega,hb,hb',hc,hg,ht,ht',hall⟩
    · rintro ⟨⟨hn,hi⟩,hl,hr,hb,hb',hc,hg,ht,ht',hall⟩
      exact ⟨⟨hn,by omega,by omega,hg⟩,hi,by omega,by omega,hb,hb',hc,ht,ht',hall⟩


private theorem rowAfter_shift {r c} (rows : Fin (r+2) → Fin (rowLimit c)) (rg : ℕ)
    (i : Fin (r+1)) :
    rowAfter rows rg i.succ = afterInTail (fun j => (rows j.succ).val) (fun j => rg.testBit j.val) i := by
  unfold rowAfter afterInTail
  by_cases h : i.val+1<r+1
  · rw [dif_pos (by change i.val+1+1<r+2; omega),dif_pos h]
    rfl
  · rw [dif_neg (by change ¬i.val+1+1<r+2; omega),dif_neg h]

private theorem rowBefore_shift {r c} (rows : Fin (r+2) → Fin (rowLimit c)) (rg : ℕ)
    (i : Fin (r+1)) :
    rowBefore rows rg i.succ = gapNeighbor (rg.testBit i.val)
      (Fin.cons (α := fun _ => ℕ) (rows 0).val (fun j => (rows j.succ).val) i.castSucc) := by
  rw [rowBefore,dif_pos (by exact Nat.zero_lt_succ _)]
  have hcons : Fin.cons (α := fun _ => ℕ) (rows 0).val (fun j => (rows j.succ).val) =
      fun j => (rows j).val := by
    funext j
    exact Fin.cases (by simp) (fun j => by simp) j
  rw [hcons]
  rfl

theorem runRows_start {r c} (rows : Fin (r+2) → Fin (rowLimit c)) (rg cg : ℕ) :
    startOK c (rows 0) ∧ runRows cg (rows 0) r (initialRow c (rows 0)) (Fin.tail rows)
      (fun j => rg.testBit j.val) ↔ RowOK rows rg cg := by
  rw [runRows_spec]
  unfold runSpec RowOK startOK
  have cov (j : Fin c) : (∃ i, (rows i).val.testBit (j.val+1) = true) ↔
      ((rows 0).val.testBit (j.val+1)=true ∨ ∃ i : Fin (r+1), (rows i.succ).val.testBit (j.val+1)=true) :=
    Fin.exists_fin_succ
  have good : (∀ i, goodRow c cg (rows i) (rowBefore rows rg i) (rowAfter rows rg i)) ↔
      goodRow c cg (rows 0) none (gapNeighbor (rg.testBit 0) (rows (Fin.succ 0))) ∧
      ∀ i : Fin (r+1), goodRow c cg (rows i.succ)
        (gapNeighbor (rg.testBit i.val) (Fin.cons (α := fun _ => ℕ) (rows 0).val
          (fun j => (rows j.succ).val) i.castSucc))
        (afterInTail (fun j => (rows j.succ).val) (fun j => rg.testBit j.val) i) := by
    rw [Fin.forall_fin_succ]
    have h₀ : rowAfter rows rg 0 = gapNeighbor (rg.testBit 0) (rows (Fin.succ 0)) := by
      rw [rowAfter,dif_pos (by change 0+1<r+2; omega)]
      rfl
    simp only [h₀,rowBefore_shift,rowAfter_shift]
    rfl
  simp only [good,cov,initialRow,Fin.tail,Fin.succ_castSucc,Fin.val_zero,Fin.succ_last]
  constructor
  · rintro ⟨⟨hl,hr⟩,hi,hl',hr',hbl,hbr,hc,hg,hg'⟩
    exact ⟨hi,hc,⟨hg,hg'⟩,by omega,by omega,hbl.symm,hbr.symm⟩
  · rintro ⟨hi,hc,⟨hg,hg'⟩,hl,hr,hbl,hbr⟩
    exact ⟨⟨by omega,by omega⟩,hi,by omega,by omega,hbl.symm,hbr.symm,hc,hg,hg'⟩

end ArrayRank

namespace ArrayRank
open Finset

def decodeGrid {r c} (rows : Fin (r+2) → Fin (rowLimit c)) : Grid (r+2) (c+2) :=
  univ.filter fun p => (rows p.1).val.testBit p.2.val

def decodeGap (r : ℕ) (g : Fin (2^(r+1))) : Gap (r+2) :=
  univ.filter fun k => 0 < k.val ∧ k.val < r+2 ∧ g.val.testBit (k.val-1)

theorem decodeGrid_mem {r c} (rows : Fin (r+2) → Fin (rowLimit c)) (p : Fin (r+2) × Fin (c+2)) :
    p ∈ decodeGrid rows ↔ (rows p.1).val.testBit p.2.val = true := by simp [decodeGrid]

theorem decodeGap_mem {r} (g : Fin (2^(r+1))) (k : Fin (r+2+1)) :
    k ∈ decodeGap r g ↔ 0 < k.val ∧ k.val < r+2 ∧ g.val.testBit (k.val-1) = true := by simp [decodeGap]

end ArrayRank

namespace ArrayRank
open Finset

private theorem exists_bit_iff {c : ℕ} (x : Fin (rowLimit c)) :
    (∃ j : Fin (c+2), x.val.testBit j.val=true) ↔ x.val≠0 := by
  constructor
  · rintro ⟨j,hj⟩ h
    simp [h] at hj
  · intro hx
    by_contra! h
    apply hx
    apply Nat.zero_of_testBit_eq_false
    intro j
    by_cases hj : j<c+2
    · simpa using h ⟨j,hj⟩
    · apply Nat.testBit_eq_false_of_lt
      exact x.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem row_cost_pos {c} (x : Fin (rowLimit c)) (hx : x.val≠0) :
    0<leftCost c x + rightCost c x := by
  obtain ⟨j,hj⟩ := (exists_bit_iff x).mpr hx
  by_cases h : j.val<c+1
  · have hp : 0<leftCost c x := by
      unfold leftCost bitCount
      exact card_pos.mpr ⟨⟨j.val,h⟩,by simp [hj]⟩
    omega
  · have he : j.val=c+1 := by omega
    have hb : (x.val >>> 1).testBit c = true := by
      simpa [Nat.testBit_shiftRight,he,Nat.add_comm] using hj
    have hp : 0<rightCost c x := by
      unfold rightCost bitCount
      exact card_pos.mpr ⟨Fin.last c,mem_filter.mpr ⟨mem_univ _,hb⟩⟩
    omega

private theorem interior_exp {n : ℕ} (i : Fin (n+2)) (h : interiorIndex i) :
    ∃ j : Fin n, j.succ.castSucc=i := by
  unfold interiorIndex at h
  refine ⟨⟨i.val-1,by omega⟩,Fin.ext ?_⟩
  change i.val-1+1=i.val
  omega

private theorem mid_interior {n : ℕ} (i : Fin n) : interiorIndex i.succ.castSucc := by
  unfold interiorIndex
  change 0 < i.val+1 ∧ i.val+1+1 < n+2
  omega

theorem full_rows_iff {r c} (rows : Fin (r+2) → Fin (rowLimit c)) :
    FullInterior (decodeGrid rows) ↔
      (∀ i : Fin r, (rows i.succ.castSucc).val ≠ 0) ∧
      (∀ j : Fin c, ∃ i, (rows i).val.testBit (j.val+1) = true) := by
  constructor
  · rintro ⟨hr,hc⟩
    constructor
    · intro i
      obtain ⟨⟨x,y⟩,hxy,hx⟩ := mem_image.mp (hr _ (mid_interior i))
      change x=i.succ.castSucc at hx
      subst x
      exact (exists_bit_iff _).mp ⟨y,(decodeGrid_mem _ _).mp hxy⟩
    · intro j
      obtain ⟨⟨x,y⟩,hxy,hy⟩ := mem_image.mp (hc _ (mid_interior j))
      change y=j.succ.castSucc at hy
      subst y
      exact ⟨x,(decodeGrid_mem _ _).mp hxy⟩
  · rintro ⟨hr,hc⟩
    constructor
    · intro i hi
      obtain ⟨i,rfl⟩ := interior_exp _ hi
      obtain ⟨j,hj⟩ := (exists_bit_iff _).mpr (hr i)
      exact mem_image.mpr ⟨(i.succ.castSucc,j),(decodeGrid_mem _ _).mpr hj,rfl⟩
    · intro j hj
      obtain ⟨j,rfl⟩ := interior_exp _ hj
      obtain ⟨i,hi⟩ := hc j
      exact mem_image.mpr ⟨(i,j.succ.castSucc),(decodeGrid_mem _ _).mpr hi,rfl⟩

private def sideCost (s : Fin 2) (c x : ℕ) :=
  if s.val=0 then leftCost c x else rightCost c x

private theorem cost_eq {c : ℕ} (s : Fin 2) (x : ℕ) :
    (∑ j : Fin (c+2), if keep s j ∧ x.testBit j.val=true then 1 else 0) = sideCost s c x := by
  fin_cases s
  · rw [Fin.sum_univ_castSucc]
    have hi (j : Fin (c+1)) : j.val+1<c+2 := by omega
    simp [keep,sideCost,leftCost,bitCount,card_filter,hi,-Finset.sum_boole]
  · rw [Fin.sum_univ_succ]
    simp [keep,sideCost,rightCost,bitCount,card_filter,Nat.testBit_shiftRight, Nat.add_comm,-Finset.sum_boole]

private theorem split_side {r : ℕ} (s : Fin 2) (f : Fin (r+2) → ℕ) :
    (∑ i : Fin (r+2), if keep s i then f i else 0) =
    (if s.val=0 then f 0 else f (Fin.last (r+1))) + ∑ i : Fin r, f i.succ.castSucc := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  have hi (i : Fin r) : i.val+1+1<r+2 := by omega
  fin_cases s <;> simp (disch := omega) [keep,hi] <;> ac_rfl

private theorem block_value {r c} (s t : Fin 2) (rows : Fin (r+2) → Fin (rowLimit c)) :
    ((decodeGrid rows).filter (fun p => keep s p.1 ∧ keep t p.2)).card =
    (if s.val=0 then sideCost t c (rows 0) else sideCost t c (rows (Fin.last (r+1)))) +
      ∑ i : Fin r, sideCost t c (rows i.succ.castSucc) := by
  rw [decodeGrid,filter_filter,card_filter,Fintype.sum_prod_type]
  rw [← split_side s (fun i => sideCost t c (rows i))]
  apply sum_congr rfl; intro i _
  by_cases h : keep s i
  · simpa [h, and_comm] using cost_eq (c:=c) t (rows i)
  · simp [h]

theorem blocks_rows_iff {r c} (rows : Fin (r+2) → Fin (rowLimit c)) :
    Blocks (decodeGrid rows) ↔
      (leftCost c (rows 0) + ∑ i : Fin r, leftCost c (rows i.succ.castSucc) = 5) ∧
      (rightCost c (rows 0) + ∑ i : Fin r, rightCost c (rows i.succ.castSucc) = 5) ∧
      leftCost c (rows 0) = leftCost c (rows (Fin.last (r+1))) ∧
      rightCost c (rows 0) = rightCost c (rows (Fin.last (r+1))) := by
  unfold Blocks
  simp_rw [block_value]
  constructor
  · intro h
    have h00 := h 0 0
    have h01 := h 0 1
    have h10 := h 1 0
    have h11 := h 1 1
    simp only [sideCost, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false] at *
    omega
  · rintro ⟨h00,h01,hl,hr⟩ s t
    fin_cases s <;> fin_cases t <;> simp_all [sideCost]

end ArrayRank

namespace ArrayRank
open Finset

theorem sum_tuples {A : Type*} [Fintype A] {k : ℕ} (f : (Fin (k+1) → A) → ℕ) :
    ∑ xs, f xs = ∑ x, ∑ t : Fin k → A, f (Fin.cons x t) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
  calc
    _ = ∑ z : A × (Fin k → A), f (e z) := (e.sum_comp f).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem sum_tuples_pair {A B : Type*} [Fintype A] [Fintype B]
    {k : ℕ} (f : (Fin (k+1) → A) → (Fin (k+1) → B) → ℕ) :
    ∑ xs, ∑ cs, f xs cs = ∑ x, ∑ cut, ∑ t : Fin k → A,
      ∑ g : Fin k → B, f (Fin.cons x t) (Fin.cons cut g) := by
  rw [sum_tuples (fun xs => ∑ cs, f xs cs)]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ t : Fin k → A, ∑ cut, ∑ g : Fin k → B, f (Fin.cons x t) (Fin.cons cut g) := by
      apply sum_congr rfl
      intro t _
      exact sum_tuples _
    _ = _ := sum_comm

theorem cut_sum_cons {k} (cut : Bool) (g : Fin k → Bool) :
    (∑ i : Fin (k+1), cutNum (Fin.cons (α := fun _ : Fin (k+1) => Bool) cut g i)) = cutNum cut + ∑ i,cutNum (g i) := by
  rw [Fin.sum_univ_succ]
  simp
theorem run_rows_bound {c} (cost : ∀ x : Fin (rowLimit c), x.val ≠ 0 →
    0 < leftCost c x + rightCost c x) (cg first k : ℕ) (s : RowState)
    (xs : Fin (k+1) → Fin (rowLimit c)) (cuts : Fin (k+1) → Bool)
    (h : runRows cg first k s xs cuts) : k ≤ s.left+s.right := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    obtain ⟨hstep,hrest⟩ := h
    obtain ⟨hx,hl,hr,_⟩ := hstep
    have upper := ih _ _ _ hrest
    have lower := cost (xs 0) hx
    simp only [advance] at upper
    omega

theorem walk_eq_sum_of_cost (k c b cg first : ℕ) (s : RowState)
    (cost : ∀ x : Fin (rowLimit c), x.val ≠ 0 → 0 < leftCost c x + rightCost c x) :
    walk k c b cg first s = ∑ xs : Fin (k+1) → Fin (rowLimit c),
      ∑ cuts : Fin (k+1) → Bool,
        if (∑ i, cutNum (cuts i))=b ∧ runRows cg first k s xs cuts then 1 else 0 := by
  induction k generalizing b s with
  | zero =>
    rw [sum_tuples_pair]
    simp only [walk, runRows, Fin.sum_univ_one, Fin.cons_zero, Fintype.sum_unique]
    by_cases h : s.left=0 ∧ s.right=0
    · rw [if_pos h]
      simp only [cut_sum_cons,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
    · rw [if_neg h]
      symm
      apply sum_eq_zero
      intro x _
      apply sum_eq_zero
      intro cut _
      apply if_neg
      intro ⟨_,hl,hr,_⟩
      exact h ⟨hl,hr⟩
  | succ k ih =>
    by_cases h : s.left+s.right < k+1
    · rw [walk,if_pos h]
      symm
      apply sum_eq_zero
      intro xs _
      apply sum_eq_zero
      intro cuts _
      apply if_neg
      intro ⟨_,hrun⟩
      exact (not_le_of_gt h) (run_rows_bound cost cg first _ s xs cuts hrun)
    · rw [walk,if_neg h,sum_tuples_pair]
      apply sum_congr rfl
      intro x _
      by_cases ok : x.val ≠ 0 ∧ leftCost c x ≤ s.left ∧ rightCost c x ≤ s.right
      · rw [if_pos ok]
        apply sum_congr rfl
        intro cut _
        by_cases hc : cutNum cut ≤ b ∧ goodRow c cg s.curr s.prev (gapNeighbor cut x)
        · rw [if_pos hc,ih]
          apply sum_congr rfl
          intro t _
          apply sum_congr rfl
          intro g _
          simp only [runRows, cut_sum_cons, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
          have hs : nextOK c cg s x cut := ⟨ok.1,ok.2.1,ok.2.2,hc.2⟩
          simp only [hs,true_and]
          have heq : (∑ i,cutNum (g i)) = b-cutNum cut ↔ cutNum cut + (∑ i,cutNum (g i)) = b := by omega
          by_cases hw : (∑ i,cutNum (g i)) = b-cutNum cut
          · simp only [hw, Nat.add_sub_of_le hc.1]
          · simp only [hw,show ¬cutNum cut + (∑ i,cutNum (g i)) = b from fun e => hw (heq.mpr e)]
        · rw [if_neg hc]
          symm
          apply sum_eq_zero
          intro t _
          apply sum_eq_zero
          intro g _
          apply if_neg
          simp only [cut_sum_cons, Fin.cons_zero,Fin.cons_succ,runRows]
          rintro ⟨he,hs,ht⟩
          exact hc ⟨by omega,hs.2.2.2⟩
      · rw [if_neg ok]
        symm
        apply sum_eq_zero
        intro cut _
        apply sum_eq_zero
        intro t _
        apply sum_eq_zero
        intro g _
        apply if_neg
        simp only [runRows,Fin.cons_zero]
        rintro ⟨_,hs,_⟩
        exact ok ⟨hs.1,hs.2.1,hs.2.2.1⟩
theorem walk_eq_sum (k c b cg first : ℕ) (s : RowState) :
    walk k c b cg first s = ∑ xs : Fin (k+1) → Fin (rowLimit c),
      ∑ cuts : Fin (k+1) → Bool,
        if (∑ i, cutNum (cuts i))=b ∧ runRows cg first k s xs cuts then 1 else 0 :=
  walk_eq_sum_of_cost k c b cg first s row_cost_pos

end ArrayRank

namespace ArrayRank
open Finset

def lowBits (w : ℕ) (x : Fin (2^w)) : Finset (Fin w) :=
  univ.filter (fun j => x.val.testBit j.val)

theorem lowBits_inj {w} : Function.Injective (lowBits w) := by
  intro a b h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < w
  · have e := Finset.ext_iff.mp h (⟨i,hi⟩ : Fin w)
    apply Bool.eq_iff_iff.mpr
    simpa only [lowBits,mem_filter,mem_univ,true_and] using e
  · have ha := Nat.testBit_eq_false_of_lt (a.isLt.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ i)))
    have hb := Nat.testBit_eq_false_of_lt (b.isLt.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ i)))
    exact ha.trans hb.symm

noncomputable def bitsEquiv (w : ℕ) : Fin (2^w) ≃ Finset (Fin w) :=
  Equiv.ofBijective (lowBits w) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨lowBits_inj,by simp⟩)

noncomputable def gridEquiv (r c : ℕ) : (Fin (r+2) → Fin (rowLimit c)) ≃ Grid (r+2) (c+2) :=
  Equiv.ofBijective decodeGrid (by
    constructor
    · intro f g h
      funext i
      apply lowBits_inj
      ext j
      have H := Finset.ext_iff.mp h (i,j)
      simpa [decodeGrid,lowBits] using H
    · intro S
      let row (i : Fin (r+2)) : Finset (Fin (c+2)) := univ.filter fun j => (i,j) ∈ S
      refine ⟨fun i => (bitsEquiv (c+2)).symm (row i), ?_⟩
      ext ⟨i,j⟩
      have H := Finset.ext_iff.mp ((bitsEquiv (c+2)).apply_symm_apply (row i)) j
      change j ∈ lowBits _ _ ↔ _ at H
      change _ ∈ (Finset.univ.filter _) ↔ _
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      change ((bitsEquiv (c+2)).symm (row i)).val.testBit j.val = true ↔ (i,j) ∈ S
      simpa only [lowBits, row, mem_filter,mem_univ,true_and] using H)

theorem gap_boundary {r} (g : Fin (2^(r+1))) : BoundaryGap (decodeGap r g) := by
  simp [BoundaryGap,decodeGap_mem]

private def raiseGap (r : ℕ) : Fin (r+1) ↪ Fin (r+2+1) :=
  ⟨fun i => ⟨i.val+1,by omega⟩,fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

theorem gap_eq_map {r} (g : Fin (2^(r+1))) :
    decodeGap r g = (lowBits (r+1) g).map (raiseGap r) := by
  ext j
  rw [decodeGap_mem,mem_map]
  constructor
  · rintro ⟨h0,h1,hbit⟩
    refine ⟨⟨j.val-1, by omega⟩,by simpa [lowBits] using hbit,?_⟩
    apply Fin.ext
    change j.val - 1 + 1 = j.val
    omega
  · rintro ⟨i,hi,rfl⟩
    change 0 < i.val+1 ∧ i.val+1 < r+2 ∧ g.val.testBit (i.val+1-1) = true
    exact ⟨by omega,by omega,by simpa [lowBits] using hi⟩

theorem gap_count {r} (g : Fin (2^(r+1))) : (decodeGap r g).card = bitCount (r+1) g := by
  rw [gap_eq_map, card_map]
  rfl

noncomputable def gapEquiv (r : ℕ) : Fin (2^(r+1)) ≃ {G : Gap (r+2) // BoundaryGap G} :=
  Equiv.ofBijective (fun g => ⟨decodeGap r g,gap_boundary g⟩) (by
    constructor
    · intro x y h
      apply lowBits_inj
      have eq := congrArg Subtype.val h
      change decodeGap r x = decodeGap r y at eq
      rw [gap_eq_map,gap_eq_map] at eq
      exact (Finset.map_injective _) eq
    · rintro ⟨G,hG⟩
      let small : Finset (Fin (r+1)) := G.preimage (raiseGap r) (raiseGap r).injective.injOn
      obtain ⟨x,hx⟩ := (bitsEquiv (r+1)).surjective small
      refine ⟨x,Subtype.ext ?_⟩
      change decodeGap r x = G
      change lowBits (r+1) x = small at hx
      rw [gap_eq_map,hx]
      ext j
      rw [mem_map]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact mem_preimage.mp hi
      · intro hj
        have h0 : j ≠ 0 := fun h => hG.1 (h ▸ hj)
        have h1 : j ≠ Fin.last (r+2) := fun h => hG.2 (h ▸ hj)
        have hz : j.val ≠ 0 := fun e => h0 (Fin.ext e)
        have hl : j.val ≠ r+2 := fun e => h1 (Fin.ext e)
        let i : Fin (r+1) := ⟨j.val-1,by omega⟩
        have he : raiseGap r i = j := Fin.ext (by change j.val-1+1=j.val; omega)
        exact ⟨i,mem_preimage.mpr (he.symm ▸ hj),he⟩)
end ArrayRank

namespace ArrayRank
open Finset

private noncomputable def cutEquiv (w : ℕ) : Fin (2^w) ≃ (Fin w → Bool) :=
  Equiv.ofBijective (fun x i => x.val.testBit i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b h
      apply lowBits_inj
      ext j
      simp only [lowBits,mem_filter,mem_univ,true_and]
      exact iff_of_eq (congrArg (fun t : Bool => t=true) (congrFun h j)),by simp⟩)

private theorem cutTotal {w} (g : Fin (2^w)) :
    ∑ i, cutNum ((cutEquiv w g) i) = bitCount w g := by
  unfold bitCount
  rw [card_filter]
  exact sum_congr rfl fun i _ => rfl

private theorem sumHeads {A : Type*} [Fintype A] {k : ℕ} (f : (Fin (k+1) → A) → ℕ) :
    ∑ xs, f xs = ∑ x, ∑ t : Fin k → A, f (Fin.cons x t) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (k+1) => A)
  calc
    _ = ∑ z : A × (Fin k → A), f (e z) := (e.sum_comp f).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem transfer_eq_rowHistogram (r c b d : ℕ) :
    transfer r c b d = rowHistogram r c b d := by
  unfold transfer rowHistogram
  apply sum_congr rfl
  intro cg _
  split <;> [skip; rfl]
  rw [sumHeads]
  apply sum_congr rfl
  intro first _
  rw [walk_eq_sum]
  by_cases hfirst : startOK c first
  · rw [if_pos hfirst]
    apply sum_congr rfl
    intro xs _
    rw [← (cutEquiv (r+1)).sum_comp]
    apply sum_congr rfl
    intro g _
    rw [cutTotal]
    apply if_congr _ rfl rfl
    apply and_congr_right
    intro _
    have he := runRows_start (Fin.cons (α := fun _ => Fin (rowLimit c)) first xs) g cg
    change runRows cg first r (initialRow c first) xs (fun j => g.val.testBit j.val) ↔ _
    simpa only [Fin.cons_zero,Fin.tail_cons,hfirst,true_and] using he
  · rw [if_neg hfirst]
    symm
    apply sum_eq_zero
    intro xs _
    apply sum_eq_zero
    intro g _
    apply if_neg
    rintro ⟨_,h⟩
    have H := ((runRows_start _ _ _).mpr h).1
    exact hfirst (by simpa only [Fin.cons_zero] using H)

end ArrayRank

namespace ArrayRank
open Finset

def fastBand (r c d : ℕ) : ℕ :=
  ∑ cg : Fin (2^(c+1)), if bitCount (c+1) cg=d then fastColumn r c cg else 0

theorem digits_unique {k n : ℕ} (hk : 0<k) (a b : Fin n → ℕ)
    (ha : ∀ i, a i < k) (hb : ∀ i, b i < k)
    (he : (∑ i, a i*k^i.val) = ∑ i, b i*k^i.val) : a = b := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have expand (f : Fin (n+1) → ℕ) :
        (∑ i, f i*k^i.val) = f 0 + k*(∑ i : Fin n, (Fin.tail f i)*k^i.val) := by
      rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by simp [Fin.tail,pow_succ]; ring
    rw [expand,expand] at he
    have hm := congrArg (· % k) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ha 0),Nat.mod_eq_of_lt (hb 0)] at hm
    have htail : (∑ i : Fin n, Fin.tail a i * k^i.val) = ∑ i : Fin n, Fin.tail b i * k^i.val := by
      rw [hm] at he
      exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_left_cancel he)
    have h := ih (Fin.tail a) (Fin.tail b) (fun i => ha i.succ) (fun i => hb i.succ) htail
    funext i
    exact Fin.cases hm (fun j => congrFun h j) i

theorem histogram_lt_pack {r c : ℕ} (hr : r≤10) (hc : c≤10) (hrc : r+c≤10) (b d : ℕ) :
    rowHistogram r c b d < packUnit := by
  calc
    _ ≤ ∑ _cg : Fin (2^(c+1)), ∑ _xs : Fin (r+2) → Fin (rowLimit c),
        ∑ _g : Fin (2^(r+1)), 1 := by
      unfold rowHistogram
      apply sum_le_sum
      intro cg _
      split <;> [skip; exact Nat.zero_le _]
      apply sum_le_sum
      intro rows _
      apply sum_le_sum
      intro g _
      split <;> omega
    _ = 2^(c+1) * (rowLimit c)^(r+2) * 2^(r+1) := by simp [mul_assoc]
    _ = 2^((c+1)+(c+2)*(r+2)+(r+1)) := by simp [rowLimit,Nat.pow_add,Nat.pow_mul]
    _ < packUnit := by
      have h := Nat.mul_le_mul (by omega : c+2≤12) (by omega : r+2≤12)
      exact Nat.pow_lt_pow_right (by decide) (by omega)

def packedTransfer (r c d : ℕ) : ℕ :=
  ∑ b : Fin 12, transfer r c b d * packUnit^b.val

private theorem count_le {k} (g : Fin k → Bool) : (∑ i, cutNum (g i)) ≤ k := by
  calc
    _ ≤ ∑ _i : Fin k, 1 := sum_le_sum (fun i _ => by cases h : g i <;> simp [cutNum])
    _ = k := by simp

private theorem sumNatList_fin (n : ℕ) (f : ℕ → ℕ) :
    sumNatList (List.range n) f = ∑ x : Fin n, f x := by
  have hm (xs : List ℕ) : sumNatList xs f = (xs.map f).sum := by
    induction xs with
    | nil => rfl
    | cons a l ih => exact congrArg (f a + ·) ih
  rw [hm]
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ,Fin.sum_univ_castSucc,ih]; rfl

theorem fastBand_eq_packedTransfer_of_wordCount
    (firstCount : ∀ (r c : ℕ) (cg : Fin (2^(c+1))) (x : Fin (rowLimit c)),
      fastFirst r c cg x = ∑ xs : Fin (r+1) → Fin (rowLimit c), ∑ cuts : Fin (r+1) → Bool,
        if startOK c x ∧ runRows cg x r (initialRow c x) xs cuts then packUnit^(∑ i,cutNum (cuts i)) else 0)
    (r c d : ℕ) (hr : r≤10) :
    fastBand r c d = packedTransfer r c d := by
  unfold fastBand packedTransfer transfer
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro cg _
  by_cases hd : bitCount (c+1) cg=d
  · simp only [hd,if_true,sum_mul]
    rw [sum_comm]
    unfold fastColumn
    rw [sumNatList_fin]
    change (∑ x : Fin (rowLimit c), fastFirst r c cg x) = _
    apply sum_congr rfl
    intro x _
    rw [firstCount]
    by_cases hx : startOK c x
    · simp only [hx,if_true,true_and,walk_eq_sum,sum_mul]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro xs _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro g _
      by_cases hw : runRows cg x r (initialRow c x) xs g
      · let z : Fin 12 := ⟨∑ i,cutNum (g i),by have := count_le g; omega⟩
        have hz (b : Fin 12) : (∑ i,cutNum (g i))=b.val ↔ z=b := (Fin.ext_iff (a:=z) (b:=b)).symm
        simp only [hw,and_true,if_true,hz,ite_mul,one_mul,zero_mul]
        simp
        rfl
      · simp [hw]
    · simp [hx]
  · simp [hd]


theorem transfer_eq_bin_of_band (r c : Fin 11) (b d : Fin 12) (hrc : r.val+c.val≤10)
    (hp : fastBand r c d = packedTransfer r c d)
    (hbin : fastBand r c d = ∑ z : Fin 12, rankBin r c z d * packUnit^z.val)
    (hb : ∀ z : Fin 12, rankBin r c z d < packUnit) :
    transfer r c b d = rankBin r c b d := by
  have ha (z : Fin 12) : transfer r c z d < packUnit := by
    rw [transfer_eq_rowHistogram]
    exact histogram_lt_pack (by omega) (by omega) hrc _ _
  exact congrFun (digits_unique (k:=packUnit) (by decide +kernel)
    (fun z : Fin 12 => transfer r c z d) (fun z : Fin 12 => rankBin r c z d)
    ha hb (hp.symm.trans hbin)) b

end ArrayRank

namespace ArrayRank
open Finset

def resOne (c gap x : ℕ) (up : Option ℕ) := oneNeeds c gap x &&& (rowMask c ^^^ up.getD 0)
def resOff (c gap x : ℕ) (up : Option ℕ) := zeroNeeds c gap x &&& up.getD (rowMask c)

private theorem bit_eq_iff (x y : ℕ) : x = y ↔ ∀ k, x.testBit k = y.testBit k :=
  ⟨fun h k => congrArg (fun z : ℕ => z.testBit k) h,Nat.eq_of_testBit_eq⟩

private theorem needs_high {c gap x k : ℕ} (hx : x < rowLimit c) (hk : c+2 ≤ k) :
    (oneNeeds c gap x).testBit k=false ∧ (zeroNeeds c gap x).testBit k=false := by
  have h := Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hk))
  simp [oneNeeds,zeroNeeds,rowMask,rowLimit,h,show ¬k<c+2 by omega]

private theorem good_residual (c gap x : ℕ) (up down : Option ℕ) (hx : x < rowLimit c) :
    goodRow c gap x up down ↔
    resOne c gap x up &&& down.getD 0 = resOne c gap x up ∧
    resOff c gap x up &&& down.getD (rowMask c) = 0 := by
  unfold goodRow resOne resOff
  simp only [bit_eq_iff,← forall_and, Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.zero_testBit]
  apply forall_congr'
  intro k
  rcases lt_or_ge k (c+2) with hk|hk
  · have hm : (rowMask c).testBit k = true := by simp [rowMask,rowLimit,hk]
    rw [hm]
    cases up <;> cases down <;> simp only [Option.getD_none,Option.getD_some,Nat.zero_testBit,hm] <;> grind
  · obtain ⟨h1,h0⟩ := needs_high (gap:=gap) hx hk
    simp [h1,h0]

theorem good_some (c gap x : ℕ) (up : Option ℕ) (y : ℕ) (hx : x < rowLimit c) :
    goodRow c gap x up (some y) ↔
      (resOne c gap x up &&& y = resOne c gap x up) ∧ (resOff c gap x up &&& y = 0) :=
  good_residual c gap x up (some y) hx

theorem good_none (c gap x : ℕ) (up : Option ℕ) (hx : x < rowLimit c) :
    goodRow c gap x up none ↔ resOne c gap x up = 0 ∧ resOff c gap x up = 0 := by
  have hm : resOff c gap x up &&& rowMask c = resOff c gap x up := by
    apply Nat.eq_of_testBit_eq
    intro k
    rcases lt_or_ge k (c+2) with hk|hk
    · simp [rowMask,rowLimit,hk]
    · simp [resOff,(needs_high (gap:=gap) hx hk).2]
  rw [good_residual _ _ _ _ _ hx]
  simp [hm,eq_comm]

private theorem inner_mask_shift (c : ℕ) : innerMask c = (2^c-1) <<< 1 := by
  have h := Nat.one_le_two_pow (n := c)
  simp only [innerMask,rowMask,rowLimit,pow_succ,Nat.shiftLeft_eq]
  omega

theorem inner_full (c u : ℕ) :
    (∀ j : Fin c, u.testBit (j.val+1)=true) ↔ (u &&& innerMask c)=innerMask c := by
  rw [bit_eq_iff]
  have mb (k : ℕ) : (innerMask c).testBit k = (decide (1 ≤ k) && decide (k-1<c)) := by
    rw [inner_mask_shift,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  constructor
  · intro h k
    by_cases hi : 1 ≤ k <;> by_cases hk : k-1<c <;> simp [mb,hi,hk]
    simpa [show k-1+1=k by omega] using h ⟨k-1,hk⟩
  · intro h j
    simpa [mb,j.isLt] using h (j.val+1)

theorem fastPop_eq (k x : ℕ) : fastPop k x = bitCount k x := by
  induction k generalizing x with
  | zero => simp [bitCount,fastPop]
  | succ k ih =>
    simp only [fastPop,ih,bitCount,card_filter,Fin.sum_univ_succ]
    congr 1
    · rcases Nat.mod_two_eq_zero_or_one x with h|h <;> simp [h,Nat.testBit_zero]
    · apply sum_congr rfl
      intro j _
      have he := Nat.testBit_shiftRight (i:=1) (j:=j.val) x
      simpa [Nat.shiftRight_eq_div_pow,Nat.add_comm] using congrArg (fun v : Bool => if v then 1 else 0) he

private theorem on_off_masks (c gap x : ℕ) (hx : x < rowLimit c) :
    oneNeeds c gap x &&& rowMask c = oneNeeds c gap x ∧
    zeroNeeds c gap x &&& rowMask c = zeroNeeds c gap x := by
  simp only [bit_eq_iff,← forall_and,Nat.testBit_and]
  intro k
  rcases lt_or_ge k (c+2) with h|h
  · simp [rowMask,rowLimit,h]
  · simp [(needs_high (gap:=gap) hx h).1,(needs_high (gap:=gap) hx h).2]

theorem res_initial (c gap x : ℕ) (hx : x < rowLimit c) :
    resOne c gap x none = oneNeeds c gap x ∧ resOff c gap x none = zeroNeeds c gap x := by
  simpa [resOne,resOff] using on_off_masks c gap x hx

theorem res_gap (c gap x : ℕ) (hx : x < rowLimit c) :
    resOne c gap x (some 0) = oneNeeds c gap x ∧ resOff c gap x (some 0) = 0 := by
  simp [resOne,resOff,(on_off_masks c gap x hx).1]

theorem good_bottom (c gap x y : ℕ) (hx : x < rowLimit c) :
    goodRow c gap x (some y) none ↔
      (oneNeeds c gap x &&& y = oneNeeds c gap x) ∧ (zeroNeeds c gap x &&& y = 0) := by
  rw [good_none c gap x (some y) hx]
  unfold resOne resOff
  simp only [Option.getD_some]
  apply and_congr_left
  intro _
  simp only [bit_eq_iff,Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
  apply forall_congr'
  intro k
  rcases lt_or_ge k (c+2) with h|h
  · simp [rowMask,rowLimit,h]
  · simp [(needs_high (gap:=gap) hx h).1]

theorem good_bottom_gap (c gap x : ℕ) (hx : x < rowLimit c) :
    goodRow c gap x (some 0) none ↔ oneNeeds c gap x = 0 := by
  rw [good_none c gap x (some 0) hx,(res_gap c gap x hx).1,(res_gap c gap x hx).2]
  simp

end ArrayRank

namespace ArrayRank
open Finset

private theorem list_nodup_sum (xs : List ℕ) (f : ℕ → ℕ) (h : xs.Nodup) :
    sumNatList xs f = ∑ x ∈ xs.toFinset, f x := by
  induction xs with
  | nil => simp [sumNatList]
  | cons x xs ih =>
    have hh := List.nodup_cons.mp h
    simp [sumNatList,List.toFinset_cons,hh.1] at ih ⊢
    exact ih hh.2

theorem sumNatList_range (n : ℕ) (f : ℕ → ℕ) : sumNatList (List.range n) f = ∑ x : Fin n, f x.val := by
  rw [list_nodup_sum _ _ List.nodup_range,Fin.sum_univ_eq_sum_range]
  have eq : (List.range n).toFinset = range n := by ext i; simp
  rw [eq]

private theorem masks_sum (c l r : ℕ) (last : Bool) (f : ℕ → ℕ) :
    sumNatList (masksWith c l r last) f = ∑ x : Fin (rowLimit c),
      if (if last then leftCost c x = l ∧ rightCost c x = r
          else x.val ≠ 0 ∧ leftCost c x ≤ l ∧ rightCost c x ≤ r) then f x else 0 := by
  have filt (ys : List ℕ) (p : ℕ → Bool) : sumNatList (ys.filter p) f =
      sumNatList ys (fun x => if p x then f x else 0) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      by_cases hy : p y = true <;> simp [sumNatList,hy] at ih ⊢ <;> exact ih
  unfold masksWith
  rw [filt,sumNatList_range]
  apply sum_congr rfl
  intro x _
  cases last <;> simp [fastPop_eq,leftCost,rightCost,Nat.shiftRight_eq_div_pow,and_assoc]

private def wordSum (c cg first k : ℕ) (s : RowState) : ℕ :=
  ∑ xs : Fin (k+1) → Fin (rowLimit c), ∑ cuts : Fin (k+1) → Bool,
    if runRows cg first k s xs cuts then packUnit ^ (∑ i,cutNum (cuts i)) else 0

private theorem word_zero (c cg first : ℕ) (s : RowState) : wordSum c cg first 0 s =
    ∑ x : Fin (rowLimit c), ∑ cut : Bool, if finishOK c cg first s x cut then packUnit ^ cutNum cut else 0 := by
  unfold wordSum
  rw [sum_tuples_pair]
  simp only [runRows,Fin.cons_zero,Fintype.sum_unique,cut_sum_cons,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]

private theorem word_succ (c cg first k : ℕ) (s : RowState) : wordSum c cg first (k+1) s =
    ∑ x : Fin (rowLimit c), ∑ cut : Bool, if nextOK c cg s x cut then
      packUnit ^ cutNum cut * wordSum c cg first k (advance c s x cut) else 0 := by
  unfold wordSum
  rw [sum_tuples_pair]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro cut _
  by_cases hn : nextOK c cg s x cut <;>
    simp [runRows,cut_sum_cons,hn,pow_add,Finset.mul_sum,mul_ite]

private theorem word_empty (c cg first k : ℕ) (s : RowState) (hl : s.left+s.right<k) :
    wordSum c cg first k s = 0 := by
  unfold wordSum
  apply sum_eq_zero
  intro xs _
  apply sum_eq_zero
  intro cuts _
  apply if_neg
  intro h
  exact (not_le_of_gt hl) (run_rows_bound row_cost_pos cg first k s xs cuts h)

private theorem good_open (c cg : ℕ) (s : RowState) (hc : s.curr < rowLimit c) :
    goodRow c cg s.curr s.prev (some 0) ↔ resOne c cg s.curr s.prev = 0 := by
  rw [good_some _ _ _ _ _ hc]
  simp [eq_comm]

private theorem fast_eq_words (r c cg first : ℕ) (s : RowState) (hc : s.curr < rowLimit c) :
    fastWalk c cg (leftCost c first) (rightCost c first) r s.curr (resOne c cg s.curr s.prev)
        (resOff c cg s.curr s.prev) s.covered s.left s.right = wordSum c cg first r s := by
  induction r generalizing s with
  | zero =>
    rw [fastWalk,word_zero]
    by_cases hl : s.left+s.right=0
    · have h0 : s.left=0 := by omega
      have h1 : s.right=0 := by omega
      simp only [hl,bne_self_eq_false, Bool.false_eq_true, if_false,masks_sum]
      apply sum_congr rfl
      intro x _
      rw [Fintype.sum_bool,add_comm (if finishOK _ _ _ _ _ true then _ else _)]
      simp only [finishOK, h0,h1,true_and,gapNeighbor,cutNum,Bool.false_eq_true,if_false,if_true,pow_zero,pow_one,
        good_open c cg s hc, good_bottom_gap c cg x.val x.isLt, good_some c cg s.curr s.prev x.val hc,
        good_bottom c cg x.val s.curr x.isLt,inner_full, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
      split_ifs <;> simp_all <;> tauto
    · simp only [bne_iff_ne, if_pos hl]
      symm
      apply sum_eq_zero
      intro x _
      apply sum_eq_zero
      intro b _
      apply if_neg
      rintro ⟨h0,h1,_⟩
      exact hl (by omega)
  | succ k ih =>
    rw [fastWalk]
    by_cases hl : s.left+s.right<k+1
    · simp [hl,word_empty c cg first _ s hl]
    · rw [if_neg hl,masks_sum,word_succ]
      apply sum_congr rfl
      intro x _
      rw [Fintype.sum_bool,add_comm (if nextOK _ _ _ _ true then _ else _)]
      have i0 := ih (advance c s x false) x.isLt
      have i1 := ih (advance c s x true) x.isLt
      have hres := res_gap c cg x.val x.isLt
      simp only [advance,gapNeighbor,Bool.false_eq_true,if_false,if_true] at i0 i1
      rw [hres.1,hres.2] at i1
      change fastWalk _ _ _ _ _ _ (oneNeeds c cg x &&& (rowMask c ^^^ s.curr)) (zeroNeeds c cg x &&& s.curr) _ _ _ = _ at i0
      simp only [fastPop_eq, show bitCount (c+1) x.val = leftCost c x from rfl,
        show bitCount (c+1) (x.val/2) = rightCost c x by simp [rightCost,Nat.shiftRight_eq_div_pow],
        nextOK,gapNeighbor,cutNum,Bool.false_eq_true,if_false,if_true,pow_zero,pow_one,one_mul,
        good_open c cg s hc, good_some c cg s.curr s.prev x.val hc,
        Bool.and_eq_true,beq_iff_eq]
      rw [i0,i1]
      split_ifs <;> simp_all <;> tauto

theorem fastFirst_eq_words (r c : ℕ) (cg : Fin (2^(c+1))) (x : Fin (rowLimit c)) :
    fastFirst r c cg x = ∑ xs : Fin (r+1) → Fin (rowLimit c), ∑ cuts : Fin (r+1) → Bool,
      if startOK c x ∧ runRows cg x r (initialRow c x) xs cuts then packUnit ^ (∑ i,cutNum (cuts i)) else 0 := by
  have right : bitCount (c+1) (x.val/2)=rightCost c x := by simp [rightCost,Nat.shiftRight_eq_div_pow]
  have left : bitCount (c+1) x.val = leftCost c x := rfl
  by_cases h : startOK c x
  · have hz := res_initial c cg x.val x.isLt
    have hfast := fast_eq_words r c cg x (initialRow c x) x.isLt
    simp only [initialRow,hz.1,hz.2] at hfast
    rw [fastFirst]
    simp only [fastPop_eq,right,left, Bool.and_eq_true,decide_eq_true_eq]
    rw [if_pos (show leftCost c x ≤ 5 ∧ rightCost c x ≤ 5 from h)]
    simpa [wordSum,h,initialRow] using hfast
  · simp [fastFirst,fastPop_eq,left,right,h,show ¬(leftCost c x≤5 ∧ rightCost c x≤5) from h]

end ArrayRank

namespace ArrayRank
open Finset

theorem gap_word_sum (r b : ℕ) (f : Gap (r+2) → ℕ) :
    ∑ g ∈ rankGapGroup (r+2) b, f g =
      ∑ u : Fin (2^(r+1)), if bitCount (r+1) u = b then f (decodeGap r u) else 0 := by
  classical
  let h (g : Gap (r+2)) := if g.card = b then f g else 0
  calc
    _ = ∑ g ∈ univ.filter BoundaryGap, h g := by
      simp only [rankGapGroup,sum_filter,h]
      apply sum_congr rfl
      intro g _
      by_cases h1 : BoundaryGap g <;> by_cases h2 : g.card=b <;> simp [h1,h2]
    _ = ∑ g : {G : Gap (r+2) // BoundaryGap G}, h g.val := by
      symm
      simpa using (sum_subtype_eq_sum_filter (s := univ) (p := BoundaryGap) h)
    _ = ∑ u : Fin (2^(r+1)), h (gapEquiv r u).val := (Equiv.sum_comp (gapEquiv r) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      change (if (decodeGap r u).card = b then f (decodeGap r u) else 0) = _
      rw [gap_count]

end ArrayRank

namespace ArrayRank
open Finset

theorem rankHistogram_of_rows (r c b d : ℕ)
    (hrow : ∀ (w : Fin (r+2) → Fin (rowLimit c)) (u : Fin (2^(r+1))) (v : Fin (2^(c+1))),
      RowOK w u v ↔ FullInterior (decodeGrid w) ∧ Blocks (decodeGrid w) ∧
        Valid (decodeGrid w) (decodeGap r u) (decodeGap c v)) :
    rankHistogram r c b d = rowHistogram r c b d := by
  classical
  let term (S : Grid (r+2) (c+2)) (u : Fin (2^(r+1))) (v : Fin (2^(c+1))) :=
    if (FullInterior S ∧ Blocks S) ∧ bitCount (r+1) u = b ∧ bitCount (c+1) v = d ∧
      Valid S (decodeGap r u) (decodeGap c v) then 1 else 0
  have norm : rankHistogram r c b d = ∑ S, ∑ u, ∑ v, term S u v := by
    unfold rankHistogram Shapes
    rw [sum_filter]
    apply sum_congr rfl
    intro S _
    by_cases hs : FullInterior S ∧ Blocks S
    · rw [if_pos hs,gap_word_sum]
      apply sum_congr rfl
      intro u _
      by_cases hu : bitCount (r+1) u = b
      · rw [if_pos hu,gap_word_sum]
        apply sum_congr rfl
        intro v _
        by_cases hv : bitCount (c+1) v = d <;> simp [term,hs,hu,hv]
      · simp [term,hs,hu]
    · simp [term,hs]
  rw [norm,← Equiv.sum_comp (gridEquiv r c) (fun S => ∑ u, ∑ v, term S u v)]
  let F (w : Fin (r+2) → Fin (rowLimit c)) (u : Fin (2^(r+1))) (v : Fin (2^(c+1))) :=
    term (decodeGrid w) u v
  change (∑ w, ∑ u, ∑ v, F w u v) = _
  have perm : (∑ w, ∑ u, ∑ v, F w u v) = ∑ v, ∑ w, ∑ u, F w u v := by
    conv_lhs => arg 2; intro w; rw [sum_comm]
    rw [sum_comm]
  rw [perm]
  unfold rowHistogram
  apply sum_congr rfl
  intro v _
  by_cases hv : bitCount (c+1) v=d
  · rw [if_pos hv]
    apply sum_congr rfl
    intro w _
    apply sum_congr rfl
    intro u _
    unfold F term
    simp [hrow,hv,and_comm,and_left_comm,and_assoc]
  · simp [F,term,hv]

end ArrayRank

namespace ArrayRank
open Finset

def seen (n g i : ℕ) (f : ℕ → Bool) (b : Bool) : Prop :=
  (0 < i ∧ (if g.testBit (i-1) then false else f (i-1)) = b) ∨
  (i+1 < n+2 ∧ (if g.testBit i then false else f (i+1)) = b)

private theorem seen_iff {n} (g : Fin (2^(n+1))) (i : Fin (n+2)) (f : ℕ → Bool) (b : Bool) :
    seen n g i f b ↔
    (b = false ∧ (i.castSucc ∈ decodeGap n g ∨ i.succ ∈ decodeGap n g)) ∨
    ∃ j : Fin (n+2), touch (decodeGap n g) i j ∧ f j.val = b := by
  have hi := i.isLt
  have hm : ∀ j : Fin (n+2), j.val+1=i.val → j.val=i.val-1 := by intro j h; omega
  have hc (j : Fin (n+2)) : j.castSucc ∈ decodeGap n g ↔ 0<j.val ∧ g.val.testBit (j.val-1) := by
    simp [decodeGap_mem,Fin.val_castSucc,j.isLt]
  have hs : i.succ ∈ decodeGap n g ↔ i.val+1 < n+2 ∧ g.val.testBit i.val := by simp [decodeGap_mem]
  unfold seen
  constructor
  · rintro (⟨h,hb⟩|⟨h,hb⟩)
    · by_cases hg : g.val.testBit (i.val-1) = true
      · exact Or.inl ⟨by simpa [hg] using hb.symm, Or.inl ((hc i).mpr ⟨h,hg⟩)⟩
      · let j : Fin (n+2) := ⟨i.val-1,by omega⟩
        exact Or.inr ⟨j,Or.inr ⟨by dsimp [j]; omega,fun hv => hg ((hc i).mp hv).2⟩,by simpa [hg,j] using hb⟩
    · by_cases hg : g.val.testBit i.val = true
      · exact Or.inl ⟨by simpa [hg] using hb.symm,Or.inr (hs.mpr ⟨h,hg⟩)⟩
      · let j : Fin (n+2) := ⟨i.val+1,h⟩
        exact Or.inr ⟨j,Or.inl ⟨rfl,fun hv => hg (by simpa [j] using ((hc j).mp hv).2)⟩,by simpa [j,hg] using hb⟩
  · rintro (⟨rfl,hh|hh⟩|⟨j,ha,hf⟩)
    · obtain ⟨h,hg⟩ := (hc i).mp hh
      exact Or.inl ⟨h,by simp [hg]⟩
    · obtain ⟨h,hg⟩ := hs.mp hh
      exact Or.inr ⟨h,by simp [hg]⟩
    · rcases ha with ⟨hj,hg⟩ | ⟨hj,hg⟩
      · have hh : i.val+1 < n+2 := hj ▸ j.isLt
        have hv : ¬g.val.testBit i.val = true := by
          intro hv
          apply hg ((hc j).mpr ⟨by omega,by rwa [← hj,Nat.add_sub_cancel]⟩)
        exact Or.inr ⟨hh,by simpa [hv,hj] using hf⟩
      · have hh : 0 < i.val := by omega
        have hv : ¬g.val.testBit (i.val-1) = true := fun h => hg ((hc i).mpr ⟨hh,h⟩)
        exact Or.inl ⟨hh,by rw [if_neg hv, ← hm j hj]; exact hf⟩

private theorem testBit_bound {x w i : ℕ} (hx : x < 2^w) (hi : w ≤ i) : x.testBit i = false :=
  Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi))

private theorem allowed_bit {c} (g : Fin (2^(c+1))) (i : ℕ) :
    (((2^(c+1)-1) ^^^ g.val).testBit i) = (decide (i<c+1) && !g.val.testBit i) := by
  by_cases h : i < c+1
  · simp [h]
  · simp [h,testBit_bound g.isLt (by omega : c+1 ≤ i)]

theorem needs_bit {c} (g : Fin (2^(c+1))) (x : Fin (rowLimit c)) (j : Fin (c+2)) :
    ((oneNeeds c g x).testBit j = true ↔ x.val.testBit j = true ∧ ¬seen c g j (Nat.testBit x.val) true) ∧
    ((zeroNeeds c g x).testBit j = true ↔ x.val.testBit j = false ∧ ¬seen c g j (Nat.testBit x.val) false) := by
  have hj := j.isLt
  have hx : x.val < 2^(c+2) := x.isLt
  by_cases hn : 0<j.val <;> by_cases hu : j.val+1 < c+2
  all_goals
    have hsmall : j.val-1 < c+1 ∨ j.val=0 := by omega
    simp only [oneNeeds,zeroNeeds,rowMask,rowLimit,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,seen]
    simp (disch := omega) only [hn,hu, Nat.add_comm 1 j.val, decide_true, decide_false,
      Bool.true_and,Bool.false_and,Bool.and_false,Bool.and_true,Bool.bne_false,Bool.true_bne,
      Bool.bne_true,Bool.false_bne,Bool.or_false,Bool.false_or,true_and,false_and,false_or,or_false]
    try simp (disch := omega) [testBit_bound g.isLt, testBit_bound hx] at *
    all_goals grind

private def vertical {r c} (rows : Fin (r+2) → Fin (rowLimit c)) (j : Fin (c+2)) (i : ℕ) : Bool :=
  if h : i < r+2 then (rows ⟨i,h⟩).val.testBit j.val else false

private theorem vertical_bits {r c} (rows : Fin (r+2) → Fin (rowLimit c)) (rg : Fin (2^(r+1)))
    (i : Fin (r+2)) (j : Fin (c+2)) :
    let U := rowBefore rows rg i
    let D := rowAfter rows rg i
    (((U.getD 0 ||| D.getD 0).testBit j = true) ↔ seen r rg i (vertical rows j) true) ∧
    ((((rowMask c ^^^ U.getD (rowMask c)) ||| (rowMask c ^^^ D.getD (rowMask c))).testBit j = true) ↔
      seen r rg i (vertical rows j) false) := by
  have hi := i.isLt
  have hj := j.isLt
  have prev : i.val-1 < r+2 := by omega
  dsimp only
  by_cases hu : 0 < i.val <;> by_cases hd : i.val+1 < r+2 <;>
    by_cases gu : rg.val.testBit (i.val-1) = true <;> by_cases gd : rg.val.testBit i.val = true <;>
    simp (disch := omega) [rowBefore,rowAfter,seen,vertical,hu,hd,gu,gd,prev,rowMask,rowLimit]

theorem mask_subset (x y : ℕ) : x &&& y = x ↔ ∀ j, x.testBit j = true → y.testBit j = true := by
  constructor
  · intro h j hx
    have e := congrArg (fun w => Nat.testBit w j) h
    simpa [hx] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hx : x.testBit j = true <;> simp [hx,h]

private theorem goodRow_iff {r c} (rows : Fin (r+2) → Fin (rowLimit c))
    (rg : Fin (2^(r+1))) (cg : Fin (2^(c+1))) (i : Fin (r+2)) :
    goodRow c cg (rows i) (rowBefore rows rg i) (rowAfter rows rg i) ↔ ∀ j : Fin (c+2),
      let b := (rows i).val.testBit j
      seen r rg i (vertical rows j) b ∨ seen c cg j (Nat.testBit (rows i).val) b := by
  unfold goodRow
  simp only [mask_subset]
  constructor
  · rintro ⟨h1,h0⟩ j
    cases hb : (rows i).val.testBit j.val
    · by_cases h : seen c cg j (Nat.testBit (rows i).val) false
      · exact Or.inr h
      · exact Or.inl ((vertical_bits rows rg i j).2.mp (h0 j ((needs_bit cg (rows i) j).2.mpr ⟨hb,h⟩)))
    · by_cases h : seen c cg j (Nat.testBit (rows i).val) true
      · exact Or.inr h
      · exact Or.inl ((vertical_bits rows rg i j).1.mp (h1 j ((needs_bit cg (rows i) j).1.mpr ⟨hb,h⟩)))
  · intro h
    have outside (j : ℕ) (hj : ¬j < c+2) : (oneNeeds c cg (rows i)).testBit j = false ∧
        (zeroNeeds c cg (rows i)).testBit j = false := by
      have hv := testBit_bound (show (rows i).val < 2^(c+2) from (rows i).isLt) (by omega : c+2≤j)
      simp [oneNeeds,zeroNeeds,rowMask,rowLimit,hv,hj]
    constructor <;> intro j hj <;> by_cases hh : j < c+2
    · let k : Fin (c+2) := ⟨j,hh⟩
      obtain ⟨hb,hn⟩ := (needs_bit cg (rows i) k).1.mp hj
      have hy := h k
      simp only [hb] at hy
      exact (vertical_bits rows rg i k).1.mpr (hy.resolve_right hn)
    · rw [(outside j hh).1] at hj
      contradiction
    · let k : Fin (c+2) := ⟨j,hh⟩
      obtain ⟨hb,hn⟩ := (needs_bit cg (rows i) k).2.mp hj
      have hy := h k
      simp only [hb] at hy
      exact (vertical_bits rows rg i k).2.mpr (hy.resolve_right hn)
    · rw [(outside j hh).2] at hj
      contradiction

private theorem bit_same (a b : Bool) : (a = true ↔ b = true) ↔ a = b := by cases a <;> cases b <;> decide

theorem valid_decode_iff {r c} (rows : Fin (r+2) → Fin (rowLimit c))
    (rg : Fin (2^(r+1))) (cg : Fin (2^(c+1))) :
    Valid (decodeGrid rows) (decodeGap r rg) (decodeGap c cg) ↔
      ∀ i, goodRow c cg (rows i) (rowBefore rows rg i) (rowAfter rows rg i) := by
  simp_rw [goodRow_iff,seen_iff]
  constructor
  · intro h i j
    rcases h (i,j) with ⟨hno,hd⟩ | ⟨⟨i',j'⟩,ha,hm⟩
    · have hz : (rows i).val.testBit j.val = false := by
        simpa [decodeGrid_mem] using hno
      rcases hd with hh|hh|hh|hh
      · exact Or.inl (Or.inl ⟨hz,Or.inl hh⟩)
      · exact Or.inl (Or.inl ⟨hz,Or.inr hh⟩)
      · exact Or.inr (Or.inl ⟨hz,Or.inl hh⟩)
      · exact Or.inr (Or.inl ⟨hz,Or.inr hh⟩)
    · simp only [decodeGrid_mem,bit_same] at hm
      rcases ha with ⟨e,ht⟩|⟨e,ht⟩
      · change i=i' at e
        subst i'
        exact Or.inr (Or.inr ⟨j',ht,hm⟩)
      · change j=j' at e
        subst j'
        exact Or.inl (Or.inr ⟨i',ht,by simpa [vertical,i'.isLt] using hm⟩)
  · rintro h ⟨i,j⟩
    rcases h i j with (⟨hz,hi|hi⟩|⟨i',ht,hm⟩)|(⟨hz,hj|hj⟩|⟨j',ht,hm⟩)
    · exact Or.inl ⟨by simp [decodeGrid_mem,hz], Or.inl hi⟩
    · exact Or.inl ⟨by simp [decodeGrid_mem,hz], Or.inr (Or.inl hi)⟩
    · exact Or.inr ⟨(i',j),Or.inr ⟨rfl,ht⟩,by simpa [decodeGrid_mem,bit_same,vertical,i'.isLt] using hm⟩
    · exact Or.inl ⟨by simp [decodeGrid_mem,hz], Or.inr (Or.inr (Or.inl hj))⟩
    · exact Or.inl ⟨by simp [decodeGrid_mem,hz], Or.inr (Or.inr (Or.inr hj))⟩
    · exact Or.inr ⟨(i,j'),Or.inl ⟨rfl,ht⟩,by simpa [decodeGrid_mem,bit_same] using hm⟩

end ArrayRank

namespace ArrayRank
open Finset

private theorem rowOK_iff {r c} (rows : Fin (r+2) → Fin (rowLimit c))
    (rg : Fin (2^(r+1))) (cg : Fin (2^(c+1))) :
    RowOK rows rg cg ↔ FullInterior (decodeGrid rows) ∧ Blocks (decodeGrid rows) ∧
      Valid (decodeGrid rows) (decodeGap r rg) (decodeGap c cg) := by
  rw [blocks_rows_iff,full_rows_iff,valid_decode_iff]
  unfold RowOK
  tauto

theorem rankHistogram_eq_rowHistogram (r c b d : ℕ) :
    rankHistogram r c b d = rowHistogram r c b d := rankHistogram_of_rows r c b d rowOK_iff

end ArrayRank

namespace ArrayRank

open Finset

private def transposeGrid {r c} (S : Grid r c) : Grid c r := S.image Prod.swap

private theorem transpose_mem {r c} (S : Grid r c) (p : Fin c × Fin r) :
    p ∈ transposeGrid S ↔ p.swap ∈ S := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact hq
  · intro h
    exact mem_image.mpr ⟨p.swap,h,rfl⟩

private theorem transpose_twice {r c} (S : Grid r c) : transposeGrid (transposeGrid S) = S := by
  ext p
  simp only [transpose_mem, Prod.swap_swap]

private theorem transpose_adj {r c} (R : Gap r) (C : Gap c) (p q : Fin r × Fin c) :
    rankAdj C R p.swap q.swap ↔ rankAdj R C p q := or_comm

private theorem transpose_door {r c} (R : Gap r) (C : Gap c) (p : Fin r × Fin c) :
    door C R p.swap ↔ door R C p := by
  simp only [door,Prod.fst_swap,Prod.snd_swap]
  tauto

private theorem transpose_valid_of {r c} {S : Grid r c} {R : Gap r} {C : Gap c}
    (h : Valid S R C) : Valid (transposeGrid S) C R := by
  intro p
  rcases h p.swap with ⟨hp,hd⟩ | ⟨q,hq,hm⟩
  · exact Or.inl ⟨fun h => hp ((transpose_mem _ _).mp h),(transpose_door R C p.swap).mpr hd⟩
  · exact Or.inr ⟨q.swap,(transpose_adj R C p.swap q).mpr hq,
      by simpa only [transpose_mem,Prod.swap_swap] using hm⟩

private theorem transpose_valid {r c} (S : Grid r c) (R : Gap r) (C : Gap c) :
    Valid (transposeGrid S) C R ↔ Valid S R C :=
  ⟨fun h => transpose_twice S ▸ transpose_valid_of h, transpose_valid_of⟩

private theorem transpose_shape {r c} (S : Grid (r+2) (c+2)) (h : S ∈ Shapes r c) :
    transposeGrid S ∈ Shapes c r := by
  obtain ⟨hf,hb⟩ := (mem_filter.mp h).2
  apply mem_filter.mpr ⟨mem_univ _, ?_⟩
  constructor
  · unfold FullInterior transposeGrid
    simp only [image_image]
    exact ⟨hf.2,hf.1⟩
  · intro u v
    have e : (transposeGrid S).filter (fun p => keep u p.1 ∧ keep v p.2) =
        transposeGrid (S.filter (fun p => keep v p.1 ∧ keep u p.2)) := by
      ext p
      simp only [mem_filter,transpose_mem,Prod.fst_swap,Prod.snd_swap]
      tauto
    rw [e,transposeGrid,card_image_of_injective _ Prod.swap_injective]
    exact hb v u

theorem histogram_transpose (r c b d : ℕ) :
    rankHistogram r c b d = rankHistogram c r d b := by
  unfold rankHistogram
  apply sum_nbij' transposeGrid transposeGrid transpose_shape transpose_shape
    (fun S _ => transpose_twice S) (fun S _ => transpose_twice S)
  intro S _
  rw [sum_comm]
  simp only [transpose_valid]

end ArrayRank

/- Five occupied interior rows and five occupied interior columns force a contradiction with adjacency and the block sums. -/

namespace ArrayRank
open Finset

private abbrev Mid (i : Fin 5) : Fin 7 := i.succ.castSucc
private abbrev Plane := Fin 7 → Fin 7 → ℕ
private def pixels (S : Grid 7 7) (i j : Fin 7) : ℕ := if (i,j)∈S then 1 else 0

private def rowTotal (f : Plane) := ∑ i : Fin 5, ∑ j : Fin 7, f (Mid i) j
private def colTotal (f : Plane) := ∑ j : Fin 5, ∑ i : Fin 7, f i (Mid j)
private def edgeTotal (f : Plane) (i : Fin 7) := ∑ j : Fin 5, f i (Mid j)
private def centerTotal (f : Plane) := ∑ i : Fin 5, ∑ j : Fin 5, f (Mid i) (Mid j)
private def band (f : Plane) (s t : Fin 2) :=
  ∑ i : Fin 7, ∑ j : Fin 7, if keep s i ∧ keep t j then f i j else 0

private def endIndex (s : Fin 2) : Fin 7 := if s.val=0 then 0 else 6

private theorem line_full (f : Fin 7 → ℕ) :
    ∑ i,f i = f 0 + f 6 + ∑ i : Fin 5, f (Mid i) := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
  change (f 0 + ∑ i : Fin 5, f (Mid i)) + f 6 = _
  ac_rfl

private theorem line_cut (s : Fin 2) (f : Fin 7 → ℕ) :
    (∑ i : Fin 7, if keep s i then f i else 0) = f (endIndex s) + ∑ i : Fin 5, f (Mid i) := by
  rw [line_full]
  have hm (i : Fin 5) : keep s (Mid i) := by
    unfold keep; dsimp [Mid]; split <;> omega
  simp only [if_pos (hm _)]
  fin_cases s <;> simp [keep,endIndex]

private theorem band_parts (f : Plane) (s t : Fin 2) :
    band f s t = f (endIndex s) (endIndex t) + edgeTotal f (endIndex s) +
      (∑ i : Fin 5,f (Mid i) (endIndex t)) + centerTotal f := by
  simp only [band,ite_and,sum_ite_irrel,sum_const_zero,line_cut,sum_add_distrib,edgeTotal,centerTotal]
  ac_rfl

private theorem rectangular_sums (f : Plane) :
    band f 0 0+band f 1 1=rowTotal f+colTotal f+f 0 0+f 6 6 ∧
    band f 1 0+band f 0 1=rowTotal f+colTotal f+f 6 0+f 0 6 ∧
    band f 0 0+edgeTotal f 6+f 6 0=band f 1 0+edgeTotal f 0+f 0 0 ∧
    colTotal f=edgeTotal f 0+edgeTotal f 6+centerTotal f := by
  have rr : rowTotal f=(∑ i : Fin 5,f (Mid i) 0)+(∑ i : Fin 5,f (Mid i) 6)+centerTotal f := by
    unfold rowTotal centerTotal
    simp only [line_full,sum_add_distrib]
  have cc : colTotal f=edgeTotal f 0+edgeTotal f 6+centerTotal f := by
    unfold colTotal edgeTotal centerTotal
    simp only [line_full,sum_add_distrib]
    rw [sum_comm (f:=fun j i : Fin 5 => f (Mid i) (Mid j))]
  simp only [band_parts,rr,cc,endIndex,Fin.val_zero,Fin.val_one,if_true,one_ne_zero,if_false]
  exact ⟨by ac_rfl,by ac_rfl,by ac_rfl,trivial⟩

private theorem read_band {S : Grid 7 7} (h : Blocks S) (s t : Fin 2) :
    band (pixels S) s t = 5 := by
  classical
  have eq : univ.filter (fun p : Fin 7 × Fin 7 => p∈S) = S := by ext; simp
  have hs := h s t
  rw [← eq,filter_filter,card_filter,Fintype.sum_prod_type] at hs
  rw [← hs]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  dsimp only [pixels]
  by_cases a : (i,j)∈S <;> by_cases b : keep s i <;> by_cases c : keep t j <;> simp [a,b,c]

private theorem positive_rows {S : Grid 7 7} (h : FullInterior (r:=5) (c:=5) S) :
    (∀ i : Fin 5, 1≤∑ j : Fin 7, pixels S (Mid i) j) ∧
    (∀ j : Fin 5, 1≤∑ i : Fin 7, pixels S i (Mid j)) := by
  have mid (i : Fin 5) : interiorIndex (Mid i) := by
    change 0 < i.val+1 ∧ i.val+1+1 < 7
    omega
  constructor
  · intro i
    obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp (h.1 _ (mid i))
    change a=Mid i at e
    subst a
    simpa only [pixels,if_pos hab] using
      (single_le_sum (fun j (_ : j∈(univ : Finset (Fin 7))) => Nat.zero_le (pixels S (Mid i) j)) (mem_univ b))
  · intro j
    obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp (h.2 _ (mid j))
    change b=Mid j at e
    subst b
    simpa only [pixels,if_pos hab] using
      (single_le_sum (fun i (_ : i∈(univ : Finset (Fin 7))) => Nat.zero_le (pixels S i (Mid j))) (mem_univ a))

private theorem five_ones (f : Fin 5 → ℕ) (h : ∀ i,1≤f i) (hs : ∑ i,f i=5) :
    ∀ i,f i=1 := by
  have he : ∑ _ : Fin 5, (1:ℕ) = ∑ i,f i := by simpa using hs.symm
  exact fun i => ((sum_eq_sum_iff_of_le (fun i (_ : i∈(univ : Finset (Fin 5))) => h i)).mp he i (mem_univ _)).symm

private theorem forced_unique (f : Fin 7 → ℕ) (hs : ∑ i,f i=1) {i j : Fin 7}
    (hi : f i=1) (hj : f j=1) : i=j := by
  by_contra h
  have hh := sum_le_sum_of_subset (f:=f) (subset_univ ({i,j}:Finset (Fin 7)))
  rw [sum_pair h,hi,hj,hs] at hh
  omega

private theorem excludes_five (S : Grid 7 7) (R C : Gap 7) (hf : FullInterior (r:=5) (c:=5) S)
    (hb : Blocks S) (hv : Valid S R C) : False := by
  let f := pixels S
  obtain ⟨pr,pc⟩ := positive_rows hf
  have hr : 5 ≤ rowTotal f := by simpa [rowTotal,f] using sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 5))) => pr i)
  have hc : 5 ≤ colTotal f := by simpa [colTotal,f] using sum_le_sum (fun i (_ : i∈(univ : Finset (Fin 5))) => pc i)
  obtain ⟨d0,d1,de,dt⟩ := rectangular_sums f
  have b (u v : Fin 2) : band f u v = 5 := read_band hb u v
  simp only [b] at d0 d1 de
  have row := five_ones _ pr (show rowTotal f=5 by omega)
  have col := five_ones _ pc (show colTotal f=5 by omega)
  have c0 : centerTotal f = 0 := by
    apply sum_eq_zero; intro i _
    apply sum_eq_zero; intro j _
    change pixels S (Mid i) (Mid j)=0
    by_contra hh
    have hp : (Mid i,Mid j)∈S := by simpa [pixels] using hh
    rcases hv (Mid i,Mid j) with ⟨bad,_⟩|⟨⟨x,y⟩,adj,hxy⟩
    · exact bad hp
    have hq := hxy.mpr hp
    rcases adj with ⟨e,t⟩|⟨e,t⟩
    · change Mid i=x at e
      subst x
      have e := forced_unique _ (row i) (show pixels S (Mid i) (Mid j)=1 by simp only [pixels,if_pos hp]) (show pixels S (Mid i) y=1 by simp only [pixels,if_pos hq])
      subst y
      rcases t with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
    · change Mid j=y at e
      subst y
      have e := forced_unique _ (col j) (show pixels S (Mid i) (Mid j)=1 by simp only [pixels,if_pos hp]) (show pixels S x (Mid j)=1 by simp only [pixels,if_pos hq])
      subst x
      rcases t with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  omega

theorem rankHistogram_five_five (b d : ℕ) : rankHistogram 5 5 b d = 0 := by
  unfold rankHistogram
  apply sum_eq_zero; intro S hS
  apply sum_eq_zero; intro R _
  apply sum_eq_zero; intro C _
  obtain ⟨hf,hb⟩ := (mem_filter.mp hS).2
  exact if_neg (excludes_five S R C hf hb)

end ArrayRank

namespace ArrayRank
open Finset

private theorem bin_55 : ∀ b d : Fin 12, rankBin 5 5 b d=0 := by decide +kernel

private theorem bin_swap : ∀ (r c : Fin 11) (b d : Fin 12),
    rankBin r c b d = rankBin c r d b := by
  intro r
  fin_cases r <;> decide +kernel

private theorem bin_outside : ∀ (r c : Fin 11) (b d : Fin 12),
    10<r.val+c.val → rankBin r c b d=0 := by
  intro r
  fin_cases r <;> decide +kernel

theorem rankBin_lt_unit : ∀ (r c : Fin 11) (b d : Fin 12), rankBin r c b d < packUnit := by
  intro r
  fin_cases r <;> decide +kernel

theorem patternCount_eq_bins_of_lower (lower_bins :
    ∀ (r c : Fin 11) (b d : Fin 12), c.val≤r.val → r.val+c.val≤10 → c.val<5 →
      rankHistogram r c b d=rankBin r c b d) (n : ℕ) :
    patternCount n = ∑ r : Fin 11, ∑ c : Fin 11, ∑ b : Fin 12, ∑ d : Fin 12,
      rankBin r c b d * (embedWeight n (r.val+2) b * embedWeight n (c.val+2) d) := by
  have lower (r c : Fin 11) (b d : Fin 12) (h : c.val≤r.val) (h' : r.val+c.val≤10) :
      rankHistogram r c b d = rankBin r c b d := by
    by_cases hc : c.val<5
    · exact lower_bins r c b d h h' hc
    · have h5 : c.val=5 := by omega
      have h6 : r.val=5 := by omega
      change rankHistogram r.val c.val b.val d.val = rankBin r.val c.val b.val d.val
      rw [h5,h6,rankHistogram_five_five,bin_55 b d]
  rw [patternCount_histogram]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro c _
  by_cases h : r.val+c.val≤10
  · rw [if_pos h]
    apply sum_congr rfl; intro b _
    apply sum_congr rfl; intro d _
    by_cases hc : c.val≤r.val
    · rw [lower r c b d hc h]
    · rw [histogram_transpose,lower c r d b (by omega) (by omega),bin_swap]
  · simp [h,bin_outside r c _ _ (by omega)]

end ArrayRank

/- Recover each histogram count from its base expansion, using a bound on each digit to rule out carries. -/

namespace ArrayRank
open Finset

def vectorValue (r c : ℕ) : ℕ :=
  ∑ g : Fin (2^(c+1)), fastColumn r c g * packUnit^(12*bitCount (c+1) g)

def vectorBins (r c : ℕ) : ℕ :=
  ∑ d : Fin 12, (∑ b : Fin 12, rankBin r c b d * packUnit^b.val) * packUnit^(12*d.val)

private theorem finite_digits_lt {n k : ℕ} (hk : 0<k) (f : Fin n → ℕ) (h : ∀ i,f i<k) :
    (∑ i,f i*k^i.val) < k^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (Fin.tail f) (fun i => h i.succ)
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one]
    calc
      _ = f 0 + k*(∑ i : Fin n, Fin.tail f i * k^i.val) := by
        rw [mul_sum]; congr 1
        exact sum_congr rfl fun i _ => by simp [Fin.tail,pow_succ]; ring
      _ < k + k*(∑ i : Fin n, Fin.tail f i * k^i.val) := Nat.add_lt_add_right (h 0) _
      _ = k*((∑ i : Fin n, Fin.tail f i * k^i.val)+1) := by ring
      _ ≤ k*k^n := Nat.mul_le_mul_left k ht
      _ = _ := by ring

private theorem regroup_vector (r c : Fin 11) :
    vectorValue r c = ∑ d : Fin 12, fastBand r c d * (packUnit^12)^d.val := by
  unfold vectorValue fastBand
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl; intro g _
  have hc : bitCount (c.val+1) g ≤ c.val+1 := by
    simpa [bitCount] using card_le_univ (univ.filter (fun j : Fin (c.val+1) => g.val.testBit j.val=true))
  let k : Fin 12 := ⟨bitCount (c.val+1) g,by omega⟩
  have eq (d : Fin 12) : (bitCount (c.val+1) g=d.val) ↔ k=d :=
    (Fin.ext_iff (a:=k) (b:=d)).symm
  simp [eq,ite_mul,k,pow_mul]

theorem histogram_eq_bin_of_vector (r c : Fin 11) (b d : Fin 12) (hs : r.val+c.val≤10)
    (cert : vectorValue r c = vectorBins r c) : rankHistogram r c b d = rankBin r c b d := by
  have hband (i : Fin 12) : fastBand r c i = packedTransfer r c i :=
    fastBand_eq_packedTransfer_of_wordCount fastFirst_eq_words _ _ _ (by omega)
  have uk : 0<packUnit := by decide +kernel
  have hdiam (i : Fin 12) : fastBand r c i < packUnit^12 := by
    rw [hband]
    apply finite_digits_lt uk
    intro j
    rw [transfer_eq_rowHistogram]
    exact histogram_lt_pack (by omega) (by omega) hs _ _
  have tb (i : Fin 12) : (∑ j : Fin 12, rankBin r c j i*packUnit^j.val) < packUnit^12 :=
    finite_digits_lt uk _ (fun j => rankBin_lt_unit r c j i)
  rw [regroup_vector,vectorBins] at cert
  simp only [pow_mul] at cert
  have coeff := congrFun (digits_unique (Nat.pow_pos uk) (fun z : Fin 12 => fastBand r c z)
    (fun z : Fin 12 => ∑ j : Fin 12, rankBin r c j z*packUnit^j.val) hdiam tb cert) d
  rw [rankHistogram_eq_rowHistogram,← transfer_eq_rowHistogram]
  exact transfer_eq_bin_of_band r c b d hs (hband d) coeff (fun j => rankBin_lt_unit r c j d)

end ArrayRank

namespace ArrayRank
open Finset

def vectorWeighted (c m : ℕ) (f : Fin (2^(c+1)) → ℕ) : ℕ :=
  ∑ g : Fin (2^(c+1)), if m.testBit g then f g * packUnit^(12*bitCount (c+1) g) else 0

private theorem w_zero (c m : ℕ) : vectorWeighted c m (fun _ => 0) = 0 := by
  simp [vectorWeighted]

private theorem w_mask_zero (c : ℕ) (f : Fin (2^(c+1)) → ℕ) : vectorWeighted c 0 f = 0 := by
  simp [vectorWeighted]

private theorem w_add (c m : ℕ) (f h : Fin (2^(c+1)) → ℕ) :
    vectorWeighted c m (fun g => f g + h g) = vectorWeighted c m f + vectorWeighted c m h := by
  unfold vectorWeighted
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  cases z : m.testBit g <;> simp [z,Nat.add_mul]

private theorem w_scale (c m k : ℕ) (f : Fin (2^(c+1)) → ℕ) :
    vectorWeighted c m (fun g => k * f g) = k * vectorWeighted c m f := by
  unfold vectorWeighted
  rw [mul_sum]
  apply sum_congr rfl
  intro g _
  cases z : m.testBit g <;> simp [z,Nat.mul_assoc]

private theorem w_and (c m q : ℕ) (f : Fin (2^(c+1)) → ℕ) :
    vectorWeighted c (m &&& q) f = vectorWeighted c m (fun g => if q.testBit g then f g else 0) := by
  unfold vectorWeighted
  apply sum_congr rfl
  intro g _
  cases a : m.testBit g <;> cases b : q.testBit g <;> simp [Nat.testBit_and,a,b]

private theorem w_list (c m : ℕ) (xs : List ℕ) (f : ℕ → Fin (2^(c+1)) → ℕ) :
    vectorWeighted c m (fun g => sumNatList xs (fun x => f x g)) =
    sumNatList xs (fun x => vectorWeighted c m (f x)) := by
  induction xs with
  | nil => apply w_zero
  | cons x xs ih =>
    change vectorWeighted c m (fun g => f x g + sumNatList xs (fun y => f y g)) =
      vectorWeighted c m (f x) + sumNatList xs (fun y => vectorWeighted c m (f y))
    rw [w_add,ih]

theorem exactScore_eq (c m : ℕ) :
    exactScore c m = vectorWeighted c m (fun _ => 1) := by
  by_cases h : m = 0
  · simp [exactScore,h,w_mask_zero]
  rw [exactScore,if_neg h,sumNatList_range]
  simp [vectorWeighted,fastPop_eq]

private theorem list_same (xs : List ℕ) (f h : ℕ → ℕ) (hh : ∀ x, f x=h x) :
    sumNatList xs f=sumNatList xs h := congrArg _ (funext hh)

private theorem vec_eval (v : VectorContext) (c tl tr k curr miss used l h m : ℕ)
    (hs : ∀ z, v.score z=vectorWeighted c z (fun _ => 1)) :
    vectorWalk v c tl tr k curr miss used l h m =
      vectorWeighted c m (fun g => wordScalar v c g tl tr k curr miss used l h) := by
  induction k generalizing curr miss used l h m with
  | zero =>
    rw [vectorWalk]
    by_cases hz : (l+h != 0) = true
    · simp only [hz,wordScalar,if_true,w_zero]
    simp only [wordScalar,if_neg hz]
    rw [w_list]
    apply list_same
    intro x
    split
    · exact (w_zero c m).symm
    · simp only [hs,vectorWeighted,Nat.testBit_and,Finset.mul_sum,← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro g _
      split_ifs <;> simp_all [Bool.and_eq_true] <;> first | omega | ring
  | succ k ih =>
    rw [vectorWalk]
    by_cases hz : l+h < k+1 ∨ ¬room c used (k+1) l h tl tr
    · simp only [hz,wordScalar,if_true,w_zero]
    simp only [wordScalar,if_neg hz]
    rw [w_list]
    apply list_same
    intro x
    simp only [ih]
    rw [w_add]
    congr 1
    · split
      · rename_i hq
        rw [← w_and,hq,w_mask_zero]
      · rw [w_and]
    · have he (y : ℕ) (f : Fin (2^(c+1)) → ℕ) :
          vectorWeighted c m (fun g => if y.testBit g then packUnit * f g else 0) =
          packUnit * vectorWeighted c (m &&& y) f := by
        rw [w_and,← w_scale]
        congr 1
        funext g
        cases z : y.testBit g <;> simp [z]
      rw [he]
      split
      · rename_i hq
        rw [hq,w_mask_zero,mul_zero]
      · rfl

theorem vectorFirst_eq_weighted (v : VectorContext) (r c top : ℕ)
    (hs : ∀ z, v.score z=vectorWeighted c z (fun _ => 1)) :
    vectorFirst v r c top =
      ∑ g : Fin (2^(c+1)), scalarFirst v r c g top * packUnit^(12*bitCount (c+1) g) := by
  simp only [vectorFirst,scalarFirst]
  by_cases hv : v.left top ≤ 5 ∧ v.right top ≤ 5
  · simp only [if_pos hv]
    rw [vec_eval v _ _ _ _ _ _ _ _ _ _ hs,vectorWeighted]
    apply sum_congr rfl
    intro g _
    simp [vectorAll,g.isLt]
  · simp [hv]

end ArrayRank

namespace ArrayRank
private def truth0 : Array ℕ := #[
  255,
  35,
  11,
  87
]
private def truth1 : Array ℕ := #[
  4294967295,
  252645135,
  9175215,
  1145853279,
  65535,
  3599,
  589505455,
  320034655
]
private def truth2 : Array ℕ := #[
  340282366920938463463374607431768211455,
  1324055902416102970674609367438786815,
  3468212814869427600172034241374975,
  113427469109100451715342086640495842815,
  74567682349004793905315577855,
  270803810812254625442169087,
  42785178964348405959177792812144110335,
  21517206528168367499326368896509236735,
  18446744073709551615,
  71777214294589695,
  185800285268735,
  6076575239969789439,
  20016609818878733144904388676499275775,
  72693344458850538944197479971553535,
  2674236895286554759294392684036467455,
  6682588658960690550142249577114719743
]
private def truth3 : Array ℕ := #[
  13407807929942597099574024998205846127479365820592393377723561443721764030073546976801874298166903427690031858186486050853753882811946569946433649006084095,
  204583791292591926691396081575382549208529011407180575518006033900266475884974090617542369930984076593222635430161375266700549045759594884514604711935,
  2081181577518034575702672022191904762366493689136634958645075560977542900456298005016324430366882165611101503963201753111646914764462516580581375,
  4469269309980897455441872807800331863923939287590367247624771151492357023829247975692563828394066920290045462787939031660447757391047279641979470579367935,
  726838724295606890509921801691610055143498307623095356558689689527106077364635040561028680485123622079561121241075102686324128571457535,
  10351142245660443001774882238346620089062246418379195772455992697050325560706077896823417549675311152202404392633548303062955786239,
  1787721362911765786071649426256474706007803838275156090666873034259716912449342102635413655386963436711090398937816380270002294028199745842390287862398975,
  893881139835012152422317512503429674153418582071947291540248959305052785144883796537069846731091170425949314363080734268359227477954056322229666405810175,
  39248690997186718592776008815707257331014671122157203894810618440952064860283798649867497502107188131574245014634495,
  598878358746764706849199823240417738544862766409161296592926414711568501156351353431916283963367077094988251135,
  6020571663769599048059901588394245983794546121114783803470499351042339068400102985089532162717196097355775,
  12928980563779246224512058205409564844325714260420812072914248729074619295166125049565411797672257057703752952578047,
  785625733592425007436701853866032641024197219059659579928125596816640796382660532470662278775893896092609390812264676323413826479037382157399929888178175,
  11188346807123576859173296427028343416452725654352726359268481915255202741254527340876258640538848781296225447405002855851441667656064826057540304895,
  104750897077509276335554070543021056957325823009212924407614299566861064102575627640625353953684444262130230029970273473282905261051994619433027822616575,
  261876842866067958307390702066027049525225443670697421013758053158353739469358853154038662316361328111814552781627471554299050946003896544281538120253439,
  115792089237316195423570985008687907853269984665640564039457584007913129639935,
  1766820105243087041267848467410591083712559083657179364930612997358944255,
  17973434897203101562535850733071229893901229541800069982254248165375,
  38597363079105672721098480713645222803666505607294043712503410577295713632255,
  6275664998894259916445038869732302059328830881440827703295,
  89373748148354675934651623016386443497191746052358143,
  15435529244638956054390972503991368204832469105413422182380206430537835544575,
  7717941263890082327431511405551795925718071808045710902427931200996649598975,
  52170458871371973150093482483291230068013096578180518979469110675960171323243373450590950576524916061050707619403008416885936354313592193953059072638975,
  796045880515921893740840784340009919099334674736111188786015696109986287490171558823122061988264889467792355759387955153362777580810720569343410175,
  8002712406111920547454212448775650865451120722032915590656345810732739743159324131183931256279190211265160446463295403082421623742310101221375,
  17185562922334419146594625563286476566167140832164317491569384518341657538849583808351176002667578613767116227596935524079596826998088686671926180315135,
  3068850521845410187961420138918644169292312805598112671096254146415950957894764198690850190439344987143216949040718956328939301227586384137645086212095,
  43704479715326472144053282651843963615951766022093529472847012934588515371692728116328089660372882267947129113348011319322916622644186727346929663,
  6956114252956045691286900413557324503634450576098749980403018060876636820725641021861904123263328216241927285737461290465505207588441939483001231179775,
  4296496870034315531091570679557428870931342245013610508583682024977653426167645053498532051517290961709079985460278023944086245339533591510261861580799
]
private def truth4 : Array ℕ := #[
  32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283120630877367300996091750197750389652106796057638384067568276792218642619756161838094338476170470581645852036305042887575891541065808607552399123930385521914333389668342420684974786564569494856176035326322058077805659331026192708460314150258592864177116725943603718461857357598351152301645904403697613233287231227125684710820209725157101726931323469678542580656697935045997268352998638215525166389437335543602135433229604645318478604952148193555853611059596230655,
  7524389322797446040883062092537733229786709286255942365591042456667314442386984930096710212860769417795340657030827683038844698134727362301284631268392235937583875243951827485067390432889168540459798904583851961347493402961438138317409892571406969311454956545629852567160903318873644454808418626039175260691609949036049282500668357192980174976837821551246685093927923721588007749784843196246171229662840693970933302712516988312146012401244517765743466989949769396632294237631961231141629598705401114366081875798891955552658541527505604808849729680814712227957530391280469301474478369841928076546552539119615,
  1167938939827387012257087741656473437087299686233525769783233237790359914071689993908168527734991175699923355087490178243624570794226150586890460999645418215355256782178739367998545388993137517995230724599812983743811482705727900613782280338985013846227277373027275344812697164301987574767812691839348815869120593541288864054445854055840961465443767539814152383870765002114785542731989830028512884824142845408210952335988167467837395777476089546242901688881503606327509172071168391191784513126840995094716209561075033329152590118051184936787450339983870059910592877775102301924966280139608399282175,
  10772335357103669100238292229828582628494825039656910276498070990637071259726201277199964911908453845503780761021028513707189992654128813921547446280671451419109772443458444210438031747950881344099241705792467066528623439517447134201527074910548023504973463000666715783369051753290260191660722619676946069412158099271191321613388093701022229104756061898045012231195764645106589494681418440801235007452685903621577577943954975971069328618381629483780968174758491606339803122368552687978190753146984299053650613335217935427200717641009317411100560642773916243828230636052492408739704894249935130530059873893921236975615,
  94971145180789141405469863695884969990413375523057264366393133656667101213790966126577778796192435976493286721619611273819053280153830754471864219391289063009512806159964370817305614238014244837688992683186106238684767551483551350234458097273324874897360483666819816039560925245068139788358907078031552764684530246952389718316880392918374272991258975094057996680343827463235688502168934277549034830891396697676020193061348779341148892066948388025097854535507810266613457395028123006836137017554784880056507653590091639305530513408919664906739868441072650790136656884348974268415,
  20638046665450515841754289192031100913552177130758667383595851607740187301544471527109120393902567090054620626351476355933484195113904351524595179175037908060463233629520101568849217448598705902399787177522550024620741131181253668193059446821698457774014194629892809923143926564839395540315465802756211295130249864523924657134253322303692153058744855680443305984368883958211709671259253633996411578157868256169661527723657740931478922118828503389976529151275814505229668929064613222724828215713062520367068749007228222352462532791251821516089445310271651067627172790271,
  4308934143343093594948479961214864400895062571281178490037188025961101778977130210429412330759628317139721166987340611138185503597133545590023179005037882931649179664857190760022010101795226561655596562494215471976204306208910131018299213409993830281515482213271070640983272504926984008785160723405708206095503665732720774206988690919011034979734146490091561970761702493636140103643376125892824157766793810771515907837749210278666802163853435851022297988301641035884907105622028507002648239865594246991882701587092616960509947059223533124511699625075989586966957947758774997662015539322821630928732546655124996489215,
  2154467072423985729753984584695738409726630247334137278017607307566657971145150752093698490194333782401295055715313378700228196390337392105597893158664242578773049310103027693120262616729824398016859657188524666042882979254741307099856140781212667924241054257464517047345122406482605496133068201135369343122506560190067542266454643488232278464398901149691193224587533702838027922326953810153459239855118379080510237916500007438271341230152513710109527466374424463164247620196654549859307163488772319310359630670968938573009346668721755727151903147655541718360923500147015763324851352277168971882369626865627526332415,
  279095111627852376407822673918065072905887935345660252615989519488029661278602584477274180335287279405243496479269655964121202716886217624945655141584838007703178109579584255207605922065345056860944776274180728348556737279454388833698212982515973506422648097610271573739270676850754346538118912161587565627322601608861055814126836611515444383335727234678394072087732734025567668896419351136825388822676270715092663370710364205902957257037840983601227613820869153236869843656264309782139126643440567491781248474770930966086857614467652386815,
  64981894465831686263436215849274037651860597006464296860975498013909478500646796537709278938727919120927242878438535399195427847488501523029327769427446238295112706554232060130074122439900165056121677909525821553317577514363641692170540636951437422416920465229393706775707418582180265326969941806657617869941746755251500070764528713363901635159697756059164254932796694127090967905085623085438219303553470273394881071829116701631304005954073969658267135769734628840148266129222708673429772716483751958072533951303548415839511248895,
  9967852634096944488143059584787860318436057673533552807804800049511418790990816235546579130121155157134628826015008846867224767110147124673116697807717548524822495342547702261442287196274264222939955500359675724005648881987817146926759753473997202898577110995342773603242146094348074207103941146068407460719603402767058492077934771423726081138618718321344963443968808141007966052931578170924484311322802504930095633897039280280326134678836077186438723093980470492402544250700452474701595912236639646846122076350663622655,
  91937213242116076934341586704742257324599474854919682814192313847436071712654575116013162998071291747224475963044839893436967527068368191639655531957741407773502990639759221654263081519306373466571469683647209248527194104247372020415399429348749346184930261556350733954353986861808679656245510847372089126225627543328035343526620793424965189227271869079115240549214325387952876854928357134360639715243373134309872203875534060719961257558142949440908027166680749513774034024140700542974833260219279123351732678124887721517543629293145292799,
  1901000357135941605924404511098232468261417804100910825419432083972038537580464170188070671266053733158159880054230067204894234435193414633648354878741886178133746296875256612191951120096099341723648461619101379627581810415573004072290859942608228178202989785283649422037977120182647645867831221934991455228513243664854828579536395591859290026235927147019949837315487927084045862721991207520940142370085243179591531016422730932299343672947094175201548248202717550073512799891033311273820642780081434542993999088065443484937332511595157124074937405703184001098334396852627947000161596528706067122998742999038611685375,
  413103727526134292442238302972739025261339425122608340746932838092148073186741708562569282417498368667472011604883747247159567493104070087806670955575883357953799433264899083315635418564747979503743581723585051386389824808029395858503576106755792304245753773075830393013225066643712089939101737751696442247653601823309870257517429389532342159498102554267192944580465753634761057522295507873512143582399401428511020878027860023045160935680198034202839732452267732925548089568811671111280410694020571753742136772327676906856457660165836463236852981015492745205259115158203583054300742117168287696753866571775,
  253466714314299623287225359592751412394160750859197484688487174335069262634552259317015049836703218430124787193120029815496619451080507701220003154170112672353856402683797511432816068332011370258156299024803928313346670530699859218630968233617839920398229759331631648192428110323512370161016608753737124832830813317263789172799749015733032408603414637031245738295534290949630078993377545036986807923316443512525276174514328413689198165989056095506859008329650026142042527088359534672655283325800792903379618572526127577989958200297804504423384959833233423419422375420067502318936425390050398091373973191231606358015,
  633666785770995353526154021679917912499833214137928729108310125671967039878123139710426961855934163969406842858190764573210880961627361901734152039866284363897109552933892308033851188614886319854913219532666185768008598380345423242863910828498708538244101179549432215563439459752010532288874472486543479812543133987137956388906911866624652685139652067807916915888535990941618488791575605405683243125779785185913832079328089087984503038662297304756602244874788545657281760939944645378107917319159381869071199782008978309871104420480106640746933356467169474728325195905955769086457311135795056548886873452735799230463,
  2410275649033321508845179393207983180551550163989329250901134677513171314148655180417918979201047205559360030928853567935324341351027761246093177239947049693705954388758116145624662036764891290783035847212284558398780855165402661365740598459666196998547632112291160504104400236283165094019982157232458007110749107308140247578950422879347857958986729123852731485511344479595031644333785510404279011065043779086689595455573505033934820210249446781075234871528390655,
  561186030617015314807222243026076102984481039690982599558809790283991378700515209165728597444323498782477465492295125136857204189098104149334848181021446714337102061701243297179094222277821290424376390126512425083729538619907834275121047204487293445053589219981239010608559759723629181807942915573836092729334024381545889935783234644579846252316348923262297772394736927747795059482099127704785178266525874105320247204567598604915482365836846738876399615,
  87107536509168531723006951847544477463700132338105216044944661606402319361873510929964135322313207777419303177272236183812598130843819399607030581782668294856659976139497788345622864449715138785989838549506538821829085138541864248738090117171028473186307818256478224845722177429036037492978002257876890222971540003318461305866938016324725068345802585798979779928625396941231785969470661956337203626495219672120964641756562926665637636840882175,
  803425216344440502948393131089609030635966215016638872489046332717614816468257303933814828888677732220989206934926379332954029668460598416498556543812014396259860686367566164882436728414921512253508646308370586760068196860929874529414634711999026133879453414283391099942369930640617835296317204875766715378566316786157448475797642656324125990661164961682623303318566172788981110458090302556923449808385806030424784306071458053027417691370391795744475393206255615,
  7081542291198456424714616733456926040508410065516738158753035688090743792687489925667292432822002962103701881246666902667370855925627058690048296723202334441927314972315205454072536508269836908544552755369116685226444156118404472373655062754742478245879333375813911477317897832174849143235640042758883672381623617286261731648111357228324900815469677623971275784933204964967815343575358963378918289116952181143160547428007935,
  1538880046048747829715058642121409874585012229591396188005760511019265574041227063970394896327062962452565800232050807630572694813195906492622338055568546965551314643243435971242387128236481481983549631197795148369625486445352404160217706355343460379165311798900769278871111639191117362753276186412158141845352334346149039410648777399747665536642140987527869087878269938182519518546415484110704794248132785046814719,
  321296529677368692805472038973722252580090679033295086858258065187185231576441434075337979689923908009790611210026893784587687918633108782094092708313811710255181321601185504569692665812752800675782228798229389314761074031160801222145952660042170751448902929440120445407358995882219138077393340759776444009735112711656238298318162593396669643045358390295202599129818373115688861138040472394546175430608912569632115296716831176892822430848011439118415348824539135,
  160648264894790104739543593189720974255721812543813241094909482004429876162814855427680233988595748226227399955955685555242671577556995275502765419863291491750735086669267477657652911405033686105830273048726872848850654667344282247730966773129323589484810192548358928626567116950788814599464217747796161100262726472364047179632274826157002820417430879198725612726505054425864130496699580650826505703334176245057061755705123434758771080756301009238763191912103935,
  125745186616562288511491631849669733696613515587533911638335781803492226310681547315955943009088557558587294009459800716461448155046795558019810899275674238646649489954166626632387417222750177267671497022244555717721688258966241049271806150376320295458070727787119197937843019124781536540549151045815215957211593277762180906982036360571362731324636020560497856564427061530747315079011552846017743787659722044792761102130553646100816574804300424375938889429686387111320013830463243113980051013485835251798980091349582648062293303541483165366384077905061167411653839614117530503826871749463435836069348172406273867775,
  29277332729493490369524374017525780871298102363067634700627100445065909499678676439513747247302627729085429171187423995061317495998339276300154538586623896858660875143368204936622458576720142432244344286155004853281817260590480591329123256506211366260391511378513576127432622713350903668254205812132221214724558420255226662086045764965311849107808473392550224245497220495075475094825047476029185650784181522673130868807766301858483411591923100125048260508253734233571747224054181922675545581339460255219489297859858104540602117544245218816711301703087488587146240991300737837452006971466222047946212376575,
  4490976149063543469727558557293754219282105014095879334472669251560317877640037381888273433614478174743500272134748913172763566393274896076856424801623143965280229990060327145386331294899136022095229315527718278185143221880113419378700096302204705585673460331627642756075755656804916593326103635943694842399156690713889700813044841949976989214780250437199909587226360046181223849105243105028125993026612693796753805127480900471782557650286500232346299062803988513746249744984303223391886168884661613987440839486840835096189915338295047191005946680243890691327588662517031704772509611894742450175,
  41421943826632283274373714022113313849470770227671150802343117526456016554482811386400009033939833929070852253373354903294000498677222004400182398703808171679968110053744762516350530877187763823354030094619146856561024048663973490067531724072314554018447952575763622881999165811053042394101403907530913051455611107830210120819163311495312315527809448902823767411121164557692924593105680822005474418126589605849163901082445468802031006586178563937595619154977899913921252123165615657433027605606284830544898265417715374837918987732775950261255087056671735459090471852670695952284490279833768429559773412094447190015,
  7396775683327193441852448932333513747207413285174614290985222574551753638464599041477813228886836156712145054678453324646476872907653372776294173523644912755902487249833771894250134142441583139864219594718479085684871715155483222605798367760223223056546375761914721235600528366210240264277157046643348095099949691536611209689325129160806494468491180842606446715652819510079380502804986829230098527259965728633072723283551862878570925180168077580001807045207966843216748920744485208468667988575371406578995249357727856723766190938215036230265946165823741772642518533079877940679492698786988869657353812733734158335,
  1607382973383956334019326916207277735278780335936658851178272535564240464556631971153776581143251800506291232770764382377596184636618174350491893912020883364453518879666327437979829056314294907910426738628403532241907857184603056106567135193918984047928992094879539930143957768968415672180917822737584960518559730417825780524264876929197244548504414440378450732956046132544222741388191428225755435109556514464205921178845132805572036063967053462196880370571118824324536921877921977150903367582799839522295754185906876241358647099872691962665111856411361483245098137137913048535374008941543387836375367679,
  16766024884160127317045639611689186735465785496295526195958475724375618133752252078343203616364742761890656900256103131227884641011868407839013642456622600868736327244481432011072810092415215773697049875819154653006155615851516890135041337425555943763594788761164556741112542563632746440650966130825006749982162297753169060512351882503296146716394540721232441918356676047084164086767461395467206183223288325040506759888662744400732428223898815846625933229736237058821537123512088323258820807786543969524753981070347626448098099107961655420647004510496810692598894364691028502232295404584474958728099328435312132095,
  10355485960561715182525893887919961346464194275424429219124850906012530503392949394836095325115949907514237629600773133723068623430726770094426139165943571949944669302429802935961319510135957798918043408400005593884568026001007215035978279712864787888081741276003436736346744041751721559942243139201391874020728343235765111726040995015335488591308395378959048471109509202785672016936684569071791388995038928717216076110538928023504056976779297223622353970834731943288464177136909194217372580516019462214642911855093793995449888450451861432733671546025349735998817996409573635757616066839350966342708982601102655487,
  179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474124377767893424865485276302219601246094119453082952085005768838150682342462881473913110540827237163350510684586298239947245938479716304835356329624224137215,
  41855804958468253215416862131907979778454107725009450118155365586182407620204276291770907358880301160328046586258184810029483623519757063820280685745923183539846145986816692000600865017772938381340388341514537443249396336985068988168808660090905282896115730467361995897392102061092763730264872452095,
  6496876008356335297668405718210154517349608361174477614652840685467797263186130867671333393202517535320241507263033289922681681367411377550256451752101800160053643956196250216386124913307403061782503473665715033870049032883752180889579754481334004224582556177895972180419848982692968267775,
  59923104495410530257643506361146829609502593592177830706439209139463892655736768552480818569582610655319939296661391180748625620662344462001985903907920338936503452384050186733270168389384684355387442505815589698109989775879521636996835248564505328915147861424740122576075504418491073654873256389348578820095,
  528294531135665246352339784916516606517294807943820813192811729538211400001472535897918181471736777028254044331895631613250787768007518677792952317086889741124906620767309129894662251090542585738100845990744019557890744873615362666431441255911497635040213580733791338495,
  114802945314864151012749001811545224631699038166232716629924970116618294241613485736024979221916358444816928828631173954963916761065364487353850113615431412413433306778626001013391088037093622649046782763512439244171042817517347699479221158254846966505735716863,
  23969241800954599100288619424881453923700225037794361484806581577666345929635504890471956036296856706121661542862169726642029168774301973661225608750688918094035821365752250392783212775708390827241039588093375298869266547657180350232518069539050989696992358864071824041365318373568379671581715227169465040895,
  11984620904662880045991135033982413175181789038378768913923889368917521167959038419623103086771011725566867989777989923394204573624355390616247389683138061253319265259351233991639555970600089281894588883756574731227311860373074912110755332951658246738629509260199947373436073757535111128698977345944730730495,
  1552518000124893301451405904729365058120682191726232406275383608052995780296979094392804112396168306695807825726487015418787842944765156080272008695505902491356401944952934416361082786341984260219185079536057852607589323779191341055,
  361473765169135186886943578217742377869537988178593669574891668390041243263272999583168680037604557969189078490552012093420101062242187330971896034789738817272396555096036256585513830593896664126144818824230002654567202815,
  55448017511903562240275602919880630818619941980393310954920687723620651776539042815995952657386979261128624965205890080160009768269192916844227324239654535769955790026560994326890741971761549464603960768028737535,
  511417694158788381654580768629642016747773155216799401774014263418140901305343016091379671517042795254439282861696723807632022373239985307553843367267345054495530310919244660214219259702426915047982997658116444206912863235425173503,
  10574664871353018905495047254917829322094566217229286658520321902871465475688072146490863832791288024688023545379241869702438600928834634518514149044335054577148956208641518249827136901331443253956444283339866600372670488230774333505996717290540311106816313028336841298147429704128259558405968800023498981375,
  2297965625991311860078856308618686478553596424882375015198808301681089659845356172600980544379434748520334149983252679363069906828619128644870637805579842406179454426267097264940832018473737435710633667287278369142278514530037033428264292431846954619134466934124367472825356030023471861966282162175,
  1409955316344542922894930566459307993300901320369489223608149772014950022810773146563799970824113784529817325302790133409056110696185321358127911281932529112588091000968149331262014306238981478258863306683026753211482638355126028972011874434920200818789225777055824103626006713734439410687365969411840147455,
  3524888290779287105544726969815693122279679793483594133520974341623638783171794833595399091126874853953852108237455118628121289789505997713851129084910488883983465879110365061689412671740995429966132010261298813624051477350367661917576882007130278978444328512610249935757208083334300657339963084005454118911,
  493110854499153261527303304830400414429163719268741078049504027152977022733232996524058187154171131783400490729235363527383303464462683996751272600003788441958449080173047226631524142856549004482903667216748822318336088295811827763886630366639854898310597766941366022901377479767781036797649456019102650190303406219229875374531714524414675213922763874381285717351691497311915806227145891849646132610039780837175085886117183535370834050266286920432789075075669712152335663865516241100865763157586429210798432727666191453039073298988783414146012371643409120322576499737420680752461511711993467485566402631068286975,
  114811317619015915297970033607545863096978947560247529877642285375700969565085141677170303994091420385360035659716308086101663154168292144914851629894444908030332106198816355418578672091935373002423042015714054066366989684627586528486349582242198594861756817456243840382698373725889870680812649740439374104576192822925206867886359723407848619510167104860562508108822859172498096491826650537042757978894985946426191353167172563775363724327395482944649083570349176549815220598993129213776587029874753714754171439658855091170458637135644624244973004655548398305435688568275652868716479009780331625553330175,
  17821061992880159486352560258426132369307409344851393408047869719248057037577093762426850904603371770143939379091050524797054653008623382011542502702983325684044994158700266536438124860660962784308569580539435490544447910428123054362913779071135600442914344157152072032786016514365741104533510716684450247480363665430045074605884524098462875405401033611763620304114698599490143624700395654798249612038128773184780388726798105922416280535820827109005625660032277376076666517532752445464928660358869393421360851462037972881366454242704382517641186993275250237526798405282397038892975481082085375,
  164370284833051087175767768280949427476003250677585337694707890056564555285200745795504293939430456772567874040939141457607000513513417060920509731612241198393423141789499736186246421837296204344099389746135268116157642850869693977471154842463768916870980713195091563290493183290206451190330998057234021536111785697715661711909121468804220960751271219281398480723801282406985206748575895155427239688308679122046745776339395699697412585537660092524542902097422593410948045049102927848578547787917823452901875462686981554621366317797622853530286276091873461342835122783389304864420847676470236391439752957500850175,
  1448790876589272036560731359272057794277542773296184543190119476144888426100945225687959128336304529412496322981554760408521989932813585196675481801335299968283432156593857122919586501129157971969233170370217377402730585828574733907036122772455904580045354657252505246025001328255799984780266542377364060997587207286101834302262078340236619080068863621344066383300443884499345524948682235110703802100916026451864923748638904740858357709134850427971936538547746838530420550268668239668931033814230605763779294488273695913224074364883996783819900382250208965932522872898584575,
  314834718088422090755813549882194791393851264613019104950646707389919035925323332905540626001327614730314914252407679031950589318393250587065463182742444947409843109183067111664856130071188955381295036488188795712151963233681529035728402941486625096444590041733658989331307269489051847368767455986823043196582571711265260380061803769528696753996622661323837257366047520656326092366745612658432263391923046179364524230378729495246801827803504722104914359415167329512065897467292678889884513648498518712966992980378922892421423212769748759058558945769955976183545855,
  65733065162220168277445383215379737960645984306696057080741183958415075325639137828528056168133754001139970254552757543832198735954587087457054514614892747376458281042089789868610589773813175515215831731113655415500045755889978297909308810096900307317374082367428641163452199948596491603275655846418376939156885913523763531220398116178526262348323921818849257833069841103789187720066997586147311831847298370954006786671213402422356899239562668097892721780919016414857968761326774450461917780109064398483137445541729300528320076987600013967809137749094723873314287456310858275848108258352874715657044072203288575,
  32866532592588588038009977440180899120278123981694411122567961438171423903573700566740691988284142397042140572435915878180327179297628274247151491589948003430161598050722761145514110198096548805203060827376832716273194273349842937652619784991753809978370876742693343801705724372751254127960790387287011842209320733540828669213839870511829055705886183809299489059049109530024708230939829667293623489437420504451178103846867137090615683931493488898182350751330041739530923173226099501559439465416894050373532990499147862193757741495807473613383577248814379559742115184221841645430448964630477612869345885946904575,
  1918719278206822029289117917628017176767174004936735712254879483085513707137444339177989610994289444849892475838836476958636582324463772363003768844021311438283567237489129146668064646232907910552745387353704987052068899024416497440205113610688549759946620102189854532482256502845265490616200296672895795444271186077703282884884606196538076219687550989577918639320922165740461492516816098073774031859801771132561919138322797129759505717082321662726549349898991109228231648828329224340564249053883945122755675558047974463114244277975796653087108323406930129825205834664595782295377272070225102985543896904237055,
  446736644431968542015447601585781568470735204514581828317674262162260581966299507117758063570719999559030979005574597500511907232914088557029534198109008660580627288880874835370851170938009568400386678742551782240513040866680316760559751850117183735088779676496301511299320261819741043447623786801768468842493071508409970294794681459139891611539679434625021928152046221678241917593072676211758832365284426782111984760549574245049136567868568258094131269446774348565716599175383482399671516999186116299491738727911430349387883657726438947804428025987581839747173710474144218447905279142390895598370815,
  68526857743279166713372170368862216480745010591062611915171344780888639490508518945317538341510583801509265262470252389477862874375818514060366673097494185370560517122312978017209831616093075877057867665259720205762101185748404826340147401385886947975482180471777675472437362498493212863490487911692135784354207548207337921348002140462464749977279522528596676968540680693645071641357048174560651155976998071287382395379711997470082183327831955983948297901975993294601412399921449517052701955761370626267898684335732541668775275324900932036341383067030847272576770690258684636928323969089535,
  632048703409306080236415314058125516501934360163439190709581261084839119790258628386294865098269358546696597976132742475161955115215296533997342022654222083999605178336495582906059198055848055114467123098630213776458921096736527112330986921195591415709758436029042642966340439047622466364151354198130465415226132555795090950061149185534826509758530601432280068563932940857596879371740927690331236207051680676518545473472851895587694814444528510307701439178307700014443105810931776767579881643402798687114296498091083339483087130572583208491875125421606179017747312397751390529043626997692056084221377436975103,
  29006520852891368325135488519435318495838466883272642088372361957739787155499962568027132133230543203611893357536096695539165004102265150248448939023470668980052616258108942356065151247859064124595154923653287218944666216515478360806149111017271889034823079388187339193775800331732666262213412726343737597453902919517083235752805408506009306303814222056702987976927596808432446636051035562471504136157083436415692419617437124322923492425715158994292597985770121985391492035869865128368841834947381592379603217151023139791305540813986655295584974540103001247209954118423988152127710766888363185924430830172635135,
  6303366457514599271285507468647314116627477685277658379620388837856100936971714564163953663680416592091567003533708399573047861445611140933979651363944521131855504532321486917573433566490511866224775535215465580253940290858606912060625998228385904523868355903433284853894116584090578317474148813470260373188401433443641314420506581474500254701873411986769879278589586952221652737115936088994102671746736306747096388476505213511227048415632558098404818882278336690583744519319906300193432320491680420224241676894390302683294919428669691972772500250985601035233414272552741636158689971203792779083775999,
  4108316572638760518178974662390888186604023913682674502570090489194150791248314880078747402765566277099955289814679793465855014314430839538324299948374564318867040082881925231226057722406137249134105502850623624556992090163996401271044432860677745000625927244793448114166332616027041022041925445741027373584454600177939941713053820724283501972985729532576103550505322301283277718336868842347482817019954194840037398930902544000573177913335719450339717771506150007649410453213671427135226401667202063996583687906513832156959598453126061873229492285450646401991727607894297194600812601965384326437780752355557375,
  9789230514474484972411753862055985135041863211181763424542521420929319991827232685808735700236953751177433620267679650334870159039428235072270102525404104725969881004300682711462551161170337113068644818168867522648197765777314054069094980603754889806690799298219421233306209194832162013386401221697524270724434496436970060944367212294208140242719582154676108556088493749304841793723047662594386300171167128401430034120189830367109503039702350247256426249444969284645872769820604759419612135213513472409832906857279380407674668415902316376940189426216915894700143292586340749812011038732113194730853893043912703
]
def rowTruthBank : ℕ → Array ℕ
  | 0 => truth0
  | 1 => truth1
  | 2 => truth2
  | 3 => truth3
  | 4 => truth4
  | _ => #[]

def rowTruthLookup (c x req : ℕ) : ℕ :=
  let gCount := 2^(c+1)
  (((rowTruthBank c)[x]?.getD 0) >>> (gCount*req)) &&& (2^gCount-1)
end ArrayRank

/- For each row, encode the choices of column gaps that give every required cell an equal horizontal neighbor. -/

namespace ArrayRank

private def joinWords (width low high : ℕ) : ℕ := low % 2^width ||| (high <<< width)

private theorem join_bit (width low high i : ℕ) :
    (joinWords width low high).testBit i = if i<width then low.testBit i else high.testBit (i-width) := by
  by_cases h : i<width
  · simp [joinWords,Nat.testBit_shiftLeft,h,show ¬ (width ≤ i) by omega]
  · simp [joinWords,Nat.testBit_shiftLeft,h,show width ≤ i by omega]

def gapPlane : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, j => if j=n then (2^(2^n)-1) <<< (2^n) else
      let w := gapPlane n j
      joinWords (2^n) w w

theorem gapPlane_bit {n j g : ℕ} (hj : j<n) (hg : g<2^n) :
    (gapPlane n j).testBit g = g.testBit j := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    have cap : g < 2^n+2^n := by simpa [pow_succ,Nat.mul_two] using hg
    by_cases h : g<2^n
    · by_cases eq : j=n
      · subst j
        simp (disch := omega) [gapPlane,h,Nat.testBit_lt_two_pow h]
      · simpa [gapPlane,eq,join_bit,h] using ih (by omega) h
    · have repr : g=2^n+(g-2^n) := by omega
      have small : g-2^n < 2^n := by omega
      by_cases eq : j=n
      · subst j
        have bit := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega : 2^n≤g) hg
        simp [gapPlane,small,bit,show 2^n≤g by omega]
      · have jj : j<n := by omega
        have bit : g.testBit j = (g-2^n).testBit j := calc
          _ = (2^n+(g-2^n)).testBit j := congrArg (fun v : ℕ => v.testBit j) repr
          _ = _ := Nat.testBit_two_pow_add_gt jj _
        simpa [gapPlane,eq,join_bit,h,bit] using ih jj small

def wordAll (c : ℕ) := 2^(2^(c+1))-1

private def sideWord (c slot : ℕ) (center other : Bool) :=
  if center then (if other then wordAll c ^^^ gapPlane (c+1) slot else 0)
  else (if other then gapPlane (c+1) slot else wordAll c)

private theorem side_bit {c slot g : ℕ} (hs : slot < c+1) (hg : g<2^(c+1)) (x y : Bool) :
    (sideWord c slot x y).testBit g = true ↔ (if g.testBit slot then false else y) = x := by
  cases x <;> cases y <;> cases hb : g.testBit slot <;> simp [sideWord,wordAll,gapPlane_bit hs hg,hg,hb]

private def cellWord (c x vo vz j : ℕ) : ℕ :=
  let v := x.testBit j
  if (if v then vo else vz).testBit j then wordAll c else
    (if 0<j then sideWord c (j-1) v (x.testBit (j-1)) else 0) |||
    (if j+1<c+2 then sideWord c j v (x.testBit (j+1)) else 0)

private theorem cell_bit {c g : ℕ} (hg : g<2^(c+1)) (x vo vz j : ℕ) (hj : j<c+2) :
    (cellWord c x vo vz j).testBit g = true ↔
    (if x.testBit j then vo else vz).testBit j = true ∨ seen c g j (Nat.testBit x) (x.testBit j) := by
  by_cases hv : (if x.testBit j then vo else vz).testBit j = true
  · simp [cellWord,hv,wordAll,hg]
  · simp only [cellWord,hv,seen]
    by_cases l : 0<j <;> by_cases r : j+1<c+2 <;>
      simp (disch := omega) [l,r,side_bit (g:=g) (c:=c) (hg:=hg)]

private def requireWords (all : ℕ) (cell : ℕ → ℕ) : ℕ → ℕ
  | 0 => all
  | k+1 => requireWords all cell k &&& cell k

private theorem require_bits (a : ℕ) (cell : ℕ → ℕ) (k g : ℕ) (h : a.testBit g = true) :
    (requireWords a cell k).testBit g = true ↔ ∀ j<k, (cell j).testBit g = true := by
  induction k with
  | zero => simp [requireWords,h]
  | succ k ih =>
    simp only [requireWords,Nat.testBit_and,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨lo,hi⟩ j hj
      by_cases e : j=k
      · simpa [e] using hi
      · exact lo j (by omega)
    · intro h
      exact ⟨fun j hj => h j (by omega),h k (by omega)⟩

def wordGood (c x : ℕ) (up dn : Option ℕ) : ℕ :=
  let vo := up.getD 0 ||| dn.getD 0
  let vz := (rowMask c ^^^ up.getD (rowMask c)) ||| (rowMask c ^^^ dn.getD (rowMask c))
  requireWords (wordAll c) (cellWord c x vo vz) (c+2)

theorem wordGood_bit {c x g : ℕ} (hg : g < 2^(c+1)) (hx : x < rowLimit c) (up dn : Option ℕ) :
    (wordGood c x up dn).testBit g = true ↔ goodRow c g x up dn := by
  unfold wordGood goodRow
  rw [require_bits _ _ _ _ (by simp [wordAll,hg])]
  simp only [mask_subset]
  constructor
  · intro h
    have both (j : ℕ) (hj : j<c+2) := (cell_bit hg _ _ _ _ hj).mp (h j hj)
    have high (j : ℕ) (hj : ¬j<c+2) : (oneNeeds c g x).testBit j=false ∧ (zeroNeeds c g x).testBit j=false := by
      have hb := Nat.testBit_eq_false_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : c+2≤j)))
      simp [oneNeeds,zeroNeeds,rowMask,rowLimit,hb,hj]
    constructor <;> intro j hm <;> by_cases hj : j<c+2
    · obtain ⟨hb,hn⟩ := (needs_bit ⟨g,hg⟩ ⟨x,hx⟩ ⟨j,hj⟩).1.mp hm
      have use := both j hj
      simp only [hb,if_true] at use
      exact use.resolve_right hn
    · rw [(high j hj).1] at hm
      contradiction
    · obtain ⟨hb,hn⟩ := (needs_bit ⟨g,hg⟩ ⟨x,hx⟩ ⟨j,hj⟩).2.mp hm
      have use := both j hj
      simp only [hb,Bool.false_eq_true,if_false] at use
      exact use.resolve_right hn
    · rw [(high j hj).2] at hm
      contradiction
  · rintro ⟨h1,h0⟩ j hj
    apply (cell_bit hg _ _ _ _ hj).mpr
    by_cases h : seen c g j (Nat.testBit x) (x.testBit j)
    · exact Or.inr h
    · apply Or.inl
      cases hb : x.testBit j <;> rw [hb] at h
      · exact h0 j ((needs_bit ⟨g,hg⟩ ⟨x,hx⟩ ⟨j,hj⟩).2.mpr ⟨hb,h⟩)
      · exact h1 j ((needs_bit ⟨g,hg⟩ ⟨x,hx⟩ ⟨j,hj⟩).1.mpr ⟨hb,h⟩)

def vertMiss (c x : ℕ) (row : Option ℕ) : ℕ :=
  match row with
  | none => rowMask c
  | some y => x ^^^ y

def wordRow (c x req : ℕ) : ℕ :=
  requireWords (wordAll c) (fun j =>
    if req.testBit j then
      let v := x.testBit j
      (if 0<j then sideWord c (j-1) v (x.testBit (j-1)) else 0) |||
        (if j+1<c+2 then sideWord c j v (x.testBit (j+1)) else 0)
    else wordAll c) (c+2)

theorem wordGood_eq {c x g : ℕ} (hg : g < 2^(c+1)) (hx : x < rowLimit c) (up dn : Option ℕ) :
    (wordRow c x (vertMiss c x up &&& vertMiss c x dn)).testBit g = true ↔ goodRow c g x up dn := by
  rw [← wordGood_bit hg hx up dn]
  unfold wordGood wordRow
  rw [require_bits _ _ _ _ (by simp [wordAll,hg]),require_bits _ _ _ _ (by simp [wordAll,hg])]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  unfold cellWord
  have miss (row : Option ℕ) : (vertMiss c x row).testBit j =
      !(if x.testBit j then (row.getD 0).testBit j
         else ((rowMask c) ^^^ (row.getD (rowMask c))).testBit j) := by
    have full : (rowMask c).testBit j = true := by simp [rowMask,rowLimit,hj]
    cases row with
    | none => cases hb : x.testBit j <;> simp [vertMiss,hb,full]
    | some y =>
      cases hb : x.testBit j <;> cases hy : y.testBit j <;>
        simp [vertMiss,hb,hy,full]
  cases hxj : x.testBit j <;>
    simp only [hxj, Bool.false_eq_true,if_false,if_true,Nat.testBit_and,Nat.testBit_or,miss,hxj]
  all_goals
    first
    | cases a : ((rowMask c) ^^^ up.getD (rowMask c)).testBit j <;>
      cases b : ((rowMask c) ^^^ dn.getD (rowMask c)).testBit j <;> rfl
    | cases a : (up.getD 0).testBit j <;> cases b : (dn.getD 0).testBit j <;> rfl

end ArrayRank

namespace ArrayRank

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2400000 in
private theorem truthSmall (c : Fin 5) :
    ∀ x q : Fin (rowLimit c), rowTruthLookup c x q = wordRow c x q := by
  fin_cases c <;> decide +kernel

theorem rowTruth_correct (c x req : ℕ) (hc : c≤4)
    (hx : x<rowLimit c) (hq : req<rowLimit c) : rowTruthLookup c x req = wordRow c x req :=
  truthSmall ⟨c,by omega⟩ ⟨x,hx⟩ ⟨req,hq⟩

end ArrayRank

namespace ArrayRank
open Finset
private def encodeVectorRef (entries : List (ℕ × ℕ)) :=
  (entries.map (fun p => p.2 * packUnit^p.1)).sum
private def vectorRows0_0 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[]]
private def vectorRows1_0 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[]]
private def vectorRows2_0 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[]]
private def vectorRows3_0 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[]]
private def vectorRows4_0 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[(0,1),(1,5),(2,10),(3,10),(4,5),(5,1),(12,1),(13,3),(14,1)]]
private def vectorRows5_0 : Array (List (ℕ × ℕ)) := #[
[(0,1),(1,6),(2,15),(3,20),(4,15),(5,6),(6,1),(12,1),(13,4),(14,5),(15,2)],
[(12,3),(13,4)],
[(12,3),(13,4)],
[(1,8),(2,72),(3,120),(4,56),(12,6),(13,8),(14,2)]]
private def vectorRows6_0 : Array (List (ℕ × ℕ)) := #[
[(0,2),(1,40),(2,164),(3,272),(4,202),(5,56),(12,12),(13,40),(14,44),(15,16)],
[(12,12),(13,22),(14,8)],
[(12,12),(13,22),(14,8)],
[(0,12),(1,72),(2,252),(3,402),(4,150),(5,12),(12,4),(13,10),(14,8),(15,2)]]
private def vectorRows7_0 : Array (List (ℕ × ℕ)) := #[
[(0,24),(1,216),(2,762),(3,1172),(4,822),(5,240),(6,20),(12,32),(13,108),(14,126),(15,56),(16,6)],
[(0,3),(1,24),(2,56),(3,52),(4,15),(12,19),(13,48),(14,34),(15,6)],
[(0,3),(1,24),(2,56),(3,52),(4,15),(12,19),(13,48),(14,34),(15,6)],
[(0,6),(1,80),(2,276),(3,352),(4,126)]]
private def vectorRows8_0 : Array (List (ℕ × ℕ)) := #[
[(0,40),(1,356),(2,1120),(3,1584),(4,1032),(5,252),(12,48),(13,188),(14,274),(15,176),(16,42)],
[(0,6),(1,38),(2,78),(3,58),(4,12),(12,14),(13,46),(14,48),(15,16)],
[(0,6),(1,38),(2,78),(3,58),(4,12),(12,14),(13,46),(14,48),(15,16)],
[(0,6),(1,42),(2,106),(3,112),(4,48),(5,6)]]
private def vectorRows9_0 : Array (List (ℕ × ℕ)) := #[
[(0,42),(1,296),(2,802),(3,1076),(4,750),(5,252),(6,30),(12,34),(13,148),(14,242),(15,176),(16,48)],
[(0,5),(1,22),(2,35),(3,24),(4,6),(12,5),(13,22),(14,35),(15,24),(16,6)],
[(0,5),(1,22),(2,35),(3,24),(4,6),(12,5),(13,22),(14,35),(15,24),(16,6)],
[]]
private def vectorRows10_0 : Array (List (ℕ × ℕ)) := #[
[(0,14),(1,78),(2,174),(3,194),(4,108),(5,24),(12,14),(13,78),(14,174),(15,194),(16,108),(17,24)],
[],
[],
[]]
private def vectorRows1_1 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[],
[],
[],
[],
[]]
private def vectorRows2_1 : Array (List (ℕ × ℕ)) := #[
[],
[],
[(24,2)],
[(2,2),(3,2),(13,2),(14,2)],
[],
[(12,2),(13,2),(24,2)],
[(2,2),(3,2),(13,2),(14,2)],
[(1,10),(2,14),(3,2),(12,4),(13,4)]]
private def vectorRows3_1 : Array (List (ℕ × ℕ)) := #[
[(0,6),(1,32),(2,52),(3,32),(4,6),(12,14),(13,36),(14,30),(15,8),(24,6),(25,12),(26,6)],
[(0,1),(1,4),(12,4),(13,4),(24,2)],
[(0,2),(1,4),(2,2),(12,6),(13,8),(24,7),(25,4)],
[(0,1),(1,14),(2,34),(3,10),(12,16),(13,32),(14,16)],
[(0,1),(1,4),(12,4),(13,4),(24,2)],
[(0,2),(1,4),(2,2),(12,12),(13,24),(24,5),(25,4)],
[(0,1),(1,14),(2,34),(3,10),(12,16),(13,32),(14,16)],
[(0,12),(1,60),(2,46),(12,10),(13,20),(14,4)]]
private def vectorRows4_1 : Array (List (ℕ × ℕ)) := #[
[(0,78),(1,296),(2,382),(3,188),(4,24),(12,92),(13,256),(14,236),(15,72),(24,18),(25,36),(26,18)],
[(0,18),(1,36),(2,12),(12,30),(13,40),(14,8),(24,6),(25,4)],
[(0,7),(1,14),(2,6),(12,18),(13,30),(14,10),(24,13),(25,18),(26,4)],
[(0,6),(1,34),(2,52),(3,20),(12,28),(13,66),(14,46),(15,8)],
[(0,18),(1,36),(2,12),(12,30),(13,40),(14,8),(24,6),(25,4)],
[(0,6),(1,19),(2,9),(12,24),(13,36),(14,12),(24,6),(25,9),(26,3)],
[(0,6),(1,34),(2,52),(3,20),(12,28),(13,66),(14,46),(15,8)],
[(0,26),(1,78),(2,70),(3,16),(12,16),(13,24),(14,8)]]
private def vectorRows5_1 : Array (List (ℕ × ℕ)) := #[
[(0,169),(1,620),(2,817),(3,450),(4,84),(12,206),(13,632),(14,670),(15,268),(16,24),(24,31),(25,76),(26,59),(27,14)],
[(0,38),(1,84),(2,51),(3,8),(12,51),(13,94),(14,43),(15,4),(24,8),(25,10),(26,2)],
[(0,4),(1,8),(2,4),(12,14),(13,28),(14,14),(24,10),(25,20),(26,10)],
[(0,9),(1,42),(2,70),(3,40),(4,6),(12,27),(13,76),(14,69),(15,20)],
[(0,38),(1,84),(2,51),(3,8),(12,51),(13,94),(14,43),(15,4),(24,8),(25,10),(26,2)],
[(0,2),(1,4),(2,2),(12,6),(13,12),(14,6),(24,4),(25,8),(26,4)],
[(0,9),(1,42),(2,70),(3,40),(4,6),(12,27),(13,76),(14,69),(15,20)],
[(0,16),(1,44),(2,38),(3,8),(12,12),(13,20),(14,8)]]
private def vectorRows6_1 : Array (List (ℕ × ℕ)) := #[
[(0,200),(1,798),(2,1200),(3,830),(4,252),(5,24),(12,240),(13,848),(14,1096),(15,608),(16,120),(24,30),(25,84),(26,78),(27,24)],
[(0,34),(1,90),(2,70),(3,14),(12,46),(13,112),(14,78),(15,12),(24,6),(25,12),(26,6)],
[(0,4),(1,12),(2,12),(3,4),(12,8),(13,24),(14,24),(15,8),(24,4),(25,12),(26,12),(27,4)],
[(0,4),(1,18),(2,30),(3,16),(12,16),(13,52),(14,56),(15,20)],
[(0,34),(1,90),(2,70),(3,14),(12,46),(13,112),(14,78),(15,12),(24,6),(25,12),(26,6)],
[(0,2),(1,6),(2,6),(3,2),(12,4),(13,12),(14,12),(15,4),(24,2),(25,6),(26,6),(27,2)],
[(0,4),(1,18),(2,30),(3,16),(12,16),(13,52),(14,56),(15,20)],
[(0,8),(1,28),(2,34),(3,14),(12,4),(13,8),(14,4)]]
private def vectorRows7_1 : Array (List (ℕ × ℕ)) := #[
[(0,130),(1,560),(2,898),(3,636),(4,168),(12,172),(13,696),(14,1056),(15,712),(16,180),(24,18),(25,60),(26,72),(27,36),(28,6)],
[(0,16),(1,56),(2,67),(3,30),(4,3),(12,19),(13,64),(14,74),(15,32),(16,3),(24,2),(25,6),(26,6),(27,2)],
[],
[(0,2),(1,12),(2,27),(3,26),(4,9),(12,7),(13,30),(14,48),(15,34),(16,9)],
[(0,16),(1,56),(2,67),(3,30),(4,3),(12,19),(13,64),(14,74),(15,32),(16,3),(24,2),(25,6),(26,6),(27,2)],
[],
[(0,2),(1,12),(2,27),(3,26),(4,9),(12,7),(13,30),(14,48),(15,34),(16,9)],
[]]
private def vectorRows8_1 : Array (List (ℕ × ℕ)) := #[
[(0,62),(1,324),(2,672),(3,692),(4,354),(5,72),(12,72),(13,360),(14,720),(15,720),(16,360),(17,72),(24,6),(25,24),(26,36),(27,24),(28,6)],
[],
[],
[],
[],
[],
[],
[]]
private def vectorRows9_1 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[],
[],
[],
[],
[]]
private def vectorRows2_2 : Array (List (ℕ × ℕ)) := #[
[(0,8),(1,20),(2,16),(3,4),(12,16),(13,32),(14,16),(24,8),(25,16),(26,8)],
[],
[(0,5),(1,5),(12,16),(13,9),(24,16),(25,3),(36,4)],
[(0,12),(1,30),(2,18),(3,2),(12,17),(13,31),(14,10),(24,4),(25,4)],
[(0,5),(1,5),(12,16),(13,9),(24,16),(25,3),(36,4)],
[(12,1),(13,1),(24,2),(25,2)],
[(0,10),(1,30),(2,20),(3,2),(12,22),(13,52),(14,26),(24,16),(25,26),(26,8)],
[(1,4),(2,8),(12,6),(13,6),(14,2)],
[],
[(0,10),(1,10),(12,28),(13,18),(24,20),(25,4),(36,2)],
[(12,1),(13,1),(24,2),(25,2)],
[(0,5),(1,12),(2,3),(12,16),(13,28),(14,3),(24,6),(25,7)],
[(0,12),(1,30),(2,18),(3,2),(12,17),(13,31),(14,10),(24,4),(25,4)],
[(0,5),(1,12),(2,3),(12,16),(13,28),(14,3),(24,6),(25,7)],
[(1,4),(2,8),(12,6),(13,6),(14,2)],
[(0,9),(1,27),(2,7),(12,11),(13,29),(14,7),(24,1),(25,1)]]
private def vectorRows3_2 : Array (List (ℕ × ℕ)) := #[
[(0,101),(1,284),(2,271),(3,94),(4,6),(12,161),(13,392),(14,301),(15,70),(24,65),(25,138),(26,81),(27,8),(36,4),(37,8),(38,4)],
[(0,6),(1,4),(12,11),(13,6),(24,3)],
[(0,20),(1,26),(2,3),(12,50),(13,60),(14,6),(24,41),(25,42),(26,3),(36,11),(37,8)],
[(0,46),(1,91),(2,60),(3,14),(12,60),(13,107),(14,63),(15,14),(24,12),(25,14),(26,3)],
[(0,20),(1,26),(2,3),(12,50),(13,60),(14,6),(24,41),(25,42),(26,3),(36,11),(37,8)],
[(0,3),(1,5),(2,2),(12,9),(13,11),(14,3),(24,6),(25,6),(26,1)],
[(0,18),(1,58),(2,45),(12,24),(13,88),(14,54),(24,19),(25,34),(26,15)],
[(1,8),(2,12),(3,2),(12,15),(13,22),(14,10),(15,2),(24,1)],
[(0,6),(1,4),(12,11),(13,6),(24,3)],
[(0,18),(1,22),(2,3),(12,40),(13,48),(14,6),(24,27),(25,30),(26,3),(36,4),(37,4)],
[(0,3),(1,5),(2,2),(12,9),(13,11),(14,3),(24,6),(25,6),(26,1)],
[(0,16),(1,35),(2,14),(12,29),(13,42),(14,10),(24,2),(25,2)],
[(0,46),(1,91),(2,60),(3,14),(12,60),(13,107),(14,63),(15,14),(24,12),(25,14),(26,3)],
[(0,16),(1,35),(2,14),(12,29),(13,42),(14,10),(24,2),(25,2)],
[(1,8),(2,12),(3,2),(12,15),(13,22),(14,10),(15,2),(24,1)],
[(0,6),(1,8),(2,2),(12,10),(13,12),(14,2)]]
private def vectorRows4_2 : Array (List (ℕ × ℕ)) := #[
[(0,206),(1,622),(2,668),(3,294),(4,42),(12,340),(13,960),(14,942),(15,364),(16,42),(24,130),(25,330),(26,270),(27,70),(36,4),(37,8),(38,4)],
[(0,18),(1,28),(2,10),(12,28),(13,40),(14,12),(24,8),(25,8)],
[(0,10),(1,16),(2,6),(12,31),(13,48),(14,17),(24,33),(25,49),(26,16),(36,12),(37,17),(38,5)],
[(0,36),(1,80),(2,56),(3,12),(12,49),(13,103),(14,66),(15,12),(24,13),(25,23),(26,10)],
[(0,10),(1,16),(2,6),(12,31),(13,48),(14,17),(24,33),(25,49),(26,16),(36,12),(37,17),(38,5)],
[(0,4),(1,6),(2,2),(12,9),(13,13),(14,4),(24,5),(25,7),(26,2)],
[(0,4),(1,30),(2,40),(3,12),(12,14),(13,64),(14,58),(15,8),(24,18),(25,36),(26,18)],
[(0,4),(1,10),(2,6),(12,8),(13,14),(14,6),(24,2),(25,2)],
[(0,18),(1,28),(2,10),(12,28),(13,40),(14,12),(24,8),(25,8)],
[(0,4),(1,8),(2,4),(12,10),(13,20),(14,10),(24,8),(25,16),(26,8),(36,2),(37,4),(38,2)],
[(0,4),(1,6),(2,2),(12,9),(13,13),(14,4),(24,5),(25,7),(26,2)],
[(0,15),(1,29),(2,16),(3,2),(12,20),(13,34),(14,14)],
[(0,36),(1,80),(2,56),(3,12),(12,49),(13,103),(14,66),(15,12),(24,13),(25,23),(26,10)],
[(0,15),(1,29),(2,16),(3,2),(12,20),(13,34),(14,14)],
[(0,4),(1,10),(2,6),(12,8),(13,14),(14,6),(24,2),(25,2)],
[(0,4),(1,10),(2,8),(3,2),(12,6),(13,14),(14,10),(15,2)]]
private def vectorRows5_2 : Array (List (ℕ × ℕ)) := #[
[(0,188),(1,624),(2,750),(3,380),(4,66),(12,316),(13,1000),(14,1118),(15,500),(16,66),(24,122),(25,356),(26,346),(27,112),(36,4),(37,12),(38,12),(39,4)],
[(0,13),(1,32),(2,25),(3,6),(12,20),(13,46),(14,32),(15,6),(24,7),(25,14),(26,7)],
[(0,4),(1,8),(2,4),(12,14),(13,28),(14,14),(24,16),(25,32),(26,16),(36,6),(37,12),(38,6)],
[(0,17),(1,54),(2,63),(3,32),(4,6),(12,23),(13,70),(14,77),(15,36),(16,6),(24,6),(25,16),(26,14),(27,4)],
[(0,4),(1,8),(2,4),(12,14),(13,28),(14,14),(24,16),(25,32),(26,16),(36,6),(37,12),(38,6)],
[(0,2),(1,4),(2,2),(12,4),(13,8),(14,4),(24,2),(25,4),(26,2)],
[(0,4),(1,24),(2,34),(3,12),(12,16),(13,58),(14,62),(15,20),(24,10),(25,28),(26,26),(27,8)],
[(0,1),(1,4),(2,5),(3,2),(12,4),(13,10),(14,8),(15,2),(24,1),(25,2),(26,1)],
[(0,13),(1,32),(2,25),(3,6),(12,20),(13,46),(14,32),(15,6),(24,7),(25,14),(26,7)],
[],
[(0,2),(1,4),(2,2),(12,4),(13,8),(14,4),(24,2),(25,4),(26,2)],
[(0,8),(1,20),(2,14),(3,2),(12,10),(13,23),(14,15),(15,2)],
[(0,17),(1,54),(2,63),(3,32),(4,6),(12,23),(13,70),(14,77),(15,36),(16,6),(24,6),(25,16),(26,14),(27,4)],
[(0,8),(1,20),(2,14),(3,2),(12,10),(13,23),(14,15),(15,2)],
[(0,1),(1,4),(2,5),(3,2),(12,4),(13,10),(14,8),(15,2),(24,1),(25,2),(26,1)],
[]]
private def vectorRows6_2 : Array (List (ℕ × ℕ)) := #[
[(0,106),(1,438),(2,702),(3,538),(4,192),(5,24),(12,170),(13,678),(14,1038),(15,746),(16,240),(17,24),(24,64),(25,240),(26,336),(27,208),(28,48)],
[(0,2),(1,6),(2,6),(3,2),(12,4),(13,12),(14,12),(15,4),(24,2),(25,6),(26,6),(27,2)],
[(0,2),(1,6),(2,6),(3,2),(12,6),(13,18),(14,18),(15,6),(24,6),(25,18),(26,18),(27,6),(36,2),(37,6),(38,6),(39,2)],
[],
[(0,2),(1,6),(2,6),(3,2),(12,6),(13,18),(14,18),(15,6),(24,6),(25,18),(26,18),(27,6),(36,2),(37,6),(38,6),(39,2)],
[],
[(1,4),(2,10),(3,6),(12,2),(13,12),(14,18),(15,8),(24,2),(25,6),(26,6),(27,2)],
[],
[(0,2),(1,6),(2,6),(3,2),(12,4),(13,12),(14,12),(15,4),(24,2),(25,6),(26,6),(27,2)],
[],
[],
[(0,2),(1,8),(2,10),(3,4),(12,3),(13,10),(14,11),(15,4)],
[],
[(0,2),(1,8),(2,10),(3,4),(12,3),(13,10),(14,11),(15,4)],
[],
[]]
private def vectorRows7_2 : Array (List (ℕ × ℕ)) := #[
[(0,6),(1,24),(2,36),(3,24),(4,6),(12,12),(13,48),(14,72),(15,48),(16,12),(24,6),(25,24),(26,36),(27,24),(28,6)],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[]]
private def vectorRows8_2 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[]]
private def vectorRows3_3 : Array (List (ℕ × ℕ)) := #[
[(0,103),(1,288),(2,279),(3,106),(4,12),(12,208),(13,540),(14,468),(15,148),(16,12),(24,127),(25,296),(26,211),(27,42),(36,22),(37,44),(38,22)],
[],
[(0,15),(1,20),(2,5),(12,49),(13,64),(14,15),(24,57),(25,72),(26,15),(36,27),(37,32),(38,5),(48,4),(49,4)],
[(0,14),(1,30),(2,18),(3,2),(12,28),(13,60),(14,36),(15,4),(24,14),(25,30),(26,18),(27,2)],
[(0,10),(1,12),(2,2),(12,34),(13,40),(14,6),(24,42),(25,48),(26,6),(36,22),(37,24),(38,2),(48,4),(49,4)],
[(0,3),(1,6),(2,3),(12,6),(13,12),(14,6),(24,3),(25,6),(26,3)],
[(0,42),(1,89),(2,53),(12,91),(13,189),(14,97),(24,59),(25,106),(26,49),(36,5),(37,10),(38,5)],
[(0,12),(1,21),(2,9),(12,18),(13,25),(14,8),(24,6),(25,6),(26,1)],
[(0,15),(1,20),(2,5),(12,49),(13,64),(14,15),(24,57),(25,72),(26,15),(36,27),(37,32),(38,5),(48,4),(49,4)],
[(0,1),(1,2),(2,1),(12,2),(13,4),(14,2),(24,1),(25,2),(26,1)],
[],
[(0,2),(1,3),(2,1),(12,7),(13,9),(14,2),(24,5),(25,6),(26,1)],
[(0,42),(1,89),(2,53),(12,91),(13,189),(14,97),(24,59),(25,106),(26,49),(36,5),(37,10),(38,5)],
[(0,6),(1,10),(2,4),(12,11),(13,12),(14,2),(24,5),(25,4)],
[(1,4),(2,4),(13,6),(14,4),(24,2),(25,4),(26,2)],
[(1,2),(2,2),(12,2),(13,6),(14,4),(24,2),(25,4),(26,2)],
[],
[(0,2),(1,4),(2,2),(12,6),(13,12),(14,6),(24,6),(25,12),(26,6),(36,2),(37,4),(38,2)],
[(0,1),(1,2),(2,1),(12,2),(13,4),(14,2),(24,1),(25,2),(26,1)],
[(0,22),(1,39),(2,18),(12,40),(13,65),(14,28),(24,18),(25,26),(26,10)],
[(0,3),(1,6),(2,3),(12,6),(13,12),(14,6),(24,3),(25,6),(26,3)],
[],
[(0,6),(1,10),(2,4),(12,11),(13,12),(14,2),(24,5),(25,4)],
[(0,7),(1,7),(12,6),(13,7)],
[(0,14),(1,30),(2,18),(3,2),(12,28),(13,60),(14,36),(15,4),(24,14),(25,30),(26,18),(27,2)],
[(0,22),(1,39),(2,18),(12,40),(13,65),(14,28),(24,18),(25,26),(26,10)],
[(0,2),(1,3),(2,1),(12,7),(13,9),(14,2),(24,5),(25,6),(26,1)],
[(0,8),(1,10),(2,2),(12,8),(13,8)],
[(0,12),(1,21),(2,9),(12,18),(13,25),(14,8),(24,6),(25,6),(26,1)],
[(0,7),(1,7),(12,6),(13,7)],
[(1,2),(2,2),(12,2),(13,6),(14,4),(24,2),(25,4),(26,2)],
[]]
private def vectorRows4_3 : Array (List (ℕ × ℕ)) := #[
[(0,78),(1,240),(2,252),(3,96),(4,6),(12,184),(13,564),(14,588),(15,220),(16,12),(24,126),(25,384),(26,396),(27,144),(28,6),(36,20),(37,60),(38,60),(39,20)],
[],
[(0,2),(1,4),(2,2),(12,8),(13,16),(14,8),(24,12),(25,24),(26,12),(36,8),(37,16),(38,8),(48,2),(49,4),(50,2)],
[(0,4),(1,12),(2,12),(3,4),(12,8),(13,24),(14,24),(15,8),(24,4),(25,12),(26,12),(27,4)],
[(0,2),(1,4),(2,2),(12,8),(13,16),(14,8),(24,12),(25,24),(26,12),(36,8),(37,16),(38,8),(48,2),(49,4),(50,2)],
[],
[(0,25),(1,65),(2,57),(3,16),(12,53),(13,131),(14,98),(15,20),(24,33),(25,66),(26,37),(27,4)],
[(0,5),(1,8),(2,3),(12,9),(13,14),(14,5),(24,4),(25,6),(26,2)],
[(0,2),(1,4),(2,2),(12,8),(13,16),(14,8),(24,12),(25,24),(26,12),(36,8),(37,16),(38,8),(48,2),(49,4),(50,2)],
[],
[],
[(0,2),(1,4),(2,2),(12,4),(13,8),(14,4),(24,2),(25,4),(26,2)],
[(0,25),(1,65),(2,57),(3,16),(12,53),(13,131),(14,98),(15,20),(24,33),(25,66),(26,37),(27,4)],
[(0,5),(1,8),(2,3),(12,9),(13,14),(14,5),(24,4),(25,6),(26,2)],
[(1,4),(2,8),(3,4),(13,6),(14,10),(15,4),(24,2),(25,6),(26,6),(27,2)],
[],
[],
[],
[],
[(0,13),(1,29),(2,20),(3,4),(12,25),(13,49),(14,28),(15,4),(24,12),(25,20),(26,8)],
[],
[],
[(0,5),(1,8),(2,3),(12,9),(13,14),(14,5),(24,4),(25,6),(26,2)],
[(0,3),(1,6),(2,3),(12,2),(13,5),(14,3)],
[(0,4),(1,12),(2,12),(3,4),(12,8),(13,24),(14,24),(15,8),(24,4),(25,12),(26,12),(27,4)],
[(0,13),(1,29),(2,20),(3,4),(12,25),(13,49),(14,28),(15,4),(24,12),(25,20),(26,8)],
[(0,2),(1,4),(2,2),(12,4),(13,8),(14,4),(24,2),(25,4),(26,2)],
[(0,4),(1,10),(2,8),(3,2),(12,4),(13,8),(14,4)],
[(0,5),(1,8),(2,3),(12,9),(13,14),(14,5),(24,4),(25,6),(26,2)],
[(0,3),(1,6),(2,3),(12,2),(13,5),(14,3)],
[],
[]]
private def vectorRows5_3 : Array (List (ℕ × ℕ)) := #[
[(0,30),(1,120),(2,180),(3,120),(4,30),(12,60),(13,240),(14,360),(15,240),(16,60),(24,30),(25,120),(26,180),(27,120),(28,30)],
[],
[],
[],
[],
[],
[(0,9),(1,29),(2,31),(3,10),(12,24),(13,71),(14,67),(15,20),(24,16),(25,42),(26,36),(27,10)],
[(0,2),(1,4),(2,2),(12,3),(13,6),(14,3),(24,1),(25,2),(26,1)],
[],
[],
[],
[],
[(0,9),(1,29),(2,31),(3,10),(12,24),(13,71),(14,67),(15,20),(24,16),(25,42),(26,36),(27,10)],
[(0,2),(1,4),(2,2),(12,3),(13,6),(14,3),(24,1),(25,2),(26,1)],
[],
[],
[],
[],
[],
[(0,4),(1,11),(2,9),(3,2),(12,10),(13,25),(14,19),(15,4),(24,6),(25,14),(26,10),(27,2)],
[],
[],
[(0,2),(1,4),(2,2),(12,3),(13,6),(14,3),(24,1),(25,2),(26,1)],
[],
[],
[(0,4),(1,11),(2,9),(3,2),(12,10),(13,25),(14,19),(15,4),(24,6),(25,14),(26,10),(27,2)],
[],
[],
[(0,2),(1,4),(2,2),(12,3),(13,6),(14,3),(24,1),(25,2),(26,1)],
[],
[],
[]]
private def vectorRows6_3 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[],
[],
[],
[(0,2),(1,7),(2,9),(3,4),(12,5),(13,18),(14,21),(15,8),(24,4),(25,12),(26,12),(27,4)],
[],
[],
[],
[],
[],
[(0,2),(1,7),(2,9),(3,4),(12,5),(13,18),(14,21),(15,8),(24,4),(25,12),(26,12),(27,4)],
[],
[],
[],
[],
[],
[],
[(0,1),(1,4),(2,5),(3,2),(12,3),(13,10),(14,11),(15,4),(24,2),(25,6),(26,6),(27,2)],
[],
[],
[],
[],
[],
[(0,1),(1,4),(2,5),(3,2),(12,3),(13,10),(14,11),(15,4),(24,2),(25,6),(26,6),(27,2)],
[],
[],
[],
[],
[],
[]]
private def vectorRows7_3 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[]]
private def vectorRows4_4 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[],
[],
[],
[(0,15),(1,42),(2,40),(3,12),(12,45),(13,124),(14,104),(15,24),(24,48),(25,118),(26,82),(27,12),(36,18),(37,36),(38,18)],
[(0,4),(1,6),(2,2),(12,11),(13,16),(14,5),(24,10),(25,14),(26,4),(36,3),(37,4),(38,1)],
[],
[],
[],
[],
[(0,10),(1,32),(2,34),(3,12),(12,24),(13,72),(14,72),(15,24),(24,14),(25,40),(26,38),(27,12)],
[(0,1),(1,2),(2,1),(12,3),(13,6),(14,3),(24,3),(25,6),(26,3),(36,1),(37,2),(38,1)],
[(0,3),(1,9),(2,10),(3,4),(12,4),(13,14),(14,16),(15,6),(24,2),(25,6),(26,6),(27,2)],
[],
[],
[],
[],
[(0,1),(1,2),(2,1),(12,3),(13,6),(14,3),(24,3),(25,6),(26,3),(36,1),(37,2),(38,1)],
[],
[],
[],
[],
[(0,15),(1,42),(2,40),(3,12),(12,45),(13,124),(14,104),(15,24),(24,48),(25,118),(26,82),(27,12),(36,18),(37,36),(38,18)],
[(0,4),(1,6),(2,2),(12,11),(13,16),(14,5),(24,10),(25,14),(26,4),(36,3),(37,4),(38,1)],
[],
[],
[(0,3),(1,9),(2,10),(3,4),(12,4),(13,14),(14,16),(15,6),(24,2),(25,6),(26,6),(27,2)],
[],
[],
[],
[],
[],
[],
[(0,3),(1,8),(2,7),(3,2),(12,6),(13,16),(14,14),(15,4),(24,3),(25,8),(26,7),(27,2)],
[],
[],
[(0,4),(1,6),(2,2),(12,11),(13,16),(14,5),(24,10),(25,14),(26,4),(36,3),(37,4),(38,1)],
[(0,2),(1,3),(2,1),(12,2),(13,3),(14,1)],
[],
[],
[],
[],
[(0,1),(1,2),(2,1),(12,3),(13,6),(14,3),(24,3),(25,6),(26,3),(36,1),(37,2),(38,1)],
[],
[],
[],
[],
[(0,3),(1,8),(2,7),(3,2),(12,6),(13,16),(14,14),(15,4),(24,3),(25,8),(26,7),(27,2)],
[(0,1),(1,2),(2,1),(12,3),(13,6),(14,3),(24,3),(25,6),(26,3),(36,1),(37,2),(38,1)],
[(0,2),(1,8),(2,10),(3,4),(12,2),(13,8),(14,10),(15,4)],
[],
[],
[],
[],
[(0,4),(1,6),(2,2),(12,11),(13,16),(14,5),(24,10),(25,14),(26,4),(36,3),(37,4),(38,1)],
[(0,2),(1,3),(2,1),(12,2),(13,3),(14,1)],
[],
[],
[],
[],
[],
[]]
private def vectorRows5_4 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[],
[],
[],
[(0,5),(1,18),(2,22),(3,8),(12,19),(13,64),(14,70),(15,24),(24,24),(25,74),(26,74),(27,24),(36,10),(37,28),(38,26),(39,8)],
[(0,2),(1,4),(2,2),(12,5),(13,10),(14,5),(24,4),(25,8),(26,4),(36,1),(37,2),(38,1)],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[(0,5),(1,18),(2,22),(3,8),(12,19),(13,64),(14,70),(15,24),(24,24),(25,74),(26,74),(27,24),(36,10),(37,28),(38,26),(39,8)],
[(0,2),(1,4),(2,2),(12,5),(13,10),(14,5),(24,4),(25,8),(26,4),(36,1),(37,2),(38,1)],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[(0,2),(1,4),(2,2),(12,5),(13,10),(14,5),(24,4),(25,8),(26,4),(36,1),(37,2),(38,1)],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[(0,2),(1,4),(2,2),(12,5),(13,10),(14,5),(24,4),(25,8),(26,4),(36,1),(37,2),(38,1)],
[],
[],
[],
[],
[],
[],
[]]
private def vectorRows6_4 : Array (List (ℕ × ℕ)) := #[
[],
[],
[],
[],
[],
[],
[(0,1),(1,3),(2,4),(3,2),(12,3),(13,11),(14,14),(15,6),(24,4),(25,14),(26,16),(27,6),(36,2),(37,6),(38,6),(39,2)],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[(0,1),(1,3),(2,4),(3,2),(12,3),(13,11),(14,14),(15,6),(24,4),(25,14),(26,16),(27,6),(36,2),(37,6),(38,6),(39,2)],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[],
[]]
def vectorRef (r c top : ℕ) : ℕ := encodeVectorRef ((match r,c with
  | 0,0 => vectorRows0_0
  | 1,0 => vectorRows1_0
  | 2,0 => vectorRows2_0
  | 3,0 => vectorRows3_0
  | 4,0 => vectorRows4_0
  | 5,0 => vectorRows5_0
  | 6,0 => vectorRows6_0
  | 7,0 => vectorRows7_0
  | 8,0 => vectorRows8_0
  | 9,0 => vectorRows9_0
  | 10,0 => vectorRows10_0
  | 1,1 => vectorRows1_1
  | 2,1 => vectorRows2_1
  | 3,1 => vectorRows3_1
  | 4,1 => vectorRows4_1
  | 5,1 => vectorRows5_1
  | 6,1 => vectorRows6_1
  | 7,1 => vectorRows7_1
  | 8,1 => vectorRows8_1
  | 9,1 => vectorRows9_1
  | 2,2 => vectorRows2_2
  | 3,2 => vectorRows3_2
  | 4,2 => vectorRows4_2
  | 5,2 => vectorRows5_2
  | 6,2 => vectorRows6_2
  | 7,2 => vectorRows7_2
  | 8,2 => vectorRows8_2
  | 3,3 => vectorRows3_3
  | 4,3 => vectorRows4_3
  | 5,3 => vectorRows5_3
  | 6,3 => vectorRows6_3
  | 7,3 => vectorRows7_3
  | 4,4 => vectorRows4_4
  | 5,4 => vectorRows5_4
  | 6,4 => vectorRows6_4
  | _,_ => #[])[top]?.getD [])

theorem vectorRef_sum (r c : ℕ) (hcr : c≤r) (hs : r+c≤10) (hc : c<5) :
    (∑ top : Fin (rowLimit c), vectorRef r c top) = vectorBins r c := by
  have hr : r≤10 := by omega
  interval_cases c <;> interval_cases r <;> first | omega | decide +kernel
end ArrayRank

namespace ArrayRank
open Finset

theorem patternCount_eq_bins_vector_aux
    (scalar : ∀ (r c g top : ℕ), c ≤ 4 → g < 2^(c+1) → top < rowLimit c →
      scalarFirst (numericalVector c (rowTruthLookup c) (exactScore c)) r c g top = fastFirst r c g top)
    (cert : ∀ (r c : ℕ), c≤r → r+c≤10 → c<5 → ∀ x : Fin (rowLimit c),
      vectorFirst (numericalVector c (rowTruthLookup c) (exactScore c)) r c x = vectorRef r c x) (n : ℕ) :
    patternCount n = ∑ r : Fin 11, ∑ c : Fin 11, ∑ b : Fin 12, ∑ d : Fin 12,
      rankBin r c b d * (embedWeight n (r.val+2) b * embedWeight n (c.val+2) d) := by
  apply patternCount_eq_bins_of_lower _ n
  intro r c b d hcr hsum hc
  apply histogram_eq_bin_of_vector r c b d hsum
  rw [← vectorRef_sum r c hcr hsum hc,vectorValue]
  simp only [fastColumn,sumNatList_range,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← cert r c hcr hsum hc x]
  rw [vectorFirst_eq_weighted _ _ _ _ (exactScore_eq c)]
  apply sum_congr rfl
  intro g _
  rw [scalar r c g x (by omega) g.isLt x.isLt]

end ArrayRank

namespace ArrayRank

private theorem bounds_table : ∀ c : Fin 5, ∀ u x : Fin (rowLimit c),
    let v := u.val ||| x.val
    let a := fastPop (c.val+1) x
    let b := fastPop (c.val+1) (x.val/2)
    v < rowLimit c ∧ (v &&& innerMask c = innerMask c → vacancies c v=0) ∧
    vacancies c u ≤ vacancies c v + a ∧ vacancies c u ≤ vacancies c v + b ∧
    (x.val≠0 → 1+vacancies c u ≤ vacancies c v + a+b) := by
  intro c
  fin_cases c <;> decide +kernel

private theorem list_zero {xs : List ℕ} {f : ℕ → ℕ} (h : ∀ x∈xs,f x=0) :
    sumNatList xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumNatList xs f = 0
    rw [h x (by simp),ih (fun y hy => h y (by simp [hy]))]

private theorem list_congr {xs : List ℕ} {f h : ℕ → ℕ} (hh : ∀ x∈xs, f x=h x) :
    sumNatList xs f = sumNatList xs h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumNatList xs f = h x + sumNatList xs h
    rw [hh x (by simp),ih (fun y hy => hh y (by simp [hy]))]

private theorem mid_mask {c x l r : ℕ} (h : x∈masksWith c l r false) :
    x<rowLimit c ∧ x≠0 ∧ fastPop (c+1) x ≤ l ∧ fastPop (c+1) (x/2) ≤ r := by
  simpa [masksWith,rowLimit,and_assoc] using h

private theorem last_mask {c x l r : ℕ} (h : x∈masksWith c l r true) :
    x<rowLimit c ∧ fastPop (c+1) x = l ∧ fastPop (c+1) (x/2) = r := by
  simpa [masksWith,rowLimit,and_assoc] using h

theorem failed_room_zero {c : ℕ} (hc : c≤4) (g tl tr k curr one off used l r : ℕ)
    (hu : used<rowLimit c) (bad : ¬room c used k l r tl tr) :
    fastWalk c g tl tr k curr one off used l r=0 := by
  induction k generalizing curr one off used l r with
  | zero =>
    rw [fastWalk]
    split
    · rfl
    · apply list_zero
      intro x hx
      obtain ⟨hx,hl,hr⟩ := last_mask hx
      split
      · rfl
      · rename_i e
        have full : (used ||| x) &&& innerMask c=innerMask c := by simpa using e
        obtain ⟨_,hv,ha,hb,_⟩ := bounds_table ⟨c,by omega⟩ ⟨used,hu⟩ ⟨x,hx⟩
        have z := hv full
        dsimp only at z ha hb
        exfalso
        apply bad
        unfold room
        omega
  | succ k ih =>
    rw [fastWalk]
    split
    · rfl
    · apply list_zero
      intro x hx
      obtain ⟨hx,hx0,al,br⟩ := mid_mask hx
      obtain ⟨hv,_,ha,hb,hab⟩ := bounds_table ⟨c,by omega⟩ ⟨used,hu⟩ ⟨x,hx⟩
      have hsum := hab hx0
      dsimp only at hv ha hb hsum
      have bad' : ¬room c (used|||x) k (l-fastPop (c+1) x) (r-fastPop (c+1) (x/2)) tl tr := by
        intro ok
        apply bad
        unfold room at ok ⊢
        omega
      simp [ih _ _ _ _ _ _ hv bad']

private theorem pruned_walk_eq {c : ℕ} (hc : c≤4) (g tl tr k curr one off used l r : ℕ) (hu : used<rowLimit c) :
    prunedWalk (exactContext c g) c tl tr k curr one off used l r = fastWalk c g tl tr k curr one off used l r := by
  induction k generalizing curr one off used l r with
  | zero => rfl
  | succ k ih =>
    by_cases hbudget : l+r<k+1
    · simp [prunedWalk,fastWalk,hbudget]
    by_cases ok : room c used (k+1) l r tl tr
    · simp only [prunedWalk,fastWalk,hbudget,ok,not_true_eq_false,or_self,if_false,exactContext]
      apply list_congr
      intro x hx
      have hrow := (mid_mask hx).1
      have hu' := (bounds_table ⟨c,by omega⟩ ⟨used,hu⟩ ⟨x,hrow⟩).1
      have step (one off l r : ℕ) :
          prunedWalk (exactContext c g) c tl tr k x one off (used|||x) l r =
          fastWalk c g tl tr k x one off (used|||x) l r := ih x one off (used|||x) l r hu'
      unfold exactContext at step
      simp only [step]
    · rw [failed_room_zero hc g tl tr (k+1) curr one off used l r hu ok]
      simp [prunedWalk,ok]

theorem prunedFirst_correct {r c g x : ℕ} (hc : c≤4) (hg : g<2^(c+1)) (hx : x<rowLimit c) :
    prunedFirst (numericalContext c g) r c x = tableFirst (numericalContext c g) r c x := by
  rw [cache_correct hc hg, tableFirst_exact]
  have e := pruned_walk_eq hc g (fastPop (c+1) x) (fastPop (c+1) (x/2))
    r x (oneNeeds c g x) (zeroNeeds c g x) x (5-fastPop (c+1) x) (5-fastPop (c+1) (x/2)) hx
  unfold exactContext at e
  simp only [prunedFirst,fastFirst,exactContext,e]
  rfl

end ArrayRank

namespace ArrayRank

private def scalarContext (c : ℕ) (f : ℕ → ℕ → ℕ) (sc : ℕ → ℕ) : VectorContext where
  rows := masksWith c
  left := fastPop (c+1)
  right := fun x => fastPop (c+1) (x/2)
  word := f
  score := sc

private theorem scalar_context {c : ℕ} (hc : c≤4) (f : ℕ → ℕ → ℕ) (sc : ℕ → ℕ) :
    numericalVector c f sc = scalarContext c f sc := by
  unfold numericalVector
  rw [cache_correct hc (by positivity : 0 < 2^(c+1))]
  rfl

private theorem scalar_list {xs : List ℕ} {f h : ℕ → ℕ} (hh : ∀ x∈xs, f x=h x) :
    sumNatList xs f = sumNatList xs h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumNatList xs f = h x + sumNatList xs h
    rw [hh x (by simp),ih (fun y hy => hh y (by simp [hy]))]

private theorem scalar_row_bound {c x l r : ℕ} {last : Bool} (h : x ∈ masksWith c l r last) :
    x < rowLimit c := by
  unfold masksWith at h
  exact List.mem_range.mp (List.mem_filter.mp h).1

private theorem word_mask {c z : ℕ} (hz : z < rowLimit c) : z &&& rowMask c = z := by
  simpa [rowMask,rowLimit,Nat.and_two_pow_sub_one_eq_mod] using Nat.mod_eq_of_lt hz

private theorem scalar_eq_pruned {c g : ℕ} (hg : g < 2^(c+1)) (f : ℕ → ℕ → ℕ)
    (hf : ∀ x req, x<rowLimit c → req<rowLimit c → f x req=wordRow c x req) (sc : ℕ → ℕ)
    (tl tr k curr used l r : ℕ) (prev : Option ℕ) (hc : curr < rowLimit c) :
    wordScalar (scalarContext c f sc) c g tl tr k curr (vertMiss c curr prev) used l r =
      prunedWalk (exactContext c g) c tl tr k curr (resOne c g curr prev) (resOff c g curr prev) used l r := by
  have closed (curr : ℕ) (prev : Option ℕ) (hc : curr < rowLimit c) (x : ℕ) (hx : x < rowLimit c) :
      (f curr (vertMiss c curr prev &&& (curr ^^^ x))).testBit g = true ↔
      (resOne c g curr prev &&& x = resOne c g curr prev) ∧ (resOff c g curr prev &&& x = 0) := by
    rw [hf _ _ hc (lt_of_le_of_lt Nat.and_le_right (Nat.xor_lt_two_pow hc hx))]
    exact (wordGood_eq hg hc prev (some x)).trans (good_some _ _ _ _ _ hc)
  have opened (curr : ℕ) (prev : Option ℕ) (hc : curr < rowLimit c) : (f curr (vertMiss c curr prev &&& curr)).testBit g = true ↔ resOne c g curr prev = 0 := by
    rw [hf _ _ hc (lt_of_le_of_lt Nat.and_le_right hc)]
    have e := (wordGood_eq hg hc prev (some 0)).trans (good_some _ _ _ _ _ hc)
    simp only [vertMiss,Nat.xor_zero,Nat.and_zero,and_true] at e
    exact e.trans eq_comm
  induction k generalizing curr used l r prev with
  | zero =>
    simp only [wordScalar,prunedWalk,scalarContext,exactContext]
    split
    · rfl
    · apply scalar_list
      intro x hmem
      have hx := scalar_row_bound hmem
      have hdiff : curr ^^^ x < rowLimit c := Nat.xor_lt_two_pow hc hx
      have cb := (wordGood_eq hg hx (some curr) none).trans (good_bottom _ _ _ _ hx)
      have ob := (wordGood_eq hg hx (some 0) none).trans (good_bottom_gap _ _ _ hx)
      simp only [vertMiss, Nat.xor_zero, Nat.xor_comm x curr,word_mask hdiff,word_mask hx] at cb ob
      split
      · rfl
      · simp only [hf x _ hx hdiff,hf x x hx hx,Bool.and_eq_true,closed curr prev hc x hx,opened curr prev hc,cb,ob,beq_iff_eq,
          and_assoc]
  | succ k ih =>
    simp only [wordScalar,prunedWalk,scalarContext,exactContext]
    split
    · rfl
    · apply scalar_list
      intro x hmem
      have hx := scalar_row_bound hmem
      have e0 := ih x (used ||| x) (l-fastPop (c+1) x) (r-fastPop (c+1) (x/2)) (some curr) hx
      have e1 := ih x (used ||| x) (l-fastPop (c+1) x) (r-fastPop (c+1) (x/2)) (some 0) hx
      have ez := res_gap c g x hx
      simp only [vertMiss,Nat.xor_zero,ez.1,ez.2] at e1
      simp only [vertMiss,Nat.xor_comm x curr,resOne,resOff,Option.getD_some] at e0
      simp only [Bool.and_eq_true,beq_iff_eq,closed curr prev hc x hx,opened curr prev hc]
      simp only [scalarContext,exactContext] at e0 e1
      rw [e0,e1]

theorem wordScalar_first_eq {r c g top : ℕ} (hc : c≤4) (hg : g<2^(c+1)) (ht : top < rowLimit c)
    (f : ℕ→ℕ→ℕ) (hf : ∀ x req, x<rowLimit c → req<rowLimit c → f x req=wordRow c x req) (sc : ℕ → ℕ) :
    scalarFirst (numericalVector c f sc) r c g top = fastFirst r c g top := by
  rw [scalar_context hc]
  have hz := res_initial c g top ht
  have e := scalar_eq_pruned hg f hf sc (fastPop (c+1) top) (fastPop (c+1) (top/2))
    r top top (5-fastPop (c+1) top) (5-fastPop (c+1) (top/2)) none ht
  have ep := prunedFirst_correct (r:=r) hc hg ht
  rw [cache_correct hc hg,tableFirst_exact] at ep
  rw [← ep]
  simp only [scalarFirst,prunedFirst,scalarContext,exactContext,Bool.and_eq_true]
  simp only [vertMiss,hz.1,hz.2,scalarContext,exactContext] at e
  by_cases hl : fastPop (c+1) top ≤ 5 <;> by_cases hr : fastPop (c+1) (top/2) ≤ 5 <;> simp [e,hl,hr]

end ArrayRank

/- Check the finite count for each admissible pair of dimensions and each first row in the kernel. -/

namespace ArrayRank

set_option maxRecDepth 100000 in
set_option maxHeartbeats 300000000 in
theorem certified_vector_first (r c : ℕ) (hcr : c≤r) (hs : r+c≤10) (hc : c<5) (x : Fin (rowLimit c)) :
    vectorFirst (numericalVector c (rowTruthLookup c) (exactScore c)) r c x = vectorRef r c x := by
  have hr : r≤10 := by omega
  interval_cases c <;> interval_cases r <;> first | omega | (fin_cases x <;> decide +kernel)

end ArrayRank

namespace ArrayRank
open Finset

theorem patternCount_eq_bins_vector (n : ℕ) :
    patternCount n = ∑ r : Fin 11, ∑ c : Fin 11, ∑ b : Fin 12, ∑ d : Fin 12,
      rankBin r c b d * (embedWeight n (r.val+2) b * embedWeight n (c.val+2) d) := by
  apply patternCount_eq_bins_vector_aux _ certified_vector_first n
  intro r c g top hc hg ht
  exact wordScalar_first_eq hc hg ht _ (fun a q ha hq => rowTruth_correct c a q hc ha hq) _

end ArrayRank

theorem OMA.solution : type_of% @OMA.S_oeis_a146125.main := by
  exact ArrayRank.endpoint fun n hn => by
    rw [ArrayRank.a_eq_patternCount n hn]
    exact ArrayRank.patternCount_formula_of_bins n hn (ArrayRank.patternCount_eq_bins_vector n)
