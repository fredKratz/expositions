import OMAStatements.S_arxiv_2303_10486

-- We use two alternating differentials. Both act on functions on finite subsets.
-- The identity for takeOut provides the contraction in both directions.
noncomputable section
open Finset
namespace LexCore

variable {A R : Type} [LinearOrder A] [CommRing R]

def sg (s : Finset A) (i : A) : R := (-1:R) ^ (s.filter (· < i)).card

lemma sg_sq (s : Finset A) (i : A) : sg s i * sg s i = (1:R) := by
  unfold sg
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

lemma sg_erase (s : Finset A) (i : A) {j : A} (hj : j ∈ s) :
    sg s i = (if j < i then (-1:R) else 1) * sg (s.erase j) i := by
  unfold sg
  rw [filter_erase]
  split
  next h =>
    rw [← card_erase_add_one (mem_filter.mpr ⟨hj, h⟩), pow_succ', mul_comm]
  next h =>
    rw [erase_eq_of_notMem (by simp [h]), one_mul]

lemma sg_pair (s : Finset A) {i j : A} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    sg s i * sg (s.erase i) j = -(sg s j * sg (s.erase j) i : R) := by
  rw [sg_erase s i hj, sg_erase s j hi]
  rcases lt_or_gt_of_ne hne with h|h
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]
    ring
  · rw [if_pos h, if_neg (not_lt.mpr h.le)]
    ring

def extMul (a : A → R) (f : Finset A → R) (s : Finset A) : R :=
  ∑ i ∈ s, sg s i * a i * f (s.erase i)

lemma extMul_sq (a : A → R) (f : Finset A → R) (s : Finset A) :
    extMul a (extMul a f) s = 0 := by
  unfold extMul
  simp only [mul_sum]
  rw [sum_sigma' s (fun i => s.erase i)]
  refine sum_involution (fun p _ => ⟨p.2,p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_erase] at h
    dsimp
    rw [show (s.erase j).erase i = (s.erase i).erase j from erase_right_comm]
    have hp := sg_pair (R:=R) s h.1 h.2.2 (Ne.symm h.2.1)
    linear_combination (a i * a j * f ((s.erase i).erase j)) * hp
  · rintro ⟨i,j⟩ h _
    simp only [mem_sigma, mem_erase] at h
    exact fun e => h.2.1 (congrArg Sigma.fst e)
  · rintro ⟨i,j⟩ h
    simp only [mem_sigma, mem_erase] at *
    exact ⟨h.2.2, Ne.symm h.2.1, h.1⟩
  · intros
    rfl

def takeOut (i : A) (f : Finset A → R) (s : Finset A) : R :=
  if i ∈ s then 0 else sg (insert i s) i * f (insert i s)

lemma extMul_takeOut (a : A → R) (i : A) (f : Finset A → R) (s : Finset A) :
    extMul a (takeOut i f) s + takeOut i (extMul a f) s = a i * f s := by
  unfold extMul
  by_cases hi : i ∈ s
  · rw [takeOut, if_pos hi, add_zero, sum_eq_single_of_mem i hi]
    · rw [takeOut, if_neg (notMem_erase i s), insert_erase hi]
      linear_combination (a i * f s) * sg_sq (R:=R) s i
    · intro j _ hj
      rw [takeOut, if_pos (mem_erase.mpr ⟨Ne.symm hj,hi⟩), mul_zero]
  · rw [takeOut, if_neg hi, sum_insert hi, erase_insert hi, mul_add, ← add_assoc,
      add_right_comm, mul_sum, ← sum_add_distrib]
    have hz : (∑ j ∈ s, (sg s j * a j * takeOut i f (s.erase j) +
        sg (insert i s) i * (sg (insert i s) j * a j * f ((insert i s).erase j)))) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hne : i ≠ j := by rintro rfl; contradiction
      have hp := sg_pair (R:=R) (insert i s) (mem_insert_self i s)
        (mem_insert_of_mem hj) hne
      rw [erase_insert hi, erase_insert_of_ne hne] at hp
      rw [takeOut, if_neg (fun h => hi (mem_of_mem_erase h)), erase_insert_of_ne hne]
      linear_combination (sg (insert i (s.erase j)) i * a j * f (insert i (s.erase j)) *
        sg (insert i s) i) * hp
        - (a j * f (insert i (s.erase j)) * sg s j * sg (insert i (s.erase j)) i) *
          sg_sq (R:=R) (insert i s) i
        - (a j * f (insert i (s.erase j)) * sg (insert i s) i * sg (insert i s) j) *
          sg_sq (R:=R) (insert i (s.erase j)) i
    rw [hz, zero_add]
    linear_combination (a i * f s) * sg_sq (R:=R) (insert i s) i

def diff (f : Finset A → R) := extMul (fun _ => 1) f

lemma diff_apply (f : Finset A → R) (s : Finset A) :
    diff f s = ∑ i ∈ s, sg s i * f (s.erase i) := by simp [diff, extMul]

lemma diff_sq (f : Finset A → R) (s : Finset A) : diff (diff f) s = 0 :=
  extMul_sq _ _ _

lemma diff_sub (f g : Finset A → R) (s : Finset A) :
    diff (f - g) s = diff f s - diff g s := by
  simp only [diff_apply, Pi.sub_apply, mul_sub, sum_sub_distrib]

lemma diff_add (f g : Finset A → R) (s : Finset A) :
    diff (f + g) s = diff f s + diff g s := by
  simp only [diff_apply, Pi.add_apply, mul_add, sum_add_distrib]

end LexCore

-- Solve Dg = f on a growing collection of faces. A new slice is contracted at
-- one vertex. The support check ensures that this produces allowed coefficients.
namespace LexCore
open Finset
variable {A R : Type} [LinearOrder A] [CommRing R]

def Covers (U : Finset A → Prop) (f : Finset A → R) : Prop :=
  ∀ s, f s ≠ 0 → U s

def Filled (U : Finset A → Prop) (f : Finset A → R) (L : Finset A → Prop) : Prop :=
  ∃ g, Covers U g ∧ ∀ s, L s → diff g s = f s

def Down (L : Finset A → Prop) : Prop := ∀ ⦃s t⦄, s ⊆ t → L t → L s

def Up (U : Finset A → Prop) : Prop := ∀ ⦃s t⦄, s ⊆ t → U s → U t

lemma Covers.diff {U : Finset A → Prop} {f : Finset A → R} (hf : Covers U f)
    (hu : Up U) : Covers U (diff f) := by
  intro s hs
  rw [diff_apply] at hs
  by_contra h
  apply hs
  apply sum_eq_zero
  intro i _
  by_cases hz : f (s.erase i) = 0
  · rw [hz, mul_zero]
  exact (h (hu (erase_subset i s) (hf _ hz))).elim

lemma Filled.mono {U L M : Finset A → Prop} {f : Finset A → R} (h : Filled U f L)
    (hl : ∀ s, M s → L s) : Filled U f M := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨g,hg,fun s hs => he s (hl s hs)⟩

lemma fill_step {U L M : Finset A → Prop} {f : Finset A → R} (hu : Up U)
    (hf : Covers U f) (hc : ∀ s, M s → diff f s = 0) (hm : Down M)
    (i : A) (hi : ∀ s, M s → M (insert i s))
    (hgood : ∀ s, M s → ¬L s → U s → U (s.erase i))
    (hl : Filled U f L) : Filled U f M := by
  classical
  obtain ⟨g,hg,he⟩ := hl
  let e := f - diff g
  let k := fun s => if M s then takeOut i e s else 0
  have hk : Covers U k := by
    intro s hs
    by_cases h : M s
    · simp only [k,h,if_true,takeOut] at hs
      split at hs
      next => contradiction
      next hn =>
        have hne := right_ne_zero_of_mul hs
        have hl' : ¬L (insert i s) := by
          intro hL
          apply hne
          simp [e, he _ hL]
        have hu' : U (insert i s) := by
          by_contra hh
          apply hne
          have hz : f (insert i s) = 0 := by_contra fun hn' => hh (hf _ hn')
          have hw : diff g (insert i s) = 0 := by_contra fun hn' => hh (hg.diff hu _ hn')
          simp [e,hz,hw]
        simpa [erase_insert hn] using hgood _ (hi s h) hl' hu'
    simp [k,h] at hs
  refine ⟨g+k, ?_, ?_⟩
  · intro s hs
    by_cases h : g s = 0
    · exact hk s (by simpa [h] using hs)
    exact hg s h
  intro s hs
  have hk' : diff k s = diff (takeOut i e) s := by
    rw [diff_apply, diff_apply]
    apply sum_congr rfl
    intro j _
    simp [k, hm (erase_subset j s) hs]
  have hd : diff e (insert i s) = 0 := by
    rw [show e = f - diff g from rfl, diff_sub, hc _ (hi s hs), diff_sq, sub_zero]
  have h := extMul_takeOut (fun _ => 1) i e s
  have hz : takeOut i (diff e) s = 0 := by simp [takeOut,hd]
  change diff (takeOut i e) s + takeOut i (diff e) s = _ at h
  rw [hz, add_zero, one_mul] at h
  rw [diff_add,hk',h]
  simp [e]

lemma fill_start {U M : Finset A → Prop} {f : Finset A → R} (hu : Up U)
    (hf : Covers U f) (hc : ∀ s, M s → diff f s = 0) (hm : Down M)
    (i : A) (hi : ∀ s, M s → M (insert i s))
    (hgood : ∀ s, M s → U s → U (s.erase i)) : Filled U f M := by
  apply fill_step (L:=fun _ => False) hu hf hc hm i hi (fun s h _ => hgood s h)
  exact ⟨0, by simp [Covers], by simp⟩

end LexCore

-- The vertices are X_i, B_i and a final star. A mixed face meets the X side and
-- the B side, with the star counted on the B side. The predicate good records
-- which negative entries of the two exponent lists this face permits.
namespace LexCore
open Finset
variable {d : ℕ} {K : Type} [Field K]

abbrev Ix (d : ℕ) := Fin d
abbrev V (d : ℕ) := Fin d ⊕ₗ WithTop (Fin d)
abbrev Face (d : ℕ) := Finset (V d)
abbrev Zvec (d : ℕ) := Fin d → ℤ
abbrev Nvec (d : ℕ) := Fin d → ℕ

def x (i : Fin d) : V d := toLex (Sum.inl i)
def b (i : Fin d) : V d := toLex (Sum.inr (↑i : WithTop (Fin d)))
def star (d : ℕ) : V d := toLex (Sum.inr (⊤ : WithTop (Fin d)))

@[simp] lemma xeq {i j : Fin d} : x i = x j ↔ i = j := by simp [x]
@[simp] lemma beq {i j : Fin d} : b i = b j ↔ i = j := by simp [b]
@[simp] lemma xnb (i j : Fin d) : x i ≠ b j := by simp [x,b]
@[simp] lemma bnx (i j : Fin d) : b i ≠ x j := by simp [b,x]
@[simp] lemma xns (i : Fin d) : x i ≠ star d := by simp only [x,star,ne_eq,toLex.injective.eq_iff]; simp
@[simp] lemma bns (i : Fin d) : b i ≠ star d := by simp only [b,star,ne_eq,toLex.injective.eq_iff]; simp
@[simp] lemma snx (i : Fin d) : star d ≠ x i := by simp only [x,star,ne_eq,toLex.injective.eq_iff]; simp
@[simp] lemma snb (i : Fin d) : star d ≠ b i := by simp only [b,star,ne_eq,toLex.injective.eq_iff]; simp

lemma vertex (w : V d) : (∃ i, w = x i) ∨ (∃ i, w = b i) ∨ w = star d := by
  obtain ⟨z,rfl⟩ := toLex.surjective w
  rcases z with i|z
  · exact .inl ⟨i,rfl⟩
  induction z using WithTop.recTopCoe
  · exact .inr (.inr rfl)
  · rename_i i; exact .inr (.inl ⟨i,rfl⟩)

def hasX (s : Face d) : Prop := ∃ i, x i ∈ s
def hasB (s : Face d) : Prop := (∃ i, b i ∈ s) ∨ star d ∈ s
def mixed (s : Face d) : Prop := hasX s ∧ hasB s

def good (v : Nvec d) (q h : Zvec d) (s : Face d) : Prop :=
  (∀ i, q i < 0 → x i ∈ s ∨ b i ∈ s ∨
    0 < v i ∧ (star d ∈ s ∨ ∃ j, i < j ∧ b j ∈ s)) ∧
  (∀ i, h i < 0 → x i ∈ s ∨ b i ∈ s ∨
    0 < v i ∧ ∃ j, j < i ∧ x j ∈ s)

variable {q h : Zvec d} {v : Nvec d} {s : Face d}
lemma good_up : Up (good v q h) := by
  intro s t hst hs
  unfold good at *
  constructor
  · intro i hi
    rcases hs.1 i hi with h|h|⟨hv,h|⟨j,hj,h⟩⟩
    · exact Or.inl (hst h)
    · exact Or.inr (Or.inl (hst h))
    · exact Or.inr (Or.inr ⟨hv, Or.inl (hst h)⟩)
    · exact Or.inr (Or.inr ⟨hv, Or.inr ⟨j,hj,hst h⟩⟩)
  · intro i hi
    rcases hs.2 i hi with h|h|⟨hv,j,hj,h⟩
    · exact Or.inl (hst h)
    · exact Or.inr (Or.inl (hst h))
    · exact Or.inr (Or.inr ⟨hv,j,hj,hst h⟩)

def initial (k : ℕ) (s : Face d) : Prop := ∀ i : Fin d, i.val < k → x i ∉ s

lemma initial_down (k : ℕ) : Down (@initial d k) :=
  fun _ _ hst ht i hi h => ht i hi (hst h)

lemma initial_b (k : ℕ) (j : Fin d) (s : Face d) :
    initial k (insert (b j) s) ↔ initial k s := by simp [initial]

lemma required_b (hs : good v q h s) {k : ℕ} (ht : initial k s)
    {i : Fin d} (hi : i.val < k) (hh : h i < 0) : b i ∈ s := by
  rcases hs.2 i hh with e|e|⟨_,j,hj,e⟩
  · exact (ht _ hi e).elim
  · exact e
  · exact (ht j (lt_trans hj hi) e).elim

lemma free_b (hs : good v q h s) (j : Fin d)
    (he : ∀ i, i < j → b i ∈ s)
    (hn : x j ∈ s ∨ 0 ≤ h j ∧ (0 ≤ q j ∨
        0 < v j ∧ (star d ∈ s ∨ ∃ k, j < k ∧ b k ∈ s))) :
    good v q h (s.erase (b j)) := by
  unfold good
  simp only [mem_erase, ne_eq, xnb, snb, beq, not_false_eq_true, true_and]
  constructor
  · intro i hi
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact .inr (.inl ⟨lt.ne,he i lt⟩)
    · rcases hn with hx|⟨_,hq|⟨hv,hh|⟨k,hk,hb⟩⟩⟩
      · exact .inl hx
      · omega
      · exact .inr (.inr ⟨hv,.inl hh⟩)
      · exact .inr (.inr ⟨hv,.inr ⟨k,hk,hk.ne',hb⟩⟩)
    · rcases hs.1 i hi with hx|hb|⟨hv,hh|⟨k,hk,hb⟩⟩
      · exact .inl hx
      · exact .inr (.inl ⟨gt.ne',hb⟩)
      · exact .inr (.inr ⟨hv,.inl hh⟩)
      · exact .inr (.inr ⟨hv,.inr ⟨k,hk,(lt_trans gt hk).ne',hb⟩⟩)
  · intro i hi
    rcases eq_or_ne i j with rfl|hne
    · exact .inl (hn.resolve_right (fun e => hi.not_ge e.1))
    rcases hs.2 i hi with hx|hb|ha
    · exact .inl hx
    · exact .inr (.inl ⟨hne,hb⟩)
    · exact .inr (.inr ha)

end LexCore

-- Filter by the first X vertex and by the last vertex on the B side.
namespace LexCore
open Finset
variable {d : ℕ} {K : Type} [Field K] {v : Nvec d} {q h : Zvec d} {f : Face d → K}

lemma initial_fill {n : ℕ} (hn : n ≤ d)
    (hh : ∀ i : Fin d, i.val < n → h i < 0)
    (hf : Covers (good v q h) f) (hc : ∀ s, diff f s = 0)
    (hi : Filled (good v q h) f (initial n)) :
    Filled (good v q h) f (fun _ => True) := by
  induction n with
  | zero => exact hi.mono (by simp [initial])
  | succ n ih =>
    have hn' : n < d := hn
    let j : Fin d := ⟨n,hn'⟩
    apply ih hn'.le (fun i hi' => hh i (by omega))
    apply fill_step good_up hf (fun t _ => hc t) (initial_down n) (b j) (fun s hs => (initial_b _ _ _).mpr hs) _ hi
    intro s hs hno hg
    have hx : x j ∈ s := by
      by_contra hne
      apply hno
      intro i hlt
      by_cases he : i.val = n
      · rwa [show i = j from Fin.ext he]
      · exact hs i (by omega)
    exact free_b hg j (fun i lt => required_b hg hs lt (hh i (lt_trans lt (Nat.lt_succ_self n)))) (.inl hx)

lemma all_negative_fill (hh : ∀ i, h i < 0)
    (hf : Covers (good v q h) f) (hc : ∀ s, diff f s = 0) :
    Filled (good v q h) f (fun _ => True) := by
  apply initial_fill le_rfl (fun i _ => hh i) hf hc
  apply fill_start good_up hf (fun t _ => hc t) (initial_down d) (star d) (by simp [initial])
  intro s hs hg
  have hb : ∀ i, b i ∈ s.erase (star d) :=
    fun i => mem_erase.mpr ⟨bns i, required_b hg hs i.isLt (hh i)⟩
  exact ⟨fun i _ => Or.inr (.inl (hb i)), fun i _ => Or.inr (.inl (hb i))⟩

def lastSlice (j : Fin d) (s : Face d) : Prop :=
  initial (j.val+1) s ∧ star d ∉ s ∧ ∀ k, j < k → b k ∉ s

lemma last_down (j : Fin d) : Down (lastSlice j) :=
  fun _ _ hst ht => ⟨initial_down _ hst ht.1, fun he => ht.2.1 (hst he),
    fun k hk he => ht.2.2 k hk (hst he)⟩

lemma slice_good {j : Fin d} {s : Face d} (hs : lastSlice j s) (hg : good v q h s)
    (hn : ∀ i, i < j → h i < 0) (hq : q j < 0) :
    (∀ i, i ≤ j → b i ∈ s) ∧ (∀ i, j < i → q i < 0 → x i ∈ s) := by
  constructor
  · intro i hi
    rcases lt_or_eq_of_le hi with hi|rfl
    · exact required_b hg hs.1 (by omega) (hn i hi)
    rcases hg.1 i hq with e|e|⟨_,e|⟨k,hk,e⟩⟩
    · exact (hs.1 _ (by omega) e).elim
    · exact e
    · exact (hs.2.1 e).elim
    · exact (hs.2.2 k hk e).elim
  · intro i hi hiq
    rcases hg.1 i hiq with e|e|⟨_,e|⟨k,hk,e⟩⟩
    · exact e
    · exact (hs.2.2 _ hi e).elim
    · exact (hs.2.1 e).elim
    · exact (hs.2.2 k (lt_trans hi hk) e).elim

lemma fill_except_slice (j : Fin d) (hj : 0 ≤ h j)
    (hn : ∀ i, i < j → h i < 0) (hv : q j < 0 → 0 < v j)
    (hf : Covers (good v q h) f) (hc : ∀ s, diff f s = 0)
    (hr : q j < 0 → Filled (good v q h) f (lastSlice j)) :
    Filled (good v q h) f (fun _ => True) := by
  apply initial_fill j.isLt.le (fun i hi => hn i hi) hf hc
  have he : ∀ s, initial j.val s → good v q h s → ∀ i, i < j → b i ∈ s :=
    fun _ hs hg i hi => required_b hg hs hi (hn i hi)
  by_cases hq : q j < 0
  · apply fill_step good_up hf (fun t _ => hc t) (initial_down _) (b j)
      (fun _ hs => (initial_b _ _ _).mpr hs) _ (hr hq)
    intro s hs hl hg
    apply free_b hg j (he s hs hg)
    by_cases hx : x j ∈ s
    · exact .inl hx
    right
    refine ⟨hj, .inr ⟨hv hq, ?_⟩⟩
    by_contra! hbad
    apply hl
    refine ⟨?_,hbad.1,hbad.2⟩
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · exact hs i lt
    · rwa [show i = j from Fin.ext eq]
  · apply fill_start good_up hf (fun t _ => hc t) (initial_down _) (b j)
      (fun _ hs => (initial_b _ _ _).mpr hs)
    intro s hs hg
    exact free_b hg j (he s hs hg) (.inr ⟨hj,.inl (by omega)⟩)

end LexCore

-- The faces lying entirely on one side need separate boundary conditions.
namespace LexCore
open Finset
variable {d : ℕ} {K : Type} [Field K] {v : Nvec d} {q h : Zvec d} {f : Face d → K}

def inDegree {A K : Type} [Zero K] (n : ℕ) (g : Finset A → K) : Prop := ∀ s, g s ≠ 0 → s.card = n

lemma firstFail (h : Zvec d) (hn : ¬ ∀ i, h i < 0) :
    ∃ j, 0 ≤ h j ∧ ∀ i, i < j → h i < 0 := by
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  let s := univ.filter fun j => 0 ≤ h j
  have hs : s.Nonempty := ⟨i,by simp [s,hi]⟩
  refine ⟨s.min' hs,(mem_filter.mp (min'_mem s hs)).2,fun k hk => ?_⟩
  by_contra! hh
  exact hk.not_ge (min'_le s k (mem_filter.mpr ⟨mem_univ k,hh⟩))

lemma fill_B {n : ℕ} (hf : Covers (good v q h) f)
    (hc : ∀ s, initial d s → diff f s = 0) (hd : inDegree n f)
    (hv : ∀ i, 0 ≤ h i → q i < 0 → 0 < v i)
    (hn : ∀ j : Fin d, (∀ i, i < j → h i < 0) → 0 ≤ h j → q j < 0 → j.val+1 < n) :
    Filled (good v q h) f (initial d) := by
  by_cases hneg : ∀ i, h i < 0
  · apply fill_start good_up hf hc (initial_down d) (star d) (by simp [initial])
    intro s hs hg
    have hb : ∀ i, b i ∈ s.erase (star d) :=
      fun i => mem_erase.mpr ⟨bns i, required_b hg hs i.isLt (hneg i)⟩
    exact ⟨fun i _ => Or.inr (.inl (hb i)), fun i _ => Or.inr (.inl (hb i))⟩
  obtain ⟨j,hj,ht⟩ := firstFail _ hneg
  apply fill_step (L:=fun s => initial d s ∧ lastSlice j s ∧ q j < 0) good_up hf hc
    (initial_down d) (b j) (fun _ hs => (initial_b _ _ _).mpr hs)
  · intro s hs hno hg
    apply free_b hg j (fun i hi => required_b hg hs i.isLt (ht i hi))
    right
    refine ⟨hj, or_iff_not_imp_left.mpr fun hq => ?_⟩
    have hq' := lt_of_not_ge hq
    refine ⟨hv _ hj hq',?_⟩
    by_contra! hbad
    exact hno ⟨hs,⟨fun i _ => hs i i.isLt,hbad.1,hbad.2⟩,hq'⟩
  refine ⟨0,by simp [Covers],?_⟩
  rintro s ⟨hs,hsl,hq⟩
  simp only [diff_apply,Pi.zero_apply,mul_zero,sum_const_zero]
  by_contra hz
  have hn' := hn j ht hj hq
  rw [← hd s (Ne.symm hz)] at hn'
  apply hn'.not_ge
  have hsub : s ⊆ (Finset.Iic j).image b := by
    intro w hw
    rcases vertex w with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
    · exact (hs i i.isLt hw).elim
    · exact mem_image.mpr ⟨i,mem_Iic.mpr (le_of_not_gt fun hl => hsl.2.2 i hl hw),rfl⟩
    · exact (hsl.2.1 hw).elim
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

lemma noX_iff {s : Face d} : ¬hasX s ↔ initial d s :=
  ⟨fun hn i _ he => hn ⟨i,he⟩, fun hi ⟨i,he⟩ => hi i i.isLt he⟩

lemma noB_down : Down (fun s : Face d => ¬hasB s) := by
  intro s t hst hn h
  apply hn
  rcases h with ⟨i,e⟩|e
  · exact .inl ⟨i,hst e⟩
  · exact .inr (hst e)

lemma noB_X {s : Face d} (hn : ¬hasB s) {i : Fin d} (hs : good v q h s)
    (hi : q i < 0) : x i ∈ s := by
  rcases hs.1 i hi with e|e|⟨_,e|⟨j,_,e⟩⟩
  · exact e
  · exact (hn (.inl ⟨i,e⟩)).elim
  · exact (hn (.inr e)).elim
  · exact (hn (.inl ⟨j,e⟩)).elim

def xs (d : ℕ) : Face d := univ.image x

@[simp] lemma mx (i : Fin d) : x i ∈ xs d := by simp [xs]
@[simp] lemma cx (d : ℕ) : (xs d).card = d := by
  rw [xs, card_image_of_injective _ (fun _ _ => xeq.mp)]
  simp

lemma noB_xs : ¬hasB (xs d) := by simp [hasB,xs]

lemma sub_xs {s : Face d} (hn : ¬hasB s) : s ⊆ xs d := by
  intro w hw
  rcases vertex w with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
  · exact mx i
  · exact (hn (.inl ⟨i,hw⟩)).elim
  · exact (hn (.inr hw)).elim

lemma good_xs_eq {s : Face d} (hn : ¬hasB s) (hs : good v q h s)
    (hneg : ∀ i, q i < 0) : s = xs d := by
  apply Subset.antisymm (sub_xs hn)
  intro w hw
  obtain ⟨i,_,rfl⟩ := mem_image.mp hw
  exact noB_X hn hs (hneg i)

end LexCore

-- On the remaining slice, transfer a forced B vertex to its matching X using
-- the cocycle identity. This reduces the last possible value to a pure X value.
namespace LexCore
open Finset
variable {d : ℕ} {K : Type} [Field K] {v : Nvec d} {q h : Zvec d} {f : Face d → K}

lemma pass_zero {A : Type} [LinearOrder A] {g : Finset A → K} (hc : ∀ s, diff g s = 0)
    (s : Finset A) (i : A) (hi : i ∉ s)
    (he : ∀ w ∈ s, g ((insert i s).erase w) = 0) : g s = 0 := by
  have hr := hc (insert i s)
  rw [diff_apply,sum_insert hi,erase_insert hi,sum_eq_zero (fun w hw => by rw [he w hw,mul_zero]),
    add_zero] at hr
  exact (mul_eq_zero.mp hr).resolve_left (by simp [sg])

lemma move_zero (hf : Covers (good v q h) f) (hc : ∀ s, diff f s = 0)
    (hp : ∀ s, ¬hasB s → f s = 0) (hq : ∀ i, q i < 0)
    (n : ℕ) (hd : n ≤ d)
    (hh : ∀ i : Fin d, i.val+1 < n → h i < 0)
    (s : Face d) (hx : ∀ i : Fin d, x i ∈ s ↔ n ≤ i.val)
    (hb : ∀ i : Fin d, b i ∈ s ↔ i.val < n) (hs : star d ∉ s) : f s = 0 := by
  induction n generalizing s with
  | zero => exact hp s (by simp [hasB,hs,hb])
  | succ n ih =>
    let j : Fin d := ⟨n,hd⟩
    have hj : j.val = n := rfl
    apply pass_zero hc s (x j) (by simp [hx,hj])
    intro w hw
    by_cases he : w = b j
    · subst w
      apply ih (by omega) (fun i hi => hh i (by omega))
      · intro i
        simp only [mem_erase,mem_insert,ne_eq,xnb,not_false_eq_true,true_and,xeq,hx]
        omega
      · intro i
        simp only [mem_erase,mem_insert,ne_eq,bnx,beq,false_or,hb]
        omega
      · simp [hs]
    by_contra hz
    have hg := hf _ hz
    rcases vertex w with ⟨i,rfl⟩|⟨i,rfl⟩|rfl
    · have hi := (hx i).mp hw
      rcases hg.1 i (hq i) with h|h|⟨_,h|⟨k,hk,h⟩⟩
      · simp at h
      · simp [hb,hi.not_gt] at h
      · simp [hs] at h
      · have hnk := (hb k).mp ((mem_insert.mp (mem_of_mem_erase h)).resolve_left (bnx _ _))
        omega
    · have hi := (hb i).mp hw
      have hne : i ≠ j := by simpa using he
      have hy := hh i (by omega)
      have ht : initial n ((insert (x j) s).erase (b i)) := by
        intro k hk he'
        rcases mem_insert.mp (mem_of_mem_erase he') with hk'|hk'
        · have := xeq.mp hk'; omega
        · have := (hx k).mp hk'; omega
      exact notMem_erase _ _ (required_b hg ht (show i.val < n by omega) hy)
    · exact hs hw

lemma fill_all (hf : Covers (good v q h) f) (hc : ∀ s, diff f s = 0)
    (hp : ∀ s, ¬hasB s → f s = 0)
    (hv : ∀ i, 0 ≤ h i → q i < 0 → 0 < v i)
    (hh : ∀ j, (∀ i, i < j → h i < 0) → 0 ≤ h j → q j < 0 →
      (∀ i, i < j → q i < 0) ∧ (∀ i, j < i → 0 ≤ q i → h i < 0 →
        0 < v i ∧ ∃ k, j < k ∧ k < i ∧ q k < 0)) :
    Filled (good v q h) f (fun _ => True) := by
  by_cases hneg : ∀ i, h i < 0
  · exact all_negative_fill hneg hf hc
  obtain ⟨j,hj,ht⟩ := firstFail _ hneg
  apply fill_except_slice j hj ht (hv _ hj) hf hc
  intro hq
  have hpre := (hh j ht hj hq).1
  by_cases hn : ∀ i, q i < 0
  · refine ⟨0,by simp [Covers],?_⟩
    intro s hs
    simp only [diff_apply,Pi.zero_apply,mul_zero,sum_const_zero]
    by_contra hz
    obtain ⟨ha,hb⟩ := slice_good hs (hf _ (Ne.symm hz)) ht hq
    apply hz
    symm
    apply move_zero hf hc hp hn (j.val+1) j.isLt (fun i hi => ht i (by omega)) s _ _ hs.2.1
    · intro i
      exact ⟨fun he => le_of_not_gt (fun hg => hs.1 _ hg he),
        fun hi => hb i (by omega) (hn i)⟩
    · intro i
      exact ⟨fun he => Nat.lt_succ_of_le (le_of_not_gt fun hg => hs.2.2 i hg he),
        fun hi => ha i (Nat.le_of_lt_succ hi)⟩
  obtain ⟨i,hi,hk⟩ := firstFail _ hn
  have hji : j < i := by
    rcases lt_trichotomy j i with h|h|h
    · exact h
    · subst i; omega
    · exact (hpre i h).not_ge hi |>.elim
  apply fill_start good_up hf (fun s _ => hc s) (last_down _) (x i)
  · intro s hs
    refine ⟨?_,by simp [hs.2.1],fun k h => by simp [hs.2.2 k h]⟩
    intro k hk'
    simp [hs.1 k hk', show k ≠ i by omega]
  intro s hs hg
  obtain ⟨ha,hb⟩ := slice_good hs hg ht hq
  constructor
  · intro k he
    by_cases hkj : k ≤ j
    · exact .inr (.inl (mem_erase.mpr ⟨bnx _ _, ha k hkj⟩))
    exact .inl (mem_erase.mpr ⟨fun ht' => by rw [xeq.mp ht'] at he; omega,
      hb k (lt_of_not_ge hkj) he⟩)
  · intro k he
    by_cases hkj : k ≤ j
    · exact .inr (.inl (mem_erase.mpr ⟨bnx _ _, ha k hkj⟩))
    by_cases hkq : q k < 0
    · exact .inl (mem_erase.mpr ⟨fun ht' => by rw [xeq.mp ht'] at hkq; omega,
        hb k (lt_of_not_ge hkj) hkq⟩)
    obtain ⟨hv',r,hr,hrk,hqr⟩ := (hh j ht hj hq).2 k (lt_of_not_ge hkj) (by omega) he
    exact .inr (.inr ⟨hv',r,hrk,mem_erase.mpr ⟨fun e => by rw [xeq.mp e] at hqr; omega,
      hb r hr hqr⟩⟩)

end LexCore

-- Products of indicator vectors extend a value on the full X face to a closed
-- cochain supported on the permitted faces.
namespace LexCore
open Finset
variable {d : ℕ} {K : Type} [Field K] {v : Nvec d} {q h : Zvec d} {f : Face d → K}

lemma ext_anti {A : Type} [LinearOrder A] (a c : A → K) (g : Finset A → K) (s : Finset A) :
    extMul a (extMul c g) s + extMul c (extMul a g) s = 0 := by
  have he (k : Finset A → K) : extMul (a+c) k = extMul a k + extMul c k := by
    ext t
    simp [extMul,mul_add,add_mul,sum_add_distrib]
  have hh (u : A → K) (k l : Finset A → K) :
      extMul u (k+l) = extMul u k + extMul u l := by
    ext t
    simp [extMul,mul_add,sum_add_distrib]
  have ht := extMul_sq (a+c) g s
  rw [he,he,hh,hh] at ht
  simpa [extMul_sq] using ht

def mark (r : V d → Fin d) (i : Fin d) (w : V d) : K := if r w = i then 1 else 0

lemma faces_prod (r : V d → Fin d) (hr : ∀ i, r (x i) = i) (s : Finset (Fin d)) :
    ∃ g : Face d → K, g (s.image x) ≠ 0 ∧
      (∀ t, g t ≠ 0 → ∀ i ∈ s, ∃ w ∈ t, r w = i) ∧
      (∀ i ∈ s, ∀ t, extMul (mark r i) g t = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,hmem,hc⟩ := ih
    refine ⟨extMul (mark r i) g,?_,?_,?_⟩
    · erw [image_insert,extMul,sum_insert (by simp [hi]),erase_insert (show x i ∉ s.image x by simp [hi])]
      have hz : (∑ w ∈ s.image x, sg (insert (x i) (s.image x)) w *
          mark r i w * g ((insert (x i) (s.image x)).erase w)) = 0 := by
        apply sum_eq_zero
        intro w hw
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
        simp [mark,hr,show j ≠ i by rintro rfl; contradiction]
      erw [hz]
      simp [sg,mark,hr,hg]
    · intro t ht k hk
      obtain ⟨w,hw,hn⟩ := exists_ne_zero_of_sum_ne_zero ht
      have he : r w = i := by
        by_contra hn'
        simp [mark,hn'] at hn
      rcases mem_insert.mp hk with rfl|hk
      · exact ⟨w,hw,he⟩
      · obtain ⟨u,hu,heu⟩ := hmem _ (right_ne_zero_of_mul hn) k hk
        exact ⟨u,mem_of_mem_erase hu,heu⟩
    · intro k hk t
      rcases mem_insert.mp hk with rfl|hk
      · exact extMul_sq _ _ _
      · have hanti := ext_anti (mark r k) (mark r i) g t
        have hz : extMul (mark r i) (extMul (mark r k) g) t = 0 := by
          rw [show extMul (mark r k) g = 0 from funext (hc k hk)]
          simp [extMul]
        rwa [hz,add_zero] at hanti

def color (j : Fin d) (w : V d) : Fin d :=
  Sum.elim id (fun z : WithTop (Fin d) => min (z.untopD j) j) (ofLex w)

lemma extension (j : Fin d) (hj : 0 ≤ h j) (hv : q j < 0 → 0 < v j) (a : K) :
    ∃ g : Face d → K, g (xs d) = a ∧ Covers (good v q h) g ∧ ∀ t, diff g t = 0 := by
  have hx (i : Fin d) : color j (x i) = i := rfl
  have hb (i : Fin d) : color j (b i) = min i j := rfl
  have hs : color j (star d) = j := min_self _
  obtain ⟨g,hg,hm,hc⟩ := faces_prod (K:=K) (color j) hx univ
  refine ⟨fun t => a / g (xs d) * g t, div_mul_cancel₀ a hg, ?_, ?_⟩
  · intro s hn
    have he := hm s (right_ne_zero_of_mul hn)
    have hu (i : Fin d) : x i ∈ s ∨ b i ∈ s ∨
        i = j ∧ (star d ∈ s ∨ ∃ k, i < k ∧ b k ∈ s) := by
      obtain ⟨w,hw,rfl⟩ := he i (mem_univ i)
      rcases vertex w with ⟨k,rfl⟩|⟨k,rfl⟩|rfl
      · exact .inl hw
      · rw [hb]
        rcases le_or_gt k j with hkj|hjk
        · rw [min_eq_left hkj]
          exact .inr (.inl hw)
        · rw [min_eq_right hjk.le]
          exact .inr (.inr ⟨rfl,.inr ⟨k,hjk,hw⟩⟩)
      · rw [hs]
        exact .inr (.inr ⟨rfl,.inl hw⟩)
    constructor
    · intro i hi
      rcases hu i with e|e|⟨rfl,he'⟩
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr ⟨hv hi,he'⟩)
    · intro i hi
      rcases hu i with e|e|⟨rfl,_⟩
      · exact .inl e
      · exact .inr (.inl e)
      · omega
  · intro t
    have ht : diff g t = 0 := by
      have hz := sum_eq_zero (s:=univ) (fun i hi => hc i hi t)
      unfold extMul at hz
      rw [sum_comm] at hz
      simpa [diff_apply,mark] using hz
    rw [diff_apply] at ht ⊢
    rw [← mul_zero (a / g (xs d)),← ht,mul_sum]
    exact sum_congr rfl fun i _ => by ring

end LexCore

-- First fill on all faces, then correct the two pure sides. The exception in
-- Admissible.top is essential for detecting the sharp degree below.
namespace LexCore
open Finset
variable {d : ℕ} {K : Type} [Field K] {v : Nvec d} {q h : Zvec d} {f : Face d → K}
variable {n : ℕ}

structure Admissible (v : Nvec d) (q h : Zvec d) (n : ℕ) : Prop where
  weak : ∀ i, 0 ≤ h i → q i < 0 → 0 < v i
  bound : ∀ j : Fin d, (∀ i, i < j → h i < 0) → 0 ≤ h j → q j < 0 → j.val+1 < n
  later : ∀ j, (∀ i, i < j → h i < 0) → 0 ≤ h j → q j < 0 →
      (∀ i, i < j → q i < 0) ∧ (∀ i, j < i → 0 ≤ q i → h i < 0 →
        0 < v i ∧ ∃ k, j < k ∧ k < i ∧ q k < 0)
  low : ∀ i, 0 ≤ q i → h i < 0 → 0 < v i ∧ ∃ k, k < i ∧ q k < 0
  top : n = d → (∀ i, q i < 0) → ¬ ∀ i, h i < 0

lemma remove_X (ha : Admissible v q h n)
    (hg : Covers (good v q h) f) (hd : inDegree n f)
    (hc : ∀ s, ¬hasB s → diff f s = 0) :
    ∃ k, Covers (good v q h) k ∧ (∀ s, diff k s = 0) ∧
      ∀ s, ¬hasB s → k s = f s := by
  by_cases hq : ∀ i, q i < 0
  · obtain ⟨k,hk,hkg,hkc⟩ : ∃ k, k (xs d) = f (xs d) ∧ Covers (good v q h) k ∧
        ∀ t, diff k t = 0 := by
      by_cases hz : f (xs d) = 0
      · exact ⟨0,by simp [hz,Covers,diff_apply]⟩
      have hn : n = d := (hd _ hz).symm.trans (cx d)
      obtain ⟨j,hj,_⟩ := firstFail h (ha.top hn hq)
      exact extension j hj (ha.weak _ hj) _
    refine ⟨k,hkg,hkc,?_⟩
    intro s hs
    by_cases e : s = xs d
    · rwa [e]
    exact (show k s = 0 from by_contra fun h' =>
      e (good_xs_eq hs (hkg _ h') hq)).trans (Eq.symm (by_contra fun h' =>
        e (good_xs_eq hs (hg _ h') hq)))
  obtain ⟨i,hi,_⟩ := firstFail _ hq
  have hl : Filled (good v q h) f (fun s => ¬hasB s) := by
    apply fill_start good_up hg hc noB_down (x i) (by simp [hasB])
    intro s hs hu
    constructor
    · intro j hj
      exact .inl (mem_erase.mpr ⟨fun e => by rw [xeq.mp e] at hj;omega,noB_X hs hu hj⟩)
    · intro j hj
      by_cases hneg : q j < 0
      · exact .inl (mem_erase.mpr ⟨fun e => by rw [xeq.mp e] at hneg;omega,noB_X hs hu hneg⟩)
      obtain ⟨hv,k,hk,hqk⟩ := ha.low j (by omega) hj
      exact .inr (.inr ⟨hv,k,hk,mem_erase.mpr ⟨fun e => by rw [xeq.mp e] at hqk;omega,
        noB_X hs hu hqk⟩⟩)
  obtain ⟨g,hh,he⟩ := hl
  exact ⟨diff g,hh.diff good_up,diff_sq _,he⟩

lemma cut_degree {A : Type} [LinearOrder A] {g l : Finset A → K}
    (hd : inDegree (n+1) l) (he : ∀ s, diff g s = l s) :
    ∀ s, diff (fun t => if t.card = n then g t else 0) s = l s := by
  intro s
  rw [diff_apply]
  by_cases hn : s.card = n+1
  · rw [← he s,diff_apply]
    apply sum_congr rfl
    intro i hi
    rw [if_pos (Nat.add_right_cancel ((card_erase_add_one hi).trans hn))]
  · rw [show l s = 0 from by_contra fun h => hn (hd _ h)]
    apply sum_eq_zero
    intro i hi
    rw [if_neg (by have := card_erase_add_one hi;omega),mul_zero]

def allowed (v : Nvec d) (q h : Zvec d) (n : ℕ) (s : Face d) : Prop :=
  hasB s ∧ if n = 1 then good v q h ∅ else hasX s ∧ good v q h s

lemma mixed_fill (ha : Admissible v q h n)
    (hf : Covers (good v q h) f) (hm : Covers mixed f)
    (hd : inDegree (n+1) f) (hc : ∀ s, diff f s = 0) :
    ∃ g : Face d → K, inDegree n g ∧ Covers (allowed v q h n) g ∧ (∀ s, diff g s = f s) := by
  classical
  obtain ⟨g,hg,he⟩ := fill_all hf hc (fun s hs => by_contra fun h' => hs (hm s h').2)
    ha.weak ha.later
  let a := fun t : Face d => if t.card = n then g t else 0
  have had : inDegree n a := by intro s hs; by_contra h; simp [a,h] at hs
  have hag : Covers (good v q h) a := by
    intro s hs
    exact hg s (by simpa [a,had s hs] using hs)
  have hae : ∀ s, diff a s = f s := cut_degree hd (fun s => he s trivial)
  obtain ⟨k,hk,hkc,hke⟩ := remove_X ha hag had (by
    intro s hs
    rw [hae]
    exact by_contra fun hn => hs (hm s hn).2)
  let l := fun s : Face d => if s.card = n then a s - k s else 0
  have hld : inDegree n l := by intro s hs; by_contra h; simp [l,h] at hs
  have hle : ∀ s, diff l s = f s := by
    apply cut_degree (g:=a-k) hd
    intro s
    rw [diff_sub,hae,hkc,sub_zero]
  have hlb : Covers hasB l := by
    intro s hs
    by_contra h
    simp [l,hke s h] at hs
  have hlg : Covers (good v q h) l := by
    intro s hs
    by_cases hz : a s = 0
    · exact hk s (by intro hz'; simp [l,hz,hz'] at hs)
    exact hag s hz
  obtain ⟨u,hu,hue⟩ := fill_B hlg (by
    intro s hs
    rw [hle]
    exact by_contra fun hn => noX_iff.mpr hs (hm s hn).1) hld ha.weak ha.bound
  by_cases hn : n = 1
  · refine ⟨l,hld,?_,hle⟩
    intro s hs
    refine ⟨hlb s hs,?_⟩
    rw [if_pos hn]
    obtain ⟨w,hw⟩ := card_eq_one.mp ((hld s hs).trans hn)
    subst s
    have hx : initial d {w} := by
      apply noX_iff.mp
      rintro ⟨i,hi⟩
      obtain rfl := (mem_singleton.mp hi).symm
      have hb := hlb _ hs
      simp [hasB] at hb
    apply hu
    intro hz
    apply hs
    rw [← hue _ hx,diff_apply]
    simp [hz]
  let y := fun s => if initial d s then u s else 0
  have hy : Covers (good v q h) y := by
    intro s hs
    exact hu s (by intro hz;simp [y,hz] at hs)
  let z := fun s : Face d => if s.card = n then l s - diff y s else 0
  have hzd : inDegree n z := by intro s hs; by_contra h; simp [z,h] at hs
  refine ⟨z,hzd,?_,?_⟩
  · intro s hs
    have hne : l s ≠ diff y s := by intro e;simp [z,e] at hs
    have hx : hasX s := by
      by_contra h
      have hh := noX_iff.mp h
      apply hne.symm
      rw [← hue s hh,diff_apply,diff_apply]
      exact sum_congr rfl fun i _ => by unfold y; erw [if_pos (initial_down _ (erase_subset i s) hh)]
    have hb : hasB s := by
      by_contra h
      apply hne
      rw [show l s = 0 from by_contra fun h' => h (hlb s h'),diff_apply]
      symm
      apply sum_eq_zero
      intro i hi
      have hni : ¬initial d (s.erase i) := by
        intro hh
        have hsz : (s.erase i).card = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_of_forall_notMem
          intro w hw
          have hw' := sub_xs h (mem_of_mem_erase hw)
          obtain ⟨j,_,rfl⟩ := mem_image.mp hw'
          exact hh j j.isLt hw
        have := card_erase_add_one hi
        have := hzd s hs
        omega
      unfold y
      erw [if_neg hni, mul_zero]
    refine ⟨hb,?_⟩
    rw [if_neg hn]
    refine ⟨hx,?_⟩
    by_cases h : l s = 0
    · exact hy.diff good_up s (by rwa [h,ne_comm] at hne)
    exact hlg s h
  · apply cut_degree (g:=l-diff y) hd
    intro s
    rw [diff_sub,hle,diff_sq,sub_zero]

end LexCore

-- Read the last lex generator v from left to right. With initial residual u,
-- define h_i = q_i - v_i r_i and r_(i+1) = r_i - h_i. The weights and
-- the residual are additive in the pair (q,u).
namespace LexCore
open Finset
variable {d : ℕ} {v : Nvec d} {q : Zvec d} {u : ℤ}

def left (v : Nvec d) (q : Zvec d) (u : ℤ) : ℕ → ℤ
  | 0 => u
  | n+1 => if hn : n < d then
      (v ⟨n,hn⟩ + 1 : ℤ) * left v q u n - q ⟨n,hn⟩ else left v q u n

def wt (v : Nvec d) (q : Zvec d) (u : ℤ) (i : Fin d) : ℤ :=
  q i - v i * left v q u i.val

lemma left_step (v : Nvec d) (q : Zvec d) (u : ℤ) (i : Fin d) :
    left v q u (i.val+1) = left v q u i.val - wt v q u i := by
  rw [left,dif_pos i.isLt,wt]
  simp only [Fin.eta]
  ring

lemma left_add (v : Nvec d) (q z : Zvec d) (u w : ℤ) (n : ℕ) :
    left v (q+z) (u+w) n = left v q u n + left v z w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [left,ih,Pi.add_apply]
    split
    · ring
    rfl

lemma wt_add (v : Nvec d) (q z : Zvec d) (u w : ℤ) :
    wt v (q+z) (u+w) = wt v q u + wt v z w := by
  ext i
  simp only [wt,Pi.add_apply,left_add]
  ring

@[simp] lemma wt_zero (v : Nvec d) : wt v 0 0 = 0 := by
  have := wt_add v 0 0 0 0
  rw [zero_add, zero_add] at this
  exact (left_eq_add.mp this)

lemma wt_neg (v : Nvec d) (q : Zvec d) (u : ℤ) : wt v (-q) (-u) = -wt v q u := by
  apply eq_neg_of_add_eq_zero_left
  rw [← wt_add,neg_add_cancel,neg_add_cancel,wt_zero]

lemma left_nonpos {m n : ℕ} (hle : m ≤ n) (hd : n ≤ d) (hu : left v q u m ≤ 0)
    (hq : ∀ i : Fin d, m ≤ i.val → i.val < n → 0 ≤ q i) : left v q u n ≤ 0 := by
  induction n, hle using Nat.le_induction with
  | base => exact hu
  | succ n hn ih =>
    rw [left,dif_pos (show n < d from hd)]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (ih (by omega) (fun i hi h => hq i hi (by omega)))).trans (hq _ hn (by simp)))

lemma left_grows {j : Fin d} (h : ∀ i, i < j → wt v q u i < 0) (n : ℕ) (hn : n ≤ j.val) :
    left v q u n + (j.val - (n : ℤ)) ≤ left v q u j.val := by
  suffices ∀ m, n ≤ m → m ≤ j.val → left v q u n + (m - (n : ℤ)) ≤ left v q u m from
    this j.val hn le_rfl
  intro m hnm hm
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hm' ih =>
    let i : Fin d := ⟨m,by omega⟩
    have hi : i.val = m := rfl
    have hs := left_step v q u i
    rw [hi] at hs
    have := h i (by omega)
    have := ih (by omega)
    omega

lemma wt_neg_q {i : Fin d} (hs : wt v q u i < 0) (hr : left v q u i.val ≤ 0) :
    q i < 0 := by
  unfold wt at hs
  exact lt_of_lt_of_le (sub_neg.mp hs) (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr)

lemma wt_nonneg_q {i : Fin d} (hs : 0 ≤ wt v q u i) (hq : q i < 0) :
    0 < v i ∧ left v q u i.val < 0 := by
  unfold wt at hs
  constructor
  · by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hs
    omega
  · by_contra! h
    have := mul_nonneg (Int.natCast_nonneg (v i)) h
    omega

lemma wt_low {i : Fin d} (hu : u ≤ 0) (hi : 0 ≤ q i) (he : wt v q u i < 0) :
    0 < v i ∧ ∃ k, k < i ∧ q k < 0 := by
  constructor
  · by_contra! h
    simp [wt,Nat.eq_zero_of_le_zero h] at he
    omega
  by_contra! h
  exact hi.not_gt (wt_neg_q he (left_nonpos (Nat.zero_le _) i.isLt.le hu
    (fun k _ hk => h k hk)))

lemma wt_later (j : Fin d) (hh : ∀ i, i < j → wt v q u i < 0)
    (hj : 0 ≤ wt v q u j) (hq : q j < 0) :
    (∀ i, i < j → q i < 0) ∧ (∀ i, j < i → 0 ≤ q i → wt v q u i < 0 →
        0 < v i ∧ ∃ k, j < k ∧ k < i ∧ q k < 0) := by
  have hr := (wt_nonneg_q hj hq).2
  constructor
  · intro i hi
    have := left_grows hh i.val hi.le
    exact wt_neg_q (hh i hi) (by omega)
  intro i hi hiq he
  constructor
  · by_contra! h
    simp [wt,Nat.eq_zero_of_le_zero h] at he
    omega
  by_contra! h
  apply hiq.not_gt
  apply wt_neg_q he
  exact left_nonpos (m:=j.val+1) hi i.isLt.le (by rw [left_step];omega)
    (fun k hk hk' => h k hk hk')

lemma weights_ok {n : ℕ} (hu : u ≤ 0) (hl : 1-(n:ℤ) ≤ u)
    (ht : n = d → (∀ i, q i < 0) → ¬∀ i, wt v q u i < 0) :
    Admissible v q (wt v q u) n where
  weak _ hi hq := (wt_nonneg_q hi hq).1
  bound j h hj hq := by
    have := left_grows h 0 (Nat.zero_le _)
    rw [left] at this
    have := (wt_nonneg_q hj hq).2
    omega
  later := wt_later
  low _ := wt_low hu
  top := ht

end LexCore

-- The first nonzero entry j of v gives an upper bound on the sum of the
-- exponents when every exponent and every weight is negative. At u = 1 - d,
-- the explicit vector wtWitness attains this upper bound.
namespace LexCore
open Finset
variable {d : ℕ} {v : Nvec d} {q : Zvec d} {u : ℤ}

structure First (v : Nvec d) (j : Fin d) : Prop where
  ge : 1 ≤ j.val
  pos : 0 < v j
  prev : ∀ i, i < j → v i = 0

def deg (q : Zvec d) : ℤ := ∑ i, q i

lemma left_prefix {j : Fin d} (hf : First v j) (q : Zvec d) (u : ℤ) :
    left v q u j.val = u - ∑ i ∈ Iio j, q i := by
  suffices ∀ n, n ≤ j.val → left v q u n =
      u - ∑ i ∈ univ.filter (fun i : Fin d => i.val < n), q i by
    rw [this _ le_rfl,show univ.filter (fun i : Fin d => i.val < j.val) = Iio j by
      ext i; simp]
  intro n hn
  induction n with
  | zero => simp [left]
  | succ n ih =>
    let i : Fin d := ⟨n,by omega⟩
    have hi : i.val = n := rfl
    have he : univ.filter (fun k : Fin d => k.val < n+1) =
        insert i (univ.filter (fun k : Fin d => k.val < n)) := by
      ext k
      simp only [mem_filter,mem_univ,true_and,mem_insert]
      omega
    have ht := left_step v q u i
    rw [wt, hf.prev i (by omega),hi] at ht
    rw [he,sum_insert (by simp [hi]),ht,ih (by omega)]
    simp only [Nat.cast_zero,zero_mul]
    ring

lemma top_bound {j : Fin d} (hf : First v j) (hq : ∀ i, q i < 0)
    (hh : ∀ i, wt v q u i < 0) : deg q ≤ u + j.val - d := by
  have he : q j < left v q u j.val := by
    have hj := hh j
    rw [wt,sub_neg] at hj
    rcases le_total (left v q u j.val) 0 with hn|hn
    · exact hj.trans_le (show (v j:ℤ) * left v q u j.val ≤ left v q u j.val by have hp := hf.pos; nlinarith)
    exact (hq j).trans_le hn
  rw [left_prefix hf] at he
  have htail : (∑ i ∈ Ioi j, q i) ≤ (∑ _i ∈ Ioi j, (-1:ℤ)) :=
    sum_le_sum fun i _ => by have := hq i; omega
  rw [sum_const,nsmul_eq_mul,Fin.card_Ioi] at htail
  have hs : deg q = (∑ i ∈ Iio j, q i) + q j + ∑ i ∈ Ioi j, q i := by
    have hI : insert j (Iio j) ∪ Ioi j = univ := by
      ext i
      simp
      omega
    unfold deg
    rw [← hI,sum_union (by simp [disjoint_left]),
      sum_insert (by simp),add_comm (q j)]
  omega

def wtWitness (j : Fin d) (i : Fin d) : ℤ :=
  if i.val = 0 then (j.val : ℤ) - d else -1

lemma witness_neg (j i : Fin d) : wtWitness j i < 0 := by
  unfold wtWitness
  split <;> omega

lemma witness_deg (j : Fin d) : deg (wtWitness j) = (j.val:ℤ)+1-2*d := by
  let i : Fin d := ⟨0,by have := j.isLt;omega⟩
  have he : wtWitness j = fun k => (-1:ℤ) + if i = k then (j.val:ℤ)+1-d else 0 := by
    ext k
    have hi : i.val = 0 := rfl
    unfold wtWitness
    split_ifs <;> omega
  rw [he]
  simp [deg,sum_add_distrib]
  ring

lemma witness_wt {j : Fin d} (hf : First v j) :
    ∀ i, wt v (wtWitness j) (1-d) i < 0 := by
  have hz : left v (wtWitness j) (1-d) j.val = 0 := by
    rw [left_prefix hf]
    let i : Fin d := ⟨0,by have := j.isLt;omega⟩
    have hi : i.val = 0 := rfl
    have hij : i < j := by have := hf.ge;omega
    have he : wtWitness j = fun k => (-1:ℤ) + if i = k then (j.val:ℤ)+1-d else 0 := by
      ext k
      unfold wtWitness
      split_ifs <;> omega
    rw [he]
    simp [sum_add_distrib,hij]
    ring
  intro i
  rw [wt]
  rcases lt_or_ge i j with hi|hi
  · simpa [hf.prev i hi] using witness_neg j i
  have hs : ∀ n, j.val ≤ n → n ≤ d → 0 ≤ left v (wtWitness j) (1-d) n := by
    intro n hle hd
    induction n, hle using Nat.le_induction with
    | base => exact hz.ge
    | succ n _ ih =>
      rw [left,dif_pos (show n < d from hd)]
      exact sub_nonneg.mpr ((witness_neg j _).le.trans
        (mul_nonneg (by positivity) (ih (by omega))))
  exact sub_neg.mpr ((witness_neg j _).trans_le
    (mul_nonneg (by positivity) (hs i.val hi i.isLt.le)))

end LexCore

-- Use finitely supported Laurent polynomials. OK records a twist u, a lower
-- degree bound a and all inequalities that remain on the face s.
namespace LexCore
open Finset
open scoped Pointwise
variable {d : ℕ} {K : Type} [Field K] {v : Nvec d} {q h : Zvec d} {s : Face d}
  {u w a c : ℤ}

abbrev LR (d : ℕ) (K : Type) [Field K] := AddMonoidAlgebra K (Zvec d)

def OK (v : Nvec d) (u a : ℤ) (s : Face d) (z : LR d K) : Prop :=
  ∀ q, z.coeff q ≠ 0 → a ≤ deg q ∧ good v q (wt v q u) s

lemma good_add {q' h' : Zvec d} (hp : good v q h s) (hp' : good v q' h' s) :
    good v (q+q') (h+h') s := by
  constructor
  · intro i hi
    by_cases he : q i < 0
    · exact hp.1 i he
    exact hp'.1 i (by rw [Pi.add_apply] at hi;omega)
  · intro i hi
    by_cases he : h i < 0
    · exact hp.2 i he
    exact hp'.2 i (by rw [Pi.add_apply] at hi;omega)

variable {z y : LR d K}

@[simp] lemma okZero : OK v u a s (0 : LR d K) := by simp [OK]

lemma OK.add (hz : OK v u a s z) (hy : OK v u a s y) : OK v u a s (z+y) := by
  intro p hp
  by_cases hh : z.coeff p = 0
  · exact hy p (by simpa [hh] using hp)
  exact hz p hh

lemma OK.neg (hz : OK v u a s z) : OK v u a s (-z) := by
  intro p hp
  exact hz p (by simpa using hp)

lemma OK.sub (hz : OK v u a s z) (hy : OK v u a s y) : OK v u a s (z-y) := by
  rw [sub_eq_add_neg]
  exact hz.add hy.neg

lemma OK.up {t : Face d} (hz : OK v u a s z) (hs : s ⊆ t) : OK v u a t z :=
  fun p hp => ⟨(hz p hp).1,good_up hs (hz p hp).2⟩

lemma OK.weaken (hz : OK v u a s z) (hw : w ≤ u) (hc : c ≤ a) : OK v w c s z := by
  intro p hp
  have hv : ∀ i, wt v p u i ≤ wt v p w i := by
    have hle (n : ℕ) : left v p w n ≤ left v p u n := by
      induction n with
      | zero => exact hw
      | succ n ih =>
        simp only [left]
        split
        · exact sub_le_sub (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl
        exact ih
    intro i
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hle _) (by positivity)) _
  obtain ⟨he,hg⟩ := hz p hp
  exact ⟨hc.trans he,hg.1,fun i he' => hg.2 i ((hv i).trans_lt he')⟩

lemma OK.mul (hz : OK v u a s z) (hy : OK v w c s y) : OK v (u+w) (a+c) s (z*y) := by
  intro p hp
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset z y
    (Finsupp.mem_support_iff.mpr hp))
  obtain ⟨hai,hgi⟩ := hz _ (Finsupp.mem_support_iff.mp hi)
  obtain ⟨hcj,hgj⟩ := hy _ (Finsupp.mem_support_iff.mp hj)
  rw [wt_add,show deg (i+j) = deg i + deg j by simp [deg,sum_add_distrib]]
  exact ⟨add_le_add hai hcj,good_add hgi hgj⟩

lemma okSingle (ha : a ≤ deg q) (hg : good v q (wt v q u) s) (r : K) :
    OK v u a s (AddMonoidAlgebra.single q r) := by
  classical
  intro p hp
  by_cases hq : q = p
  · subst p; exact ⟨ha,hg⟩
  simp [AddMonoidAlgebra.coeff_single,hq] at hp

lemma okSum {A : Type} {S : Finset A} (f : A → LR d K)
    (hf : ∀ i ∈ S, OK v u a s (f i)) : OK v u a s (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih (fun j h => hf j (mem_insert_of_mem h)))

lemma OK.sign {A : Type} [LinearOrder A] (hz : OK v u a s z) (S : Finset A) (i : A) :
    OK v u a s (sg S i * z) := by
  unfold sg
  generalize (S.filter (· < i)).card = m
  induction m with
  | zero => simpa using hz
  | succ m ih => rw [pow_succ',mul_assoc,neg_one_mul]; exact ih.neg

lemma cf_sg {A : Type} [LinearOrder A] (S : Finset A) (i : A) (z : LR d K) (p : Zvec d) :
    (sg S i * z).coeff p = sg S i * z.coeff p := by
  unfold sg
  generalize (S.filter (· < i)).card = m
  induction m with
  | zero => simp
  | succ m ih => simp only [pow_succ',neg_mul,one_mul,AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply,ih]

lemma cf_diff {A : Type} [LinearOrder A] (f : Finset A → LR d K) (S : Finset A) (p : Zvec d) :
    (diff f S).coeff p = diff (fun t => (f t).coeff p) S := by
  simp only [diff_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, cf_sg]

end LexCore

-- Apply mixed_fill to each Laurent coefficient. Only finitely many exponents
-- occur because the face set and each support are finite.
namespace LexCore
open Finset
variable {d n : ℕ} {K : Type} [Field K] {v : Nvec d} {q : Zvec d} {s : Face d}
  {u w a c : ℤ} {f : Face d → LR d K}

structure Level (v : Nvec d) (u a : ℤ) (n : ℕ) (f : Face d → LR d K) : Prop where
  size : inDegree n f
  bside : Covers hasB f
  xside : n ≠ 1 → Covers hasX f
  spec : ∀ s, OK v u a (if n = 1 then ∅ else s) (f s)

lemma level_zero : Level v u a n (0 : Face d → LR d K) :=
  ⟨by simp [inDegree],by simp [Covers],by simp [Covers],by simp⟩

lemma Level.sub {g : Face d → LR d K} (hf : Level v u a n f) (hg : Level v u a n g) :
    Level v u a n (f-g) := by
  have hh (s) (hs : (f-g) s ≠ 0) : f s ≠ 0 ∨ g s ≠ 0 := by
    by_contra! he
    simp [he.1,he.2] at hs
  exact ⟨fun s hs => (hh s hs).elim (hf.size s) (hg.size s),
    fun s hs => (hh s hs).elim (hf.bside s) (hg.bside s),
    fun hn s hs => (hh s hs).elim (hf.xside hn s) (hg.xside hn s),
    fun s => (hf.spec s).sub (hg.spec s)⟩

lemma Level.sum {A : Type} (t : Finset A) (g : A → Face d → LR d K)
    (hg : ∀ i ∈ t, Level v u a n (g i)) :
    Level v u a n (fun s => ∑ i ∈ t, g i s) := by
  refine ⟨?_,?_,?_,fun s => okSum _ fun i hi => (hg i hi).spec s⟩
  · intro s hs
    obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero hs
    exact (hg i hi).size s hn
  · intro s hs
    obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero hs
    exact (hg i hi).bside s hn
  · intro he s hs
    obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero hs
    exact (hg i hi).xside he s hn

lemma Level.fill (hf : Level v u a (n+1) f) (hn : 0 < n) (hc : ∀ s, diff f s = 0)
    (ha : ∀ q, a ≤ deg q → Admissible v q (wt v q u) n) :
    ∃ g, Level v u a n g ∧ ∀ s, diff g s = f s := by
  classical
  let T := univ.biUnion (fun s => (f s).coeff.support)
  have ht (s : Face d) (q : Zvec d) (h : (f s).coeff q ≠ 0) : q ∈ T :=
    mem_biUnion.mpr ⟨s,mem_univ _,Finsupp.mem_support_iff.mpr h⟩
  have ex (p : Zvec d) : ∃ g : Face d → K, inDegree n g ∧
      (∀ s, g s ≠ 0 → a ≤ deg p ∧ allowed v p (wt v p u) n s) ∧
      ∀ s, diff g s = (f s).coeff p := by
    have hn' : n+1 ≠ 1 := by omega
    have hp (s) (hs : (f s).coeff p ≠ 0) : a ≤ deg p ∧ good v p (wt v p u) s := by
      simpa only [if_neg hn'] using hf.spec s p hs
    by_cases he : a ≤ deg p
    · have hz (s) (hs : (f s).coeff p ≠ 0) : f s ≠ 0 := by intro h;simp [h] at hs
      obtain ⟨g,hg,hk,hd⟩ := mixed_fill (K:=K) (f:=fun s => (f s).coeff p) (ha _ he)
        (fun s h => (hp s h).2)
        (fun s h => ⟨hf.xside hn' s (hz s h), hf.bside s (hz s h)⟩)
        (fun s h => hf.size s (hz s h)) (by intro s; rw [← cf_diff,hc];simp)
      exact ⟨g,hg,fun s h => ⟨he,hk s h⟩,hd⟩
    refine ⟨0,by simp [inDegree],by simp,?_⟩
    intro s
    rw [show (f s).coeff p = 0 from by_contra fun h => he (hp s h).1]
    simp [diff_apply]
  choose g hg ha' he using ex
  let y (s : Face d) : LR d K := ∑ p ∈ T, AddMonoidAlgebra.single p (g p s)
  have cy (s : Face d) (p : Zvec d) :
      (y s).coeff p = if p ∈ T then g p s else 0 := by
    simp [y,AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single,
      Finsupp.finsetSum_apply,Finsupp.single_apply]
  have hz (s : Face d) (hs : y s ≠ 0) : ∃ p, g p s ≠ 0 := by
    by_contra! h
    apply hs
    ext p
    simp [cy,h]
  refine ⟨y,⟨?_,?_,?_,?_⟩,?_⟩
  · intro s hs
    obtain ⟨p,hp⟩ := hz s hs
    exact hg p s hp
  · intro s hs
    obtain ⟨p,hp⟩ := hz s hs
    exact (ha' _ _ hp).2.1
  · intro h s hs
    obtain ⟨p,hp⟩ := hz s hs
    have hx := (ha' _ _ hp).2.2
    rw [if_neg h] at hx
    exact hx.1
  · intro s p hp
    rw [cy] at hp
    split at hp
    · obtain ⟨h,_,hx⟩ := ha' _ _ hp
      refine ⟨h,?_⟩
      split at hx <;> split <;> first | assumption | contradiction | exact hx.2
    contradiction
  · intro s
    ext p
    rw [cf_diff]
    by_cases hp : p ∈ T
    · simp only [cy,hp,if_true,he]
    · rw [show (f s).coeff p = 0 from by_contra fun h => hp (ht s p h)]
      simp [diff_apply,cy,hp]

end LexCore

-- In the horizontal direction take the exterior product with the list of generators.
-- The Koszul order is the number of indices absent from the subset. The
-- vertical differential is the face coboundary. These two operations commute.
namespace LexCore
open Finset

variable {d n r : ℕ} {K : Type} [Field K] {v : Nvec d} {u a : ℤ}
variable {I : Type} [LinearOrder I] {R : Type} [CommRing R]
abbrev Grid (I : Type) (d : ℕ) (R : Type) := Finset I → Face d → R

def horiz (F : I → R) (z : Grid I d R) (t : Finset I) (s : Face d) : R :=
  extMul F (fun w => z w s) t

def vert (z : Grid I d R) (t : Finset I) := diff (z t)

def scale (c : R) (z : Grid I d R) : Grid I d R := fun t s => c * z t s

lemma h_sq (F : I → R) (z : Grid I d R) : horiz F (horiz F z) = 0 :=
  funext fun t => funext fun _ => extMul_sq _ _ t

omit [LinearOrder I] in
lemma v_sq (z : Grid I d R) : vert (vert z) = 0 :=
  funext fun t => funext fun s => diff_sq (z t) s

lemma hv (F : I → R) (z : Grid I d R) : horiz F (vert z) = vert (horiz F z) := by
  funext t s
  simp only [horiz,vert,diff_apply,extMul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma h_sub (F : I → R) (z w : Grid I d R) :
    horiz F (z-w) = horiz F z - horiz F w := by
  funext t s
  simp [horiz,extMul,mul_sub,sum_sub_distrib]

omit [LinearOrder I] in
lemma v_sub (z w : Grid I d R) : vert (z-w) = vert z - vert w :=
  funext fun t => funext fun s => diff_sub (z t) (w t) s

omit [LinearOrder I] in
lemma v_scale (c : R) (z : Grid I d R) : vert (scale c z) = scale c (vert z) := by
  funext t s
  simp only [vert,diff_apply,scale,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [LinearOrder I] in
@[simp] lemma v_zero : vert (0 : Grid I d R) = 0 := by
  funext t s
  simp [vert,diff_apply]

@[simp] lemma h_zero (F : I → R) : horiz F (0 : Grid I d R) = 0 := by
  funext t s
  simp [horiz,extMul]

variable [Fintype I]

def hom (e : I → R) (f : Finset I → R) (t : Finset I) :=
  ∑ i, e i * takeOut i f t

lemma hom_identity (F e : I → R) (f : Finset I → R) (t : Finset I) :
    extMul F (hom e f) t + hom e (extMul F f) t = (∑ i, e i * F i) * f t := by
  have hr : extMul F (hom e f) t = ∑ i, e i * extMul F (takeOut i f) t := by
    simp only [extMul,hom,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [hr,hom,← sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_add, extMul_takeOut,mul_assoc]

def H (e : Face d → I → R) (z : Grid I d R) (t : Finset I) (s : Face d) :=
  hom (e s) (fun w => z w s) t

def E (b : Face d → R) (z : Grid I d R) (t : Finset I) (s : Face d) :=
  b s * z t s

lemma he_id {F : I → R} {e : Face d → I → R} {b : Face d → R} {c : R}
    (h : ∀ s, mixed s → (∑ i, e s i * F i) + b s * c = 1)
    (z : Grid I d R) (hz : ∀ t, Covers mixed (z t)) :
    horiz F (H e z) + H e (horiz F z) = z - E b (scale c z) := by
  funext t s
  change extMul F (hom (e s) (fun w => z w s)) t + hom (e s)
    (extMul F (fun w => z w s)) t = z t s - b s * (c * z t s)
  rw [hom_identity]
  by_cases hs : z t s = 0
  · simp [hs]
  have ht := h s (hz t s hs)
  linear_combination z t s * ht

lemma he_pair {F : I → R} {e : Face d → I → R} {b : Face d → R} {c : R}
    (h : ∀ s, mixed s → (∑ i, e s i * F i) + b s * c = 1)
    {z w : Grid I d R} (hz : ∀ t, Covers mixed (z t)) (hw : ∀ t, Covers mixed (w t))
    (h0 : horiz F z = 0) (h1 : horiz F w = scale c z) :
    horiz F (H e z + E b w) = z ∧ horiz F (H e w) = w - scale c (H e z + E b w) := by
  have ha := he_id h z hz
  have hd := he_id h w hw
  rw [h0,show H e 0 = 0 by ext; simp [H,hom,takeOut],add_zero] at ha
  rw [h1] at hd
  constructor
  · have hdist : horiz F (H e z + E b w) = horiz F (H e z) + E b (horiz F w) := by
      funext t s
      simp only [horiz,extMul,Pi.add_apply,E,mul_add,sum_add_distrib,mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    rw [hdist,h1,ha,sub_add_cancel]
  · have hm : H e (scale c z) = scale c (H e z) := by
      funext t s
      simp only [H,hom,scale,mul_sum]
      apply sum_congr rfl
      intro i _
      unfold takeOut
      split <;> ring
    rw [hm] at hd
    rw [eq_sub_of_add_eq hd]
    funext t s
    simp only [scale,E,Pi.sub_apply,Pi.add_apply]
    ring

omit [LinearOrder I]

structure Box (v : Nvec d) (u a : ℤ) (r n : ℕ) (z : Grid I d (LR d K)) : Prop where
  lev : ∀ t, Level v u a n (z t)
  col : ∀ t s, z t s ≠ 0 → t.card + r = Fintype.card I

variable {z w : Grid I d (LR d K)} {F : I → LR d K} {δ : ℤ}

lemma box_zero : Box v u a r n (0 : Grid I d (LR d K)) :=
  ⟨fun _ => level_zero,by simp⟩

lemma Box.sub (hz : Box v u a r n z) (hw : Box v u a r n w) :
    Box v u a r n (z-w) := by
  refine ⟨fun t => (hz.lev t).sub (hw.lev t),?_⟩
  intro t s hs
  by_cases h : z t s = 0
  · exact hw.col t s (by simpa [h] using hs)
  exact hz.col t s h

lemma Box.add (hz : Box v u a r n z) (hw : Box v u a r n w) :
    Box v u a r n (z+w) := by
  simpa using hz.sub ((box_zero (r:=r)).sub hw)

lemma Box.mixed (hz : Box v u a r n z) (hn : n ≠ 1) : ∀ t, Covers mixed (z t) :=
  fun t s hs => ⟨(hz.lev t).xside hn s hs,(hz.lev t).bside s hs⟩

lemma Box.fill (hz : Box v u a r (n+1) z) (hn : 0 < n) (hc : vert z = 0)
    (ha : ∀ q, a ≤ deg q → Admissible v q (wt v q u) n) :
    ∃ g, Box v u a r n g ∧ vert g = z := by
  classical
  have ex (t : Finset I) : ∃ g, Level v u a n g ∧ (∀ s, diff g s = z t s) ∧
      (∀ s, g s ≠ 0 → t.card + r = Fintype.card I) := by
    by_cases h : t.card + r = Fintype.card I
    · obtain ⟨g,hg,hge⟩ := (hz.lev t).fill hn (fun s => congrFun (congrFun hc t) s) ha
      exact ⟨g,hg,hge,fun _ _ => h⟩
    refine ⟨0,level_zero,?_,by simp⟩
    intro s
    rw [show z t s = 0 from by_contra fun e => h (hz.col t s e)]
    simp [diff_apply]
  choose g hg hc' hcol using ex
  exact ⟨g,⟨hg,hcol⟩,funext fun t => funext (hc' t)⟩

end LexCore

-- Track degree, twist, Koszul order and face cardinality through each operation.
namespace LexCore
open Finset
variable {d n r : ℕ} {K : Type} [Field K] {v : Nvec d} {u a δ : ℤ}
  {I : Type} [Fintype I] {z w : Grid I d (LR d K)} {F : I → LR d K}

lemma Box.of_terms
    (hs : ∀ t s, z t s ≠ 0 → s.card = n ∧ t.card + r = Fintype.card I ∧
      hasB s ∧ (n ≠ 1 → hasX s))
    (ho : ∀ t s, OK v u a (if n = 1 then ∅ else s) (z t s)) :
    Box v u a r n z :=
  ⟨fun t => ⟨fun s h => (hs t s h).1,fun s h => (hs t s h).2.2.1,
    fun hn s h => (hs t s h).2.2.2 hn,ho t⟩,fun t s h => (hs t s h).2.1⟩

lemma Box.vert (hz : Box v u a r n z) (hn : n ≠ 1) :
    Box v u a r (n+1) (vert z) := by
  apply Box.of_terms
  · intro t s hs
    rw [LexCore.vert,diff_apply] at hs
    obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hs
    have hne := right_ne_zero_of_mul he
    have hm := hz.mixed hn t _ hne
    have hsc := (hz.lev t).size _ hne
    have hc := card_erase_add_one hi
    refine ⟨hc.symm.trans (congrArg (·+1) hsc),hz.col _ _ hne,?_,?_⟩
    · by_contra h; exact noB_down (erase_subset i s) h hm.2
    · intro _
      obtain ⟨j,hj⟩ := hm.1
      exact ⟨j,mem_of_mem_erase hj⟩
  · intro t s
    rw [LexCore.vert,diff_apply]
    by_cases h : n = 0
    · subst n
      apply okSum
      intro i hi
      have he := (hz.lev t).spec (s.erase i)
      have h0 : z t (s.erase i) = 0 := by
        by_contra h'
        have hc := card_eq_zero.mp ((hz.lev t).size _ h')
        have hb := (hz.lev t).bside _ h'
        simp [hc,hasB] at hb
      erw [h0,mul_zero]
      exact okZero
    rw [if_neg (by omega : n+1 ≠ 1)]
    apply okSum
    intro i _
    have he := (hz.lev t).spec (s.erase i)
    rw [if_neg hn] at he
    exact (he.up (erase_subset i s)).sign _ _

variable [LinearOrder I]

lemma Box.horiz (hz : Box v u a (r+1) n z) (hF : ∀ i, OK v 1 δ ∅ (F i)) :
    Box v (1+u) (δ+a) r n (horiz F z) := by
  apply Box.of_terms
  · intro t s hs
    obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hs
    have hne := right_ne_zero_of_mul he
    have hc := hz.col _ _ hne
    have := card_erase_add_one hi
    exact ⟨(hz.lev _).size s hne,by omega,(hz.lev _).bside s hne,
      fun hn => (hz.lev _).xside hn s hne⟩
  · intro t s
    unfold LexCore.horiz extMul
    apply okSum
    intro i _
    rw [mul_assoc]
    exact (((hF i).up (empty_subset _)).mul ((hz.lev _).spec _)).sign _ _

lemma Box.H {e : Face d → I → LR d K} (hz : Box v u a r n z) (hn : n ≠ 1)
    (he : ∀ s, LexCore.mixed s → ∀ i, OK v (-1) (-δ) s (e s i)) :
    Box v (-1+u) (-δ+a) (r+1) n (H e z) := by
  apply Box.of_terms
  · intro t s hs
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hs
    have ht := right_ne_zero_of_mul hi
    unfold takeOut at ht
    split at ht
    next => contradiction
    next h =>
      have hne := right_ne_zero_of_mul ht
      have hc := hz.col _ _ hne
      rw [card_insert_of_notMem h] at hc
      exact ⟨(hz.lev _).size s hne,by omega,(hz.lev _).bside s hne,
        fun hn' => (hz.lev _).xside hn' s hne⟩
  · intro t s
    rw [if_neg hn]
    unfold LexCore.H hom
    apply okSum
    intro i _
    unfold takeOut
    split
    · simp
    dsimp only
    by_cases h : z (insert i t) s = 0
    · simp [h]
    have ho := (hz.lev (insert i t)).spec s
    rw [if_neg hn] at ho
    exact (he s (hz.mixed hn _ s h) i).mul (ho.sign _ _)

omit [LinearOrder I] in
lemma Box.E {b : Face d → LR d K} (hz : Box v u a r n z) (hn : n ≠ 1)
    (he : ∀ s, LexCore.mixed s → OK v 0 (-δ) s (b s)) :
    Box v u (-δ+a) r n (E b z) := by
  apply Box.of_terms
  · intro t s hs
    have h := right_ne_zero_of_mul hs
    exact ⟨(hz.lev _).size s h,hz.col _ _ h,(hz.lev _).bside s h,
      fun hn' => (hz.lev _).xside hn' s h⟩
  · intro t s
    rw [if_neg hn]
    unfold LexCore.E
    by_cases h : z t s = 0
    · simp [h]
    have ho := (hz.lev t).spec s
    rw [if_neg hn] at ho
    simpa only [zero_add] using (he s (hz.mixed hn _ s h)).mul ho

end LexCore

-- Each mixed face has a local unit relation. The extra coefficient y has
-- twist zero and permits simultaneous descent of a relation with a distinguished
-- generator c. Taking c = 0 gives ordinary membership in the reduction.
namespace LexCore
open Finset
variable {d n r : ℕ} {K : Type} [Field K] {v : Nvec d} {u a δ : ℤ} {j : Fin d}
  {I : Type} [LinearOrder I] [Fintype I] {z w : Grid I d (LR d K)} {F : I → LR d K}
  {c : LR d K}

structure Units (v : Nvec d) (δ : ℤ) (F : I → LR d K) (c : LR d K) where
  e : Face d → I → LR d K
  y : Face d → LR d K
  pos : ∀ i, OK v 1 δ ∅ (F i)
  inv : ∀ s, mixed s → ∀ i, OK v (-1) (-δ) s (e s i)
  aux : ∀ s, mixed s → OK v 0 (-δ) s (y s)
  law : ∀ s, mixed s → (∑ i, e s i * F i) + y s * c = 1

omit [LinearOrder I] [Fintype I] in
lemma step_scale (c : LR d K) (z w : Grid I d (LR d K)) :
    vert (0 - (z - scale c w)) = scale c (vert w) - vert z := by
  rw [v_sub,v_zero,v_sub,v_scale,zero_sub,neg_sub]

omit [LinearOrder I] in
lemma box_above (hz : Box v u a r n z) (hr : Fintype.card I < r) : z = 0 := by
  funext t s
  exact by_contra fun he => by have := hz.col t s he; omega

set_option maxHeartbeats 800000 in
lemma descend (data : Units v δ F c) (hf : First v j)
    (hu : u = 1-r) (ha : r+1 = d → d ≤ Fintype.card I → -δ+a > (-1+u) + j.val - d)
    (future : ∀ m : ℕ, r+m+1 = d → d ≤ Fintype.card I → -(m+1:ℤ)*δ+a > (-(m+1:ℤ)+u) + j.val - d)
    (hz : Box v u a r (r+2) z) (hw : Box v (-1+u) a (r+1) (r+2) w)
    (hzv : vert z = 0) (hwv : vert w = 0)
    (hzh : horiz F z = 0) (hwh : horiz F w = scale c z)
    (fuel : ℕ) (hff : Fintype.card I < r+fuel) :
    ∃ l, Box v (-1+u) (-δ+a) (r+1) (r+1) l ∧ vert (horiz F l) = z := by
  induction fuel generalizing r z w u a with
  | zero =>
    rw [box_above hz (by omega)]
    exact ⟨0,box_zero,by simp⟩
  | succ m ih =>
    let A := H data.e z + E data.y w
    let B := H data.e w
    have hA : Box v (-1+u) (-δ+a) (r+1) (r+2) A :=
      (hz.H (by omega) data.inv).add (hw.E (by omega) data.aux)
    have hB : Box v (-1+(-1+u)) (-δ+a) (r+2) (r+2) B :=
      hw.H (by omega) data.inv
    have hAB : horiz F A = z ∧ horiz F B = w - scale c A :=
      he_pair data.law (hz.mixed (by omega)) (hw.mixed (by omega)) hzh hwh
    by_cases hsize : Fintype.card I < r+1
    · have ze : z = 0 := by rw [← hAB.1,box_above hA hsize,h_zero]
      exact ⟨0,box_zero,by rw [ze,h_zero,v_zero]⟩
    have hnew : ∀ l : ℕ, r+1+l+1 = d → d ≤ Fintype.card I →
        -(l+1:ℤ)*δ+(-δ+a) > (-(l+1:ℤ)+(-1+u)) + j.val - d := by
      intro l hl hi
      have h := future (l+1) (by omega) hi
      push_cast at h
      linarith
    obtain ⟨k,hk,hke⟩ := ih (r:=r+1) (u:=-1+u) (a:=-δ+a)
      (z:=vert A) (w:=0 - vert B) (by omega)
      (by intro ht hi; have := hnew 0 (by omega) hi;norm_num at this;linarith)
      hnew (hA.vert (by omega)) (box_zero.sub (hB.vert (by omega)))
      (v_sq _) (by rw [v_sub,v_zero,v_sq,sub_zero])
      (by rw [hv,hAB.1,hzv])
      (by rw [h_sub,h_zero,hv,hAB.2,v_sub,hwv,v_scale,zero_sub,zero_sub,neg_neg]) (by omega)
    have hh := hk.horiz data.pos
    rw [show 1+(-1+(-1+u)) = -1+u by ring,show δ+(-δ+(-δ+a)) = -δ+a by ring] at hh
    have hl : ∀ q, -δ+a ≤ deg q → Admissible v q (wt v q (-1+u)) (r+1) := by
      intro q hq
      apply weights_ok (by omega) (by omega)
      intro he hn ht
      exact (ha he (by omega)).not_ge (hq.trans (top_bound hf hn ht))
    obtain ⟨l,hl',hle⟩ := (hA.sub hh).fill (by omega) (by rw [v_sub,hke,sub_self]) hl
    exact ⟨l,hl',by rw [← hv,hle,h_sub,h_sq,sub_zero,hAB.1]⟩

end LexCore

-- Represent a global coefficient on the B vertices, with zero on the X side.
-- The full generator subset corresponds to Koszul order zero.
namespace LexCore
open Finset
variable {d n r : ℕ} {K : Type} [Field K] {v : Nvec d} {u a δ : ℤ} {j : Fin d}
  {I : Type} [LinearOrder I] [Fintype I] {R : Type} [CommRing R]
  {z w : Grid I d (LR d K)} {F : I → LR d K} {c : LR d K}

open Classical in
def base (z : R) (s : Face d) : R := if s.card = 1 ∧ hasB s then z else 0

lemma base_level {p : LR d K} (hp : OK v u a ∅ p) :
    Level v u a 1 (base p) := by
  classical
  refine ⟨?_,?_,by simp,?_⟩
  · intro s hs
    by_contra h
    simp [base,h] at hs
  · intro s hs
    by_contra h
    simp [base,h] at hs
  · intro s
    simp only [base,if_true]
    split <;> first | exact hp | exact okZero

lemma diff_base_pure (p : R) (s : Face d) (hs : ¬mixed s) : diff (base p) s = 0 := by
  classical
  by_cases hb : hasB s
  · have hx : initial d s := noX_iff.mp fun h => hs ⟨h,hb⟩
    let e := fun t : Face d => if t = ∅ then p else 0
    have he (t : Face d) (ht : t ⊆ s) : base p t = diff e t := by
      by_cases h : t.card = 1
      · obtain ⟨i,rfl⟩ := card_eq_one.mp h
        have hn : hasB ({i} : Face d) := by
          rcases vertex i with ⟨k,rfl⟩|⟨k,rfl⟩|rfl
          · exact (hx k k.isLt (ht (mem_singleton_self _))).elim
          · exact .inl ⟨k,mem_singleton_self _⟩
          · exact .inr (mem_singleton_self _)
        simp [base,hn,diff_apply,e,sg,filter_singleton]
      simp only [base,h,false_and,if_false,diff_apply]
      symm
      apply sum_eq_zero
      intro i hi
      have hn : t.erase i ≠ ∅ := by
        intro hz
        have h' := card_erase_add_one hi
        rw [hz,card_empty] at h'
        omega
      unfold e
      erw [if_neg hn,mul_zero]
    rw [← diff_sq e s,diff_apply,diff_apply]
    exact sum_congr rfl fun i _ => congrArg _ (he _ (erase_subset i s))
  rw [diff_apply]
  exact sum_eq_zero fun i _ => by
    have ht : ¬hasB (s.erase i) := noB_down (erase_subset i s) hb
    unfold base
    erw [if_neg (fun h => ht h.2),mul_zero]

lemma Db_level {p : LR d K} (hp : OK v u a ∅ p) : Level v u a 2 (diff (base p)) := by
  have hm : Covers (@mixed d) (diff (base p)) :=
    fun s hs => by_contra fun h => hs (diff_base_pure _ _ h)
  refine ⟨?_,fun s h => (hm s h).2, fun _ s h => (hm s h).1,?_⟩
  · intro s hs
    rw [diff_apply] at hs
    obtain ⟨i,hi,h⟩ := exists_ne_zero_of_sum_ne_zero hs
    exact (card_erase_add_one hi).symm.trans
      (congrArg (·+1) ((base_level hp).size _ (right_ne_zero_of_mul h)))
  · intro s
    rw [diff_apply]
    apply okSum
    intro i _
    rw [if_neg (by decide : 2 ≠ 1)]
    apply OK.sign
    unfold base
    split
    · exact hp.up (empty_subset _)
    exact okZero

lemma one_equal {p q : Face d → R} (i : Fin d) (hd : inDegree 1 (p-q))
    (hh : Covers hasB (p-q)) (he : diff p = diff q) : p = q := by
  have h : takeOut (x i) (p-q) = 0 := by
    funext t
    rw [takeOut]
    split
    · rfl
    next h =>
      have hz : (p-q) (insert (x i) t) = 0 := by
        by_contra hn
        have ht := hd _ hn
        erw [card_insert_of_notMem h] at ht
        have ht' : t = ∅ := card_eq_zero.mp (by omega)
        subst t
        have hb := hh _ hn
        simp [hasB] at hb
      erw [hz,mul_zero]
      rfl
  have hc : extMul (fun _ => 1) (p-q) = 0 := by
    funext s
    change diff (p-q) s = 0
    rw [diff_sub,he,sub_self]
  apply sub_eq_zero.mp
  funext s
  have hr := extMul_takeOut (fun _ => 1) (x i) (p-q) s
  rw [h,hc] at hr
  simpa [extMul,takeOut] using hr.symm

def roof (f : Face d → R) (t : Finset I) := if t = univ then f else 0

lemma roof_box {p : Face d → LR d K} (hp : Level v u a n p) :
    Box v u a 0 n (roof p : Grid I d (LR d K)) := by
  constructor
  · intro t
    unfold roof
    split
    · exact hp
    exact level_zero
  · intro t s hs
    by_cases h : t = univ
    · simp [h]
    simp [roof,h] at hs

lemma roof_h (F : I → R) (f : Face d → R) : horiz F (roof f) = 0 := by
  funext t s
  apply sum_eq_zero
  intro i _
  have hn : t.erase i ≠ univ := by
    intro h
    exact notMem_erase i t (by rw [h]; exact mem_univ _)
  simp [roof,hn]

lemma roof_v (f : Face d → R) :
    vert (roof f : Grid I d R) = roof (diff f) := by
  funext t s
  simp only [vert,roof]
  split
  · rfl
  simp [diff_apply]

lemma full_eval (hz : Box v u a 0 n z) : z = roof (z univ) := by
  funext t s
  by_cases h : t = univ
  · simp [roof,h]
  have he : z t s = 0 := by
    by_contra hh
    exact h (eq_univ_of_card t (by simpa using hz.col t s hh))
  simp [roof,h,he]

end LexCore

-- Identify order one with signed lists of coefficients. Evaluate the descent
-- at order zero to obtain a global linear combination of the generators.
namespace LexCore
open Finset
variable {d n r : ℕ} {K : Type} [Field K] {v : Nvec d} {u a δ : ℤ} {j : Fin d}
  {I : Type} [LinearOrder I] [Fintype I] {R : Type} [CommRing R]
  {z w : Grid I d (LR d K)} {F : I → LR d K} {c : LR d K}

def row (p : I → LR d K) (t : Finset I) (s : Face d) : LR d K :=
  ∑ i, if t = univ.erase i then sg (univ : Finset I) i * base (p i) s else 0

lemma row_eq (p : I → LR d K) (i : I) (s : Face d) :
    row p (univ.erase i) s = sg (univ : Finset I) i * base (p i) s := by
  rw [row,sum_eq_single i,if_pos rfl]
  · intro k _ hki
    rw [if_neg]
    intro he
    have h : i ∈ (univ : Finset I).erase k := by simp [hki.symm]
    rw [← he] at h
    exact notMem_erase _ _ h
  simp

lemma row_ne {p : I → LR d K} {t : Finset I} {s : Face d}
    (h : row p t s ≠ 0) : ∃ i, t = univ.erase i := by
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases he : t = univ.erase i
  · exact ⟨i,he⟩
  simp [he] at hi

lemma row_box {p : I → LR d K} (hp : ∀ i, OK v u a ∅ (p i)) :
    Box v u a 1 1 (row p) := by
  apply Box.of_terms
  · intro t s hs
    obtain ⟨i,rfl⟩ := row_ne hs
    rw [row_eq] at hs
    have h := right_ne_zero_of_mul hs
    exact ⟨(base_level (hp i)).size _ h,by simpa using card_erase_add_one (mem_univ i),
      (base_level (hp i)).bside _ h,by simp⟩
  intro t s
  by_cases h : row p t s = 0
  · rw [h];exact okZero
  obtain ⟨i,rfl⟩ := row_ne h
  rw [row_eq]
  exact ((base_level (hp i)).spec _).sign _ _

lemma row_D {p : I → LR d K} (hp : ∀ i, OK v u a ∅ (p i)) :
    Box v u a 1 2 (vert (row p)) := by
  have he (i : I) (s : Face d) : vert (row p) (univ.erase i) s =
      sg (univ : Finset I) i * diff (base (p i)) s := by
    simp only [vert,diff_apply,row_eq,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hw (t : Finset I) (s : Face d) (h : vert (row p) t s ≠ 0) :
      ∃ i, t = univ.erase i := by
    rw [vert,diff_apply] at h
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
    exact row_ne (right_ne_zero_of_mul hi)
  apply Box.of_terms
  · intro t s hs
    obtain ⟨i,rfl⟩ := hw _ _ hs
    rw [he] at hs
    have h := right_ne_zero_of_mul hs
    exact ⟨(Db_level (hp i)).size _ h,by simpa using card_erase_add_one (mem_univ i),
      (Db_level (hp i)).bside _ h,fun h' => (Db_level (hp i)).xside h' _ h⟩
  intro t s
  by_cases h : vert (row p) t s = 0
  · rw [h];exact okZero
  obtain ⟨i,rfl⟩ := hw _ _ h
  rw [he]
  exact ((Db_level (hp i)).spec _).sign _ _

lemma row_h {p : I → LR d K} (hp : ∀ i, OK v u a ∅ (p i))
    (hF : ∀ i, OK v 1 δ ∅ (F i)) :
    horiz F (row p) = roof (base (∑ i, p i * F i)) := by
  rw [full_eval ((row_box hp).horiz hF)]
  congr 1
  funext s
  simp only [horiz,extMul,row_eq,base]
  split
  · exact sum_congr rfl fun i _ => by
      linear_combination (p i * F i) * sg_sq (R:=LR d K) univ i
  simp

lemma roof_out {p : LR d K} (hi : Fin d) (hp : OK v 1 a ∅ p)
    (hF : ∀ i, OK v 1 δ ∅ (F i))
    (hl : Box v 0 (a-δ) 1 1 z)
    (he : vert (horiz F z) = roof (diff (base p))) :
    ∃ P : I → LR d K, (∀ i, OK v 0 (a-δ) ∅ (P i)) ∧ ∑ i, P i * F i = p := by
  have hh := hl.horiz hF
  rw [add_zero,show δ+(a-δ) = a by ring] at hh
  have hs := (hh.lev univ).sub (base_level hp)
  have h : horiz F z univ = base p := by
    apply one_equal hi hs.size hs.bside
    have := congrFun he (univ : Finset I)
    simpa only [vert,roof,if_true] using this
  let s : Face d := {star d}
  refine ⟨fun i => sg (univ : Finset I) i * z (univ.erase i) s,
    fun i => ((hl.lev _).spec _).sign _ _,?_⟩
  have hs' : base p s = p := by simp [base,s,hasB]
  rw [← hs',← h,horiz,extMul]
  exact sum_congr rfl fun i _ => by ring

def cut (δ : ℤ) (j : Fin d) : ℤ := (d:ℤ)*(δ-2)+j.val+2

lemma generate (data : Units v δ F c) (hf : First v j)
    (ha : d ≤ Fintype.card I → cut δ j ≤ a)
    {p : LR d K} (hp : OK v 1 a ∅ p)
    (hw : ∃ P : I → LR d K, (∀ i, OK v 0 a ∅ (P i)) ∧ ∑ i, P i * F i = c*p) :
    ∃ P : I → LR d K, (∀ i, OK v 0 (a-δ) ∅ (P i)) ∧ ∑ i, P i * F i = p := by
  obtain ⟨P,hP,hPe⟩ := hw
  have hcz : horiz F (vert (row P)) = scale c (roof (diff (base p))) := by
    rw [hv,row_h hP data.pos,hPe,roof_v]
    funext t s
    by_cases h : t = univ
    · simp only [roof,h,if_true,scale,diff_apply,mul_sum]
      apply sum_congr rfl
      intro i _
      unfold base
      split <;> ring
    simp [scale,roof,h]
  have hc : vert (roof (diff (base p)) : Grid I d (LR d K)) = 0 := by
    rw [← roof_v,v_sq]
  have htop (m : ℕ) (he : 0+m+1 = d) (hi : d ≤ Fintype.card I) :
      -(m+1:ℤ)*δ+a > (-(m+1:ℤ)+1) + j.val - d := by
    have hb := ha hi
    have hd : (m:ℤ)+1 = d := by omega
    rw [hd]
    unfold cut at hb
    linarith
  obtain ⟨l,hl,hle⟩ := descend data hf (u:=1) (r:=0) (a:=a) (by norm_num)
    (by intro he hi;have := htop 0 he hi;norm_num at this;linarith) htop
    (roof_box (Db_level hp)) (by simpa using row_D hP) hc (v_sq _) (roof_h _ _) hcz
    (Fintype.card I+1) (by omega)
  rw [neg_add_cancel,show -δ+a = a-δ by ring] at hl
  exact roof_out j hp data.pos hl hle

end LexCore

-- Hard excludes writing a cochain as a vertical boundary plus a horizontal
-- boundary, with the indicated degree bounds. Carry this property down from
-- the top Koszul order to order one.
namespace LexCore
open Finset
variable {d n r : ℕ} {K : Type} [Field K] {v : Nvec d} {u a δ : ℤ} {j : Fin d}
  {I : Type} [LinearOrder I] [Fintype I] {R : Type} [CommRing R]
  {z w : Grid I d (LR d K)} {F : I → LR d K} {c : LR d K}

def Hard (v : Nvec d) (δ : ℤ) (F : I → LR d K) (u a : ℤ) (r : ℕ)
    (z : Grid I d (LR d K)) : Prop :=
  ∀ l y, Box v u a r r l → Box v (-1+u) (-δ+a) (r+1) (r+1) y →
    z ≠ vert l + horiz F y

lemma hard_step (data : Units v δ F 0)
    (hz : Box v u a (r+1) (r+2) z) (h : Hard v δ F u a (r+1) z)
    {l : Grid I d (LR d K)} (hl : Box v u a (r+1) (r+1) l)
    (hv' : Box v u a (r+1) (r+2) (vert l))
    (he : horiz F z = vert (horiz F l)) : False := by
  let x := z - vert l
  have hx : Box v u a (r+1) (r+2) x := hz.sub hv'
  have hh : horiz F x = 0 := by rw [show x = z - vert l by rfl,h_sub,hv,he,sub_self]
  have hr := he_id data.law x (hx.mixed (by omega))
  have hp : horiz F (H data.e x) = x := by
    simpa [hh,show H data.e 0 = 0 by ext; simp [H,hom,takeOut],
      show scale 0 x = 0 by funext t s;simp [scale],
      show E (I:=I) data.y 0 = 0 by funext t s;simp [E]] using hr
  apply h _ _ hl (hx.H (by omega) data.inv)
  rw [hp,show x = z - vert l by rfl,add_sub_cancel]

lemma hard_down (data : Units v δ F 0) (hf : First v j) (hd : 2 ≤ δ)
    (hu : u = 1-(r+2:ℤ))
    (ha : a = cut δ j - 1 - (r+2:ℤ)*δ)
    (hz : Box v u a (r+2) (r+3) z) (hc : vert (horiz F z) = 0)
    (h : Hard v δ F u a (r+2) z) :
    ∃ y, Box v (1+u) (δ+a) (r+1) (r+2) y ∧ vert y = horiz F z ∧
      Hard v δ F (1+u) (δ+a) (r+1) y := by
  have hh := hz.horiz data.pos
  have hh' : vert (horiz F z) = 0 := hc
  have hh'' : ∀ q, δ+a ≤ deg q → Admissible v q (wt v q (1+u)) (r+2) := by
    intro q hq
    apply weights_ok (by omega) (by omega)
    intro he hn ht
    have hb := top_bound hf hn ht
    rw [ha] at hq
    have hd' : (r:ℤ)+2 = d := by omega
    rw [hd'] at hq
    unfold cut at hq
    linarith
  obtain ⟨y,hy,hye⟩ := hh.fill (by omega) hh' hh''
  refine ⟨y,hy,hye,?_⟩
  intro l w _ hw e
  rw [show -1+(1+u) = u by ring,show -δ+(δ+a) = a by ring] at hw
  apply hard_step data hz h hw (hw.vert (by omega))
  rw [← hye,e]
  funext t s
  change diff (vert l t + horiz F w t) s = _
  rw [diff_add,show diff (vert l t) s = 0 from diff_sq _ _,zero_add]
  rfl

lemma hard_one (data : Units v δ F 0) (hf : First v j) (hd : 2 ≤ δ)
    (hu : u = 1-(r+1:ℤ))
    (ha : a = cut δ j - 1 - (r+1:ℤ)*δ)
    (hz : Box v u a (r+1) (r+2) z)
    (hc : vert (horiz F z) = 0)
    (h : Hard v δ F u a (r+1) z) :
    ∃ y, Box v 0 (cut δ j - 1 - δ) 1 2 y ∧ vert (horiz F y) = 0 ∧
      Hard v δ F 0 (cut δ j - 1 - δ) 1 y := by
  induction r generalizing z u a with
  | zero =>
    norm_num at hu ha
    subst u a
    exact ⟨z,hz,hc,h⟩
  | succ r ih =>
    push_cast at hu ha
    have hu' : u = 1-(r+2:ℤ) := by omega
    have ha' : a = cut δ j - 1 - (r+2:ℤ)*δ := by rw [ha];ring
    obtain ⟨y,hy,hye,hh⟩ := hard_down data hf hd hu' ha' hz hc h
    exact ih (u:=1+u) (a:=δ+a) (by omega) (by rw [ha'];ring) hy
      (by rw [← hv,hye,h_sq]) hh

end LexCore

-- Place the extremal Laurent monomial on the full X face. Its differential
-- is mixed but has no mixed primitive of the required degree.
namespace LexCore
open Finset
variable {d n r : ℕ} {K : Type} [Field K] {v : Nvec d} {u a δ : ℤ} {j : Fin d}
  {I : Type} [LinearOrder I] [Fintype I] {R : Type} [CommRing R]
  {z w : Grid I d (LR d K)} {F : I → LR d K}

def peak (j : Fin d) (s : Face d) : LR d K :=
  if s = xs d then AddMonoidAlgebra.single (wtWitness j) 1 else 0

lemma peak_ne (s : Face d) (h : peak (K:=K) j s ≠ 0) : s = xs d := by
  by_contra hn
  simp [peak,hn] at h

lemma peak_level (j : Fin d) (δ : ℤ) :
    Level v (1-d) (cut δ j - 1 - d*δ) (d+1) (diff (peak (K:=K) j)) := by
  have ht (s : Face d) (hs : diff (peak (K:=K) j) s ≠ 0) :
      s.card = d+1 ∧ xs d ⊆ s := by
    rw [diff_apply] at hs
    obtain ⟨i,hi,he⟩ := exists_ne_zero_of_sum_ne_zero hs
    have e := peak_ne _ (right_ne_zero_of_mul he)
    have hsub := erase_subset i s
    have hc := card_erase_add_one hi
    exact ⟨hc.symm.trans (congrArg (·+1) ((congrArg Finset.card e).trans (cx d))),e ▸ hsub⟩
  refine ⟨fun s h => (ht s h).1,?_,fun _ s h => ⟨j,(ht s h).2 (mx j)⟩,?_⟩
  · intro s h
    by_contra hn
    have := card_le_card (sub_xs hn)
    rw [(ht s h).1,cx] at this
    omega
  · intro s
    rw [if_neg (by have := j.isLt;omega : d+1 ≠ 1)]
    by_cases h : diff (peak (K:=K) j) s = 0
    · rw [h];exact okZero
    rw [diff_apply]
    apply okSum
    intro i _
    apply OK.sign
    unfold peak
    split
    · apply okSingle
      · rw [witness_deg,cut];linarith
      have he (k : Fin d) := (ht s h).2 (mx k)
      exact ⟨fun k _ => .inl (he k),fun k _ => .inl (he k)⟩
    exact okZero

lemma peak_not (hf : First v j) (f : Face d → LR d K)
    (hl : Level v (1-d) a d f) (he : diff (peak j) = diff f) : False := by
  let q := wtWitness j
  let g := fun s => (peak (K:=K) j s - f s).coeff q
  have hd : d ≠ 1 := by have := hf.ge;omega
  have hg : Covers (good v q (wt v q (1-d))) g := by
    intro s hs
    by_cases h : s = xs d
    · subst s
      exact ⟨fun i _ => .inl (mx i),fun i _ => .inl (mx i)⟩
    have ho := hl.spec s
    rw [if_neg hd] at ho
    exact (ho q (by simpa [g,peak,h] using hs)).2
  have hc (s) : diff g s = 0 := by
    change diff (fun t : Face d => ((peak (K:=K) j - f) t).coeff q) s = 0
    rw [← cf_diff,diff_sub,he,sub_self]
    simp
  obtain ⟨k,hk,hke⟩ := all_negative_fill (witness_wt hf) hg hc
  have he' := hke (xs d) trivial
  have hz : diff k (xs d) = 0 := by
    rw [diff_apply]
    apply sum_eq_zero
    intro i hi
    have hs : k ((xs d).erase i) = 0 := by
      by_contra hn
      have hsub := erase_subset i (xs d)
      have hh' := good_xs_eq (noB_down hsub noB_xs) (hk _ hn) (witness_neg j)
      exact notMem_erase i (xs d) (by rw [hh'];exact hi)
    erw [hs,mul_zero]
  have hy : f (xs d) = 0 := by_contra fun hn => noB_xs (hl.bside _ hn)
  rw [hz] at he'
  simp [g,peak,hy,q,AddMonoidAlgebra.coeff_single] at he'

def peakGrid (I : Type) [DecidableEq I] (j : Fin d) (t : Finset I) : Face d → LR d K :=
  if t = ∅ then diff (peak j) else 0

lemma peak_box (he : Fintype.card I = d) (j : Fin d) (δ : ℤ) :
    Box v (1-d) (cut δ j - 1 - d*δ) d (d+1) (peakGrid (K:=K) I j) := by
  constructor
  · intro t
    by_cases h : t = ∅
    · simpa only [peakGrid,h,if_true] using peak_level (K:=K) (v:=v) j δ
    · simpa only [peakGrid,h,if_false] using
        (level_zero (K:=K) (v:=v) (u:=1-d) (a:=cut δ j - 1 - d*δ) (n:=d+1))
  · intro t s hs
    by_cases h : t = ∅
    · simp [h,he]
    simp [peakGrid,h] at hs

lemma peak_hard (he : Fintype.card I = d) (hf : First v j) :
    Hard v δ F (1-d) (cut δ j - 1 - d*δ) d (peakGrid I j) := by
  intro l y hl hy h
  rw [box_above hy (by omega),h_zero,add_zero] at h
  apply peak_not hf _ (hl.lev ∅)
  funext s
  simpa [peakGrid,vert] using congrFun (congrFun h ∅) s

lemma get_hard (he : Fintype.card I = d) (data : Units v δ F 0) (hf : First v j)
    (hd : 2 ≤ δ) : ∃ y, Box v 0 (cut δ j - 1 - δ) 1 2 y ∧ vert (horiz F y) = 0 ∧
      Hard v δ F 0 (cut δ j - 1 - δ) 1 y := by
  have hc : vert (peakGrid (K:=K) I j) = 0 := by
    funext t s
    by_cases ht : t = ∅
    · simpa only [vert,peakGrid,ht,if_true,Pi.zero_apply] using diff_sq (peak (K:=K) j) s
    simp [peakGrid,vert,diff_apply,ht]
  have hz := peak_box (K:=K) (v:=v) he j δ
  have hh := peak_hard (F:=F) (δ:=δ) he hf
  have hn : d-1+1 = d := by have := j.isLt;omega
  apply hard_one (r:=d-1) data hf hd (u:=1-d) (a:=cut δ j - 1 - d*δ)
    (by omega) (by rw [show ((d-1:ℕ):ℤ)+1 = d by omega])
    (by rw [show d-1+2 = d+1 by omega,hn];exact hz) (by rw [← hv,hc,h_zero])
  rwa [hn]

end LexCore

-- Identify a closed mixed cochain on pairs with the differential of a single
-- coefficient. The total degree resolves the last lex comparison.
namespace LexCore
open Finset
variable {d n r : ℕ} {K : Type} [Field K] {v : Nvec d} {u a δ : ℤ} {j : Fin d}
  {I : Type} [LinearOrder I] [Fintype I] {R : Type} [CommRing R]
  {z w : Grid I d (LR d K)} {F : I → LR d K}

lemma pure_two {f : Face d → R} (hf : inDegree 2 f) (hm : Covers mixed f)
    (hc : ∀ s, diff f s = 0) (i : Fin d) :
    ∃ p, f = diff (base p) := by
  let g := takeOut (x i) f
  have hg : diff g = f := by
    funext s
    have he := extMul_takeOut (fun _ => 1) (x i) f s
    have hz : extMul (fun _ => 1) f = 0 := funext hc
    rw [hz] at he
    simpa [g,diff,takeOut] using he
  let p := g {star d}
  have hs (s) (h : g s ≠ 0) : s.card = 1 ∧ hasB s := by
    unfold g takeOut at h
    split at h
    next => contradiction
    next hn =>
      have hz := right_ne_zero_of_mul h
      have hcard := hf _ hz
      erw [card_insert_of_notMem hn] at hcard
      refine ⟨by omega,?_⟩
      have h' := (hm _ hz).2
      simpa [hasB] using h'
  suffices g = base p by exact ⟨p,by rw [← this,hg]⟩
  funext s
  by_cases h : s.card = 1 ∧ hasB s
  · rw [base,if_pos h]
    obtain ⟨w,hw⟩ := card_eq_one.mp h.1
    subst s
    by_cases he : w = star d
    · rw [he]
    have ht : ¬mixed (insert (star d) {w}) := by
      intro h'
      obtain ⟨k,hk⟩ := h'.1
      have hkw : x k = w := by simpa using hk
      have hb := h.2
      subst w
      simp [hasB] at hb
    have heq : diff (g - base (d:=d) p) (insert (star d) {w}) = 0 := by
      rw [diff_sub,hg,diff_base_pure _ _ ht,
        show f (insert (star d) {w}) = 0 from by_contra (fun e => ht (hm _ e)),sub_zero]
    have hne : star d ∉ ({w} : Face d) := by simp [(Ne.symm he)]
    have hz : (g - base (d:=d) p) {star d} = 0 := by simp [base,hasB,p]
    erw [diff_apply,sum_insert hne,erase_insert hne,sum_singleton,erase_insert_of_ne (Ne.symm he),
      erase_singleton,hz,mul_zero,add_zero] at heq
    have h0 : (g - base (d:=d) p) {w} = 0 := by
      rw [← one_mul ((g - base (d:=d) p) {w}),← sg_sq (insert (star d) {w}) (star d),
        mul_assoc,heq,mul_zero]
    exact (sub_eq_zero.mp h0).trans (by rw [base,if_pos h])
  rw [base,if_neg h]
  exact by_contra fun e => h (hs _ e)

lemma pair_ok {p : LR d K} (hf : Level v 1 a 2 (diff (base p))) (i : Fin d) (w : V d)
    (hb : hasB {w}) : OK v 1 a (insert (x i) {w}) p := by
  have he : x i ≠ w := by rintro rfl; simp [hasB] at hb
  let s := insert (x i) ({w} : Face d)
  have hi : x i ∉ ({w} : Face d) := by simp [he]
  have hr : diff (base p) s = sg s (x i) * p := by
    unfold s
    erw [diff_apply,sum_insert hi,erase_insert hi,sum_singleton,erase_insert_of_ne he,
      erase_singleton]
    simp [base,hasB] at *
    grind
  have ho := hf.spec s
  rw [if_neg (by decide : 2 ≠ 1),hr] at ho
  have ht := ho.sign s (x i)
  rw [← mul_assoc,sg_sq,one_mul] at ht
  exact ht

lemma good_empty_iff {q h : Zvec d} :
    good v q h ∅ ↔ (∀ i, 0 ≤ q i) ∧ ∀ i, 0 ≤ h i := by
  simp [good]

lemma prefix_same {q : Zvec d} (v : Nvec d) (n : ℕ)
    (h : ∀ i : Fin d, i.val < n → q i = v i) : left v q 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [left,ih (fun i hi => h i (by omega))]
    split
    · rw [h _ (by simp)];ring
    rfl

lemma almost_lex {q : Zvec d} (hq : ∀ i, 0 ≤ q i)
    (hdeg : (∑ i, (v i:ℤ)) ≤ deg q)
    (hh : ∀ i : Fin d, i.val+1 < d → 0 ≤ wt v q 1 i) :
    ∀ i, 0 ≤ wt v q 1 i := by
  by_cases he : ∀ i, q i = v i
  · intro i
    simp [wt,prefix_same v i.val (fun j _ => he j),he i]
  push Not at he
  obtain ⟨i,hi⟩ := he
  let S := univ.filter fun i => q i ≠ v i
  have hn : S.Nonempty := ⟨i,by simp [S,hi]⟩
  let k := S.min' hn
  have hk : q k ≠ v k := (mem_filter.mp (min'_mem S hn)).2
  have hp (j) (hj : j < k) : q j = v j := by
    by_contra h
    exact hj.not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hr : left v q 1 k.val = 1 := prefix_same v _ hp
  have hlt : v k < q k := by
    by_contra! h
    have hneg : q k < v k := lt_of_le_of_ne h hk
    have hn' : ¬k.val+1 < d := by
      intro hl
      have := hh k hl
      rw [wt,hr,mul_one] at this
      omega
    apply hdeg.not_gt
    apply sum_lt_sum _ ⟨k,mem_univ _,hneg⟩
    intro j _
    rcases lt_or_eq_of_le (show j ≤ k by omega) with hj|rfl
    · exact (hp j hj).le
    exact h
  intro j
  rcases lt_trichotomy j k with hj|rfl|hj
  · exact hh j (by omega)
  · rw [wt,hr,mul_one];omega
  have hr' : left v q 1 j.val ≤ 0 := by
    apply left_nonpos (m:=k.val+1) hj j.isLt.le _ (fun t _ _ => hq t)
    rw [left_step,wt,hr,mul_one]
    omega
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hr').trans (hq j))

end LexCore

-- At degree cut - 1 the extremal class produces an element without a global
-- representation by the d generators at the prescribed coefficient degrees.
namespace LexCore
open Finset
variable {d n r : ℕ} {K : Type} [Field K] {v : Nvec d} {u a δ : ℤ} {j : Fin d}
  {I : Type} [LinearOrder I] [Fintype I] {F : I → LR d K}

lemma cut_ge (hf : First v j) (hd : 2 ≤ δ) : δ+1 ≤ cut δ j := by
  have hj := hf.ge
  have ht : (2:ℤ) ≤ d := by omega
  unfold cut
  nlinarith

lemma from_two (hf : First v j) (hd : (∑ i,(v i:ℤ)) ≤ a)
    {p : LR d K} (hl : Level v 1 a 2 (diff (base p))) : OK v 1 a ∅ p := by
  let k : Fin d := ⟨0,by have := j.isLt;omega⟩
  let l : Fin d := ⟨d-1,by have := j.isLt;omega⟩
  have hk : k.val = 0 := rfl
  have hl' : l.val = d-1 := rfl
  have hkj : k < j := by have := hf.ge;omega
  have hv := hf.prev k hkj
  intro q hq
  obtain ⟨ha,hx⟩ := pair_ok hl l (star d) (by simp [hasB]) q hq
  obtain ⟨_,hb⟩ := pair_ok hl k (b k) (by simp [hasB]) q hq
  refine ⟨ha,good_empty_iff.mpr ?_⟩
  have hn : ∀ i, 0 ≤ q i := by
    intro i
    by_contra! h
    by_cases e : i = k
    · subst i
      have hne : k ≠ l := by omega
      simpa [hv,hne] using hx.1 k h
    have ht := hb.1 i h
    simp [e] at ht
    have := ht.2
    omega
  refine ⟨hn,almost_lex hn (hd.trans ha) ?_⟩
  intro i hi
  by_contra! h
  have hne : i ≠ l := by omega
  have ht := hx.2 i h
  simp [hne] at ht
  have := ht.2
  omega

lemma missing (he : Fintype.card I = d) (data : Units v δ F 0)
    (hf : First v j) (hd : 2 ≤ δ) (hv : (∑ i,(v i:ℤ)) = δ) :
    ∃ p, OK v 1 (cut δ j - 1) ∅ p ∧
      ¬∃ P : I → LR d K, (∀ i, OK v 0 (cut δ j - 1 - δ) ∅ (P i)) ∧ ∑ i, P i * F i = p := by
  obtain ⟨y,hy,hc,hh⟩ := get_hard he data hf hd
  have hz := hy.horiz data.pos
  rw [add_zero,show δ+(cut δ j - 1 - δ) = cut δ j - 1 by ring] at hz
  obtain ⟨p,hp⟩ := pure_two (hz.lev univ).size
    (hz.mixed (by decide) univ) (fun s => congrFun (congrFun hc univ) s) j
  have hl := hz.lev univ
  rw [hp] at hl
  refine ⟨p,from_two hf (by have := cut_ge hf hd;omega) hl,?_⟩
  rintro ⟨P,hP,hpe⟩
  apply hard_step data hy hh (row_box hP) (row_D hP)
  rw [row_h hP data.pos,hpe,roof_v]
  exact (full_eval hz).trans (congrArg roof hp)

end LexCore

-- Pass between ordinary polynomials and elements of the Laurent algebra with
-- nonnegative exponents. Valid imposes the empty-face inequalities.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d : ℕ} {K : Type} [Field K] {v : Nvec d} {u a : ℤ} {j : Fin d}

abbrev Exp (d : ℕ) := Fin d →₀ ℕ

def zz (v : Nvec d) : Zvec d := fun i => v i

def ff (v : Nvec d) : Exp d := Finsupp.equivFunOnFinite.symm v

@[simp] lemma ffA (v : Nvec d) (i : Fin d) : ff v i = v i := by simp [ff]
@[simp] lemma ffB (m : Exp d) : ff m = m := Finsupp.equivFunOnFinite.symm_apply_apply m

lemma term_eq (v : Nvec d) : term v = monomial (ff v) (1:K) := by
  rw [term,prod_X_pow]
  congr 2
  ext i
  simp

def zmap (d : ℕ) : Exp d →+ Zvec d where
  toFun f := zz f
  map_zero' := by ext i; simp [zz]
  map_add' f g := by ext i; simp [zz]

def inc (K : Type) [Field K] (d : ℕ) : Poly d K →ₐ[K] LR d K :=
  AddMonoidAlgebra.mapDomainAlgHom K K (zmap d)

lemma zz_inj : Function.Injective (zz (d:=d)) := by
  intro a b h
  ext i
  simpa [zz] using congrFun h i

lemma zmap_inj (d : ℕ) : Function.Injective (zmap d) :=
  fun _ _ h => DFunLike.ext' (zz_inj h)

lemma inc_inj : Function.Injective (inc K d) :=
  AddMonoidAlgebra.mapDomain_injective (R:=K) (zmap_inj d)

lemma inc_mono (m : Exp d) (c : K) :
    inc K d (monomial m c) = AddMonoidAlgebra.single (zz m) c :=
  AddMonoidAlgebra.mapDomain_single (f:=zmap d) (a:=m) (r:=c)

lemma inc_term (v : Nvec d) :
    inc K d (term v) = AddMonoidAlgebra.single (zz v) 1 := by

  rw [term_eq,inc_mono]
  congr 2

lemma inc_coeff (p : Poly d K) (m : Exp d) :
    (inc K d p).coeff (zz m) = coeff m p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [inc_mono,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,coeff_monomial]
    have he : zz s = zz m ↔ s = m := (zmap_inj d).eq_iff
    simp only [he]
  | add p q hp hq => simp [hp,hq]

lemma deg_zz (v : Nvec d) : deg (zz v) = (∑ i, v i : ℕ) := by
  simp [deg,zz]

lemma deg_exp (m : Exp d) : deg (zz m) = m.degree := by
  rw [deg_zz,Finsupp.degree_eq_sum]

lemma OK_poly {p : LR d K} (hp : OK v u a ∅ p) : ∃ f, inc K d f = p := by
  classical
  let m := fun q : Zvec d => ff (fun i => (q i).toNat)
  refine ⟨∑ q ∈ p.coeff.support, monomial (m q) (p.coeff q),?_⟩
  rw [map_sum]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single p, Finsupp.sum]
  apply sum_congr rfl
  intro q hq
  have h := (good_empty_iff.mp (hp q (Finsupp.mem_support_iff.mp hq)).2).1
  rw [inc_mono,show zz (m q) = q by ext i;simp [m,zz,h]]

def Valid (v : Nvec d) (u a : ℤ) (p : Poly d K) : Prop := OK v u a ∅ (inc K d p)

lemma valid_iff (p : Poly d K) :
    Valid v u a p ↔ ∀ m ∈ p.support, a ≤ (m.degree:ℤ) ∧
      ∀ i, 0 ≤ wt v (zz m) u i := by
  constructor
  · intro hp m hm
    have ho := hp (zz m) (by rw [inc_coeff];exact mem_support_iff.mp hm)
    rw [deg_exp] at ho
    exact ⟨ho.1,(good_empty_iff.mp ho.2).2⟩
  intro h
  unfold Valid
  rw [p.as_sum,map_sum]
  apply okSum
  intro m hm
  rw [inc_mono]
  exact okSingle (q:=zz m) (by rw [deg_exp];exact (h m hm).1)
    (good_empty_iff.mpr ⟨fun i => Int.natCast_nonneg _,(h m hm).2⟩) _

lemma wt_zero_nonneg {q : Zvec d} (hq : ∀ i, 0 ≤ q i) : ∀ i, 0 ≤ wt v q 0 i := by
  intro i
  by_contra! he
  obtain ⟨_,k,_,hk⟩ := wt_low le_rfl (hq i) he
  exact hk.not_ge (hq k)

lemma valid_all (p : Poly d K) : Valid v 0 0 p :=
  (valid_iff _).mpr (fun m _ => ⟨by positivity, wt_zero_nonneg (fun _ => Int.natCast_nonneg _)⟩)

lemma valid_pow (n : ℕ) (p : Poly d K) :
    Valid v 0 n p ↔ p ∈ homogeneousMaximal d K ^ n := by
  rw [valid_iff,homogeneousMaximal,← idealOfVars,mem_pow_idealOfVars_iff]
  exact ⟨fun h m hm => by exact_mod_cast (h m hm).1,
    fun h m hm => ⟨by exact_mod_cast h m hm, wt_zero_nonneg (fun _ => Int.natCast_nonneg _)⟩⟩

lemma valid_mul {w b : ℤ} {p z : Poly d K} (hp : Valid v u a p) (hz : Valid v w b z) :
    Valid v (u+w) (a+b) (p*z) := by
  unfold Valid at *
  rw [map_mul]
  exact hp.mul hz

lemma valid_add {p z : Poly d K} (hp : Valid v u a p) (hz : Valid v u a z) :
    Valid v u a (p+z) := by
  unfold Valid at *
  rw [map_add]
  exact hp.add hz

lemma valid_zero : Valid v u a (0 : Poly d K) := by simp [Valid]

end LexCore

-- Recover the last degree-δ monomial from the board definition of a lex ideal.
-- At twist one the weight inequalities express the lex comparison with it.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ g n : ℕ} {K : Type} [Field K] {v a : Nvec d} {j : Fin d}
  {L : Ideal (Poly d K)}

def BasisSet (L : Ideal (Poly d K)) (δ : ℕ) : Set (Poly d K) :=
  {p | ∃ a : Nvec d, (∑ i, a i) = δ ∧ term a ∈ L ∧ p = term a}

structure Segment (L : Ideal (Poly d K)) (δ : ℕ) (v : Nvec d) : Prop where
  lex : IsLexSegment L δ
  degree : ∑ i, v i = δ
  last : ∀ a : Nvec d, (∑ i, a i) = δ → (term a ∈ L ↔ toLex v ≤ toLex a)

lemma finite_vec (d δ : ℕ) : {a : Nvec d | (∑ i, a i) = δ}.Finite := by
  have h := (Finsupp.finite_of_degree_eq (σ:=Fin d) δ).image (fun m : Exp d => (m : Nvec d))
  apply h.subset
  intro a ha
  exact ⟨ff a, by simpa [Finsupp.degree_eq_sum] using ha,by ext; simp⟩

lemma basis_finite (L : Ideal (Poly d K)) (δ : ℕ) : (BasisSet L δ).Finite := by
  apply ((finite_vec d δ).image (term (K:=K))).subset
  rintro p ⟨a,ha,_,rfl⟩
  exact ⟨a,ha,rfl⟩

lemma get_segment (hl : IsLexSegment L δ) (hne : L ≠ ⊥) : ∃ v, Segment L δ v := by
  classical
  let S := {a : Nvec d | (∑ i, a i) = δ ∧ term a ∈ L}
  have hfin : S.Finite := (finite_vec d δ).subset (fun _ h => h.1)
  have hs : S.Nonempty := by
    by_contra hy
    apply hne
    have he : BasisSet L δ = ∅ := Set.eq_empty_of_forall_notMem (by
      rintro _ ⟨a,h,ha,_⟩
      exact hy ⟨a,h,ha⟩)
    exact (show L = Ideal.span (BasisSet L δ) from hl.1).trans (by rw [he,Ideal.span_empty])
  obtain ⟨v,hv,hmin⟩ := hfin.exists_minimalFor (fun x : Nvec d => toLex x) S hs
  refine ⟨v,hl,hv.1,fun a ha => ⟨fun he => ?_,fun ht => ?_⟩⟩
  · exact le_of_not_gt (fun ht => ht.not_ge (hmin ⟨ha,he⟩ ht.le))
  rcases ht.eq_or_lt with h|h
  · rw [← toLex.injective h]
    exact hv.2
  exact hl.2 v a (hv.1.trans ha.symm) h hv.2

lemma wt_term_iff (v a : Nvec d) :
    (∀ i, 0 ≤ wt v (zz a) 1 i) ↔ toLex v ≤ toLex a := by
  have hpre (v a : Nvec d) (i : Fin d) (h : ∀ k < i, v k = a k) :
      left v (zz a) 1 i.val = 1 := prefix_same _ _ (by
        intro k hk
        simp [zz,h k hk])
  constructor
  · intro hh
    by_contra! h
    obtain ⟨i,hi,hlt⟩ : lexLess a v := h
    have he := hh i
    rw [wt,hpre v a i (fun k hk => (hi k hk).symm),mul_one] at he
    unfold zz at he
    omega
  intro hh
  rcases hh.eq_or_lt with he|he
  · obtain rfl := toLex.injective he
    intro i
    rw [wt,hpre _ _ _ (fun _ _ => rfl),mul_one]
    simp [zz]
  obtain ⟨k,hk,hk'⟩ : lexLess v a := he
  have hr := hpre v a k hk
  intro i
  rcases lt_trichotomy i k with hi|rfl|hi
  · rw [wt,hpre v a i (fun j hj => hk j (hj.trans hi)),mul_one]
    simp [zz,hk i hi]
  · rw [wt,hr,mul_one]
    simp [zz,hk'.le]
  have hn : left v (zz a) 1 i.val ≤ 0 := by
    apply left_nonpos (m:=k.val+1) hi i.isLt.le _ (fun j _ _ => Int.natCast_nonneg _)
    erw [left_step,wt,hr,mul_one]
    omega
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans
    (Int.natCast_nonneg _))

lemma term_valid (h : Segment L δ v) (ha : (∑ i, a i) = δ) (hm : term a ∈ L) :
    Valid v 1 δ (term (K:=K) a) := by
  unfold Valid
  rw [inc_term]
  exact okSingle (q:=zz a) (by rw [deg_zz,ha]) (good_empty_iff.mpr
    ⟨fun i => Int.natCast_nonneg _,(wt_term_iff _ _).mpr ((h.last a ha).mp hm)⟩) _

lemma valid_in (h : Segment L δ v) {p : Poly d K} (hp : p ∈ L) : Valid v 1 δ p := by
  have hs : L = Ideal.span (BasisSet L δ) := h.lex.1
  rw [hs] at hp
  induction hp using Submodule.span_induction with
  | mem p he =>
    obtain ⟨a,ha,hm,rfl⟩ := he
    exact term_valid h ha hm
  | zero => exact valid_zero
  | add _ _ _ _ hp hq => exact valid_add hp hq
  | smul c p _ hp =>
    simpa using valid_mul (valid_all c) hp

lemma choose_sub {m : Exp d} (hdeg : (∑ i, v i) ≤ m.degree) (hm : toLex v ≤ toLex (m : Nvec d)) :
    ∃ w : Exp d, w ≤ m ∧ w.degree = ∑ i, v i ∧ toLex v ≤ toLex (w : Nvec d) := by
  by_cases he : ff v ≤ m
  · exact ⟨ff v,he,by simp [Finsupp.degree_eq_sum],by rw [show (⇑(ff v) : Nvec d) = v by ext i;simp]⟩
  have hl : toLex v < toLex (m : Nvec d) :=
    hm.lt_of_ne (by intro e;apply he;rw [toLex.injective e,ffB])
  obtain ⟨i,hpre,hi⟩ : lexLess v m := hl
  let w := ff (fun k => if k < i then v k else if k = i then v i+1 else 0)
  have hw : w ≤ m := by
    intro k
    simp only [w,ffA]
    split
    next hk => exact (hpre k hk).le
    split
    next hk => subst k; exact hi
    exact Nat.zero_le _
  have hlow : w.degree ≤ ∑ i,v i := by
    by_contra! h
    have ht : ∀ k, i < k → v k = 0 := by
      intro k hk
      by_contra he'
      have hn : w + Finsupp.single k 1 ≤ ff v + Finsupp.single i 1 := by
        intro l
        simp only [Finsupp.add_apply,Finsupp.single_apply,w,ffA]
        split_ifs <;> subst_vars <;> omega
      have hc := Finsupp.degree_mono hn
      rw [map_add,map_add,Finsupp.degree_single,Finsupp.degree_single,
        Finsupp.degree_eq_sum (ff v)] at hc
      simp only [ffA] at hc
      omega
    apply he
    apply le_trans _ hw
    intro k
    rcases lt_trichotomy k i with hx|rfl|hx
    · simp [w,hx]
    · simp [w]
    · simp [w,ht k hx]
  obtain ⟨b,hb,rfl⟩ := le_iff_exists_add.mp hw
  rw [map_add] at hdeg
  obtain ⟨p,hp,hpe⟩ := Finsupp.exists_le_degree_eq b ((∑ i,v i)-w.degree) (by omega)
  refine ⟨w+p,add_le_add_right hp _, by rw [map_add,hpe];omega, ?_⟩
  have hb' : toLex v < toLex (w : Nvec d) := by
    exact (show lexLess v w from ⟨i,by intro k hk;simp [w,hk],by simp [w]⟩)
  exact hb'.le.trans (Pi.toLex_monotone (by intro k;simp))

end LexCore

-- Relate the first nonzero index of the last monomial to the height of L.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ g n : ℕ} {K : Type} [Field K] {v a : Nvec d} {j : Fin d}
  {L : Ideal (Poly d K)}

def coord (K : Type) [Field K] (d n : ℕ) : Ideal (Poly d K) :=
  Ideal.span (X '' {i : Fin d | i.val < n})

def kill (K : Type) [Field K] (d n : ℕ) : Poly d K →ₐ[K] Poly d K :=
  aeval (fun i : Fin d => if i.val < n then 0 else X i)

lemma coord_eq (K : Type) [Field K] (d n : ℕ) :
    coord K d n = RingHom.ker (kill K d n) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change i.val < n at hi
    simp [RingHom.mem_ker,kill,hi]
  intro p hp
  change kill K d n p = 0 at hp
  have he (q : Poly d K) : q - kill K d n q ∈ coord K d n := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [kill]
    | add p q hp hq =>
      rw [map_add,add_sub_add_comm]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul,show kill K d n (X i) = _ from aeval_X _ i]
      by_cases h : i.val < n
      · rw [if_pos h,mul_zero,sub_zero]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,h,rfl⟩)
      rw [if_neg h,← sub_mul]
      exact Ideal.mul_mem_right _ _ hp
  simpa [hp] using he p

lemma coord_prime (K : Type) [Field K] (d n : ℕ) : (coord K d n).IsPrime := by
  rw [coord_eq]
  exact RingHom.ker_isPrime _

set_option maxHeartbeats 600000 in
lemma coord_height (K : Type) [Field K] {n : ℕ} (hn : n ≤ d) :
    (coord K d n).height = n := by
  classical
  have hlow : (n : ℕ∞) ≤ (coord K d n).height := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : coord K d n < coord K d (n+1) := by
        apply lt_of_le_not_ge
        · exact Ideal.span_mono (Set.image_mono fun _ hi => Nat.lt_succ_of_lt hi)
        intro he
        let i : Fin d := ⟨n,hn⟩
        have h : X i ∈ coord K d n := he (Ideal.subset_span ⟨i,Nat.lt_succ_self n,rfl⟩)
        rw [coord_eq,RingHom.mem_ker] at h
        simp [kill,i] at h
      have := coord_prime K d n
      have := coord_prime K d (n+1)
      rw [Nat.cast_succ]
      exact (add_le_add_left (ih (by omega)) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hs)
  refine le_antisymm ?_ hlow
  have := coord_prime K d n
  let t := univ.filter fun i : Fin d => i.val < n
  have hle : t.card ≤ n := by
    have ht : t.image Fin.val ⊆ range n := by
      intro i h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (mem_filter.mp hj).2
    simpa [card_image_of_injective _ Fin.val_injective] using card_le_card ht
  have hu : coord K d n = Ideal.span (↑(t.image (X : Fin d → Poly d K)) : Set (Poly d K)) := by
    simp [coord,t]
  have hp : coord K d n ∈ (Ideal.span (↑(t.image (X : Fin d → Poly d K)) : Set (Poly d K))).minimalPrimes := by
    rw [← hu,Ideal.minimalPrimes_eq_subsingleton_self]
    simp
  exact (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans
    (by exact_mod_cast card_image_le.trans hle)

lemma first_index (h : Segment L δ v) (hd : 2 ≤ δ) (hg : 2 ≤ g)
    (he : L.height = g) : ∃ j : Fin d, First v j ∧ g = j.val+1 := by
  classical
  have hn : (univ.filter fun i => 0 < v i).Nonempty := by
    by_contra hh
    have hz (i) : v i = 0 := Nat.eq_zero_of_not_pos (fun hi => hh ⟨i,by simp [hi]⟩)
    have := h.degree
    simp [hz] at this
    omega
  let j := min' _ hn
  have hj : 0 < v j := (mem_filter.mp (min'_mem _ hn)).2
  have hp (i : Fin d) (hi : i < j) : v i = 0 :=
    Nat.eq_zero_of_not_pos (fun h' => hi.not_ge (min'_le _ i (mem_filter.mpr ⟨mem_univ _,h'⟩)))
  have hsub : L ≤ coord K d (j.val+1) := by
    nth_rw 1 [h.lex.1]
    apply Ideal.span_le.mpr
    rintro _ ⟨a,ha,hm,rfl⟩
    have hm' := (h.last a ha).mp hm
    change term a ∈ coord K d (j.val+1)
    rw [term_eq,coord,mem_ideal_span_X_image]
    intro m hm
    have hh : ff a = m := by
      by_contra hne
      simp [mem_support_iff,coeff_monomial,hne] at hm
    subst m
    by_contra! hc
    have he' : lexLess a v := by
      refine ⟨j,?_,?_⟩
      · intro i hi
        have hz := hc i (show i.val < j.val+1 by omega)
        simpa [hp i hi] using hz
      · have hz := hc j (Nat.lt_succ_self _)
        rw [ffA] at hz
        omega
    exact hm'.not_gt he'
  have hu := Ideal.height_mono hsub
  rw [he,coord_height K j.isLt] at hu
  obtain ⟨P,hP,hLP,hPg⟩ := Ideal.exists_isPrime_height_eq he
  have hsub' : coord K d (j.val+1) ≤ P := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,(hi : i.val < j.val+1),rfl⟩
    let m := Finsupp.single i δ
    have hd' : ∑ k, m k = δ := by rw [← Finsupp.degree_eq_sum];simp [m]
    have hle : toLex v ≤ toLex (m : Nvec d) := by
      by_contra! hl
      obtain ⟨k,hk,hkl⟩ : lexLess m v := hl
      rcases lt_trichotomy k i with e|rfl|e
      · rw [hp k (by omega)] at hkl
        omega
      · have := single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (mem_univ k)
        rw [h.degree] at this
        simp [m] at hkl
        omega
      · have hh := hk i e
        simp [m] at hh
        have hsum : (∑ t, v t) > δ := by
          rw [← sum_erase_add _ _ (mem_univ i),← hh]
          have ht := single_le_sum (f:=v) (fun _ _ => Nat.zero_le _)
            (mem_erase.mpr ⟨e.ne',mem_univ k⟩)
          omega
        exact hsum.not_ge h.degree.le
    have hmem := hLP ((h.last m hd').mpr hle)
    rw [term_eq,ffB] at hmem
    apply hP.mem_of_pow_mem (n:=δ)
    rw [X_pow_eq_monomial]
    exact hmem
  have hl := Ideal.height_mono hsub'
  rw [coord_height K j.isLt,hPg] at hl
  have heq : g = j.val+1 := by exact_mod_cast le_antisymm hu hl
  exact ⟨j,⟨by omega,hj,hp⟩,heq⟩

end LexCore

-- Identify L times a power of the homogeneous maximal ideal with truncation
-- of L in total degree. Only one implication for powers of L itself is needed.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ g n : ℕ} {K : Type} [Field K] {v a : Nvec d} {j : Fin d}
  {L J : Ideal (Poly d K)}

lemma valid_power (h : Segment L δ v) (n : ℕ) {p : Poly d K} (hp : p ∈ L^n) :
    Valid v n ((n:ℤ)*δ) p := by
  induction n generalizing p with
  | zero => simpa using (valid_all (v:=v) p)
  | succ n ih =>
    rw [pow_succ] at hp
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact valid_mul (ih hx) (valid_in h hy)
    | add _ _ _ _ h₁ h₂ => exact valid_add h₁ h₂

lemma valid_Lm (h : Segment L δ v) {p : Poly d K} :
    Valid v 1 (δ+n:ℕ) p ↔ p ∈ L * homogeneousMaximal d K ^ n := by
  constructor
  · intro hp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro m hm
    have hz := (valid_iff _).mp hp m hm
    have hdeg : δ+n ≤ m.degree := by exact_mod_cast hz.1
    have hl := (wt_term_iff v m).mp hz.2
    obtain ⟨w,hwm,hwd,hle⟩ := choose_sub (m:=m) (by rw [h.degree];omega) hl
    rw [h.degree] at hwd
    have hw := (h.last w (by rwa [← Finsupp.degree_eq_sum])).mpr hle
    rw [term_eq,ffB] at hw
    obtain ⟨t,ht⟩ := le_iff_exists_add.mp hwm
    rw [ht,map_add,hwd] at hdeg
    have ht' : monomial t (1:K) ∈ homogeneousMaximal d K ^ n :=
      (monomial_mem_pow_idealOfVars_iff n t one_ne_zero).mpr (by omega)
    have hh := Ideal.mul_mem_mul hw ht'
    rw [monomial_mul,one_mul,← ht] at hh
    simpa [C_mul_monomial] using Ideal.mul_mem_left _ (C (coeff m p)) hh
  · intro hp
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      simpa using valid_mul (valid_in h hx) ((valid_pow n y (v:=v)).mpr hy)
    | add _ _ _ _ h₁ h₂ => exact valid_add h₁ h₂

lemma valid_L (h : Segment L δ v) {p : Poly d K} : Valid v 1 δ p ↔ p ∈ L := by
  simpa using (valid_Lm (n:=0) (p:=p) h)

lemma LM_iff (h : Segment L δ v) {p : Poly d K} :
    p ∈ L * homogeneousMaximal d K ^ n ↔ p ∈ L ∧ p ∈ homogeneousMaximal d K ^ (δ+n) := by
  refine ⟨fun hp => ⟨Ideal.mul_le_left hp,?_⟩,?_⟩
  · rw [← valid_pow (v:=v),valid_iff]
    intro m hm
    exact ⟨((valid_iff _).mp ((valid_Lm h).mpr hp) _ hm).1,wt_zero_nonneg
      (fun i => Int.natCast_nonneg _)⟩
  · rintro ⟨hp,hm⟩
    rw [← valid_Lm h,valid_iff]
    rw [← valid_pow (v:=v),valid_iff] at hm
    exact fun m he => ⟨(hm _ he).1,((valid_iff _).mp (valid_in h hp) _ he).2⟩

section representation
variable {R I : Type} [CommRing R] [Fintype I] {A B : Ideal R} {F : I → R}

lemma combo {p : R} : p ∈ Ideal.span (Set.range F) * B ↔
    ∃ P : I → R, (∀ i, P i ∈ B) ∧ ∑ i, P i * F i = p := by
  classical
  constructor
  · intro hp
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
      exact ⟨fun i => c i * y,fun i => B.mul_mem_left _ hy,by
        rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨p,hp,rfl⟩ := h₁
      obtain ⟨q,hq,rfl⟩ := h₂
      exact ⟨p+q,fun i => add_mem (hp i) (hq i),by simp [add_mul,sum_add_distrib]⟩
  rintro ⟨P,hP,rfl⟩
  apply Ideal.sum_mem
  intro i _
  rw [mul_comm (P i)]
  exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self i)) (hP i)

def reduces (J L : Ideal R) : Prop := J ≤ L ∧ ∃ r : ℕ, J * L ^ r = L ^ (r+1)

lemma reduces.mem {x : R} (h : reduces A B) (hx : x ∈ core B) : x ∈ A :=
  (sInf_le (s:= {J | J ≤ B ∧ ∃ r : ℕ, J * B^r = B^(r+1)}) (a:=A) h :
    core B ≤ A) hx

end representation

end LexCore

-- Choose a degree-δ monomial of L whose inverse is permitted on a given
-- mixed face. The selected X vertex supplies any missing degree.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ n : ℕ} {K : Type} [Field K] {v a : Nvec d} {j : Fin d}
  {L : Ideal (Poly d K)} {s : Face d}

def invGood (v a : Nvec d) (u : ℤ) (s : Face d) :=
  good v (-zz a) (wt v (-zz a) (-u)) s

lemma invGood_iff {u : ℤ} : invGood v a u s ↔
    (∀ i, 0 < a i → x i ∈ s ∨ b i ∈ s ∨
      0 < v i ∧ (star d ∈ s ∨ ∃ j, i < j ∧ b j ∈ s)) ∧
    (∀ i, 0 < wt v (zz a) u i → x i ∈ s ∨ b i ∈ s ∨
      0 < v i ∧ ∃ j, j < i ∧ x j ∈ s) := by
  unfold invGood
  rw [wt_neg]
  simp [good,zz]

lemma invGood_add {p q : Nvec d} {u w : ℤ} (hp : invGood v p u s)
    (hq : invGood v q w s) : invGood v (p+q) (u+w) s := by
  unfold invGood at *
  rw [show zz (p+q) = zz p + zz q by ext i;simp [zz],neg_add,neg_add,wt_add]
  exact good_add hp hq

lemma padGood (v : Nvec d) (n : ℕ) (k : Fin d) (hk : x k ∈ s) :
    invGood v (Finsupp.single k n) 0 s := by
  rw [invGood_iff]
  constructor
  · intro i hi
    by_cases h : k = i
    · subst i;exact .inl hk
    simp [h] at hi
  intro i hi
  by_cases h : k = i
  · subst i;exact .inl hk
  rw [wt,show zz (Finsupp.single k n) i = 0 by simp [zz,h]] at hi
  have hv : 0 < v i := by
    by_contra! hv'
    simp [Nat.eq_zero_of_le_zero hv'] at hi
  have hki : k < i := by
    by_contra! he
    have hz (r : ℕ) (hr : r ≤ i.val) : left v (zz (Finsupp.single k n)) 0 r = 0 := by
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [left,dif_pos (by omega : r < d),ih (by omega)]
        simp [zz,show k ≠ (⟨r,by omega⟩ : Fin d) by intro e;have := congrArg Fin.val e;simp at this;omega]
    rw [hz _ le_rfl] at hi
    simp at hi
  exact .inr (.inr ⟨hv,_,hki,hk⟩)

lemma lastGood (v : Nvec d) (hs : ∀ i, v i > 0 →
    b i ∈ s ∨ (star d ∈ s ∨ ∃ j, i < j ∧ b j ∈ s)) :
    invGood v v 1 s := by
  rw [invGood_iff]
  constructor
  · intro i hi
    exact .inr (or_iff_not_imp_left.mpr fun h => ⟨hi,(hs i hi).resolve_left h⟩)
  intro i hi
  rw [wt,prefix_same v i.val (by simp [zz]),mul_one] at hi
  simp [zz] at hi

def pref (v : Nvec d) (k i : Fin d) : ℕ :=
  if i < k then v i else if i = k then v k+1 else 0

lemma prefGood (v : Nvec d) {k : Fin d} (hk : b k ∈ s) :
    invGood v (pref v k) 1 s := by
  have hr : ∀ i, i < k → zz (pref v k) i = v i :=
    fun i hi => by simp [zz,pref,hi]
  have hz (r : ℕ) (hle : k.val+1 ≤ r) (hd : r ≤ d) :
      left v (zz (pref v k)) 1 r = 0 := by
    induction r, hle using Nat.le_induction with
    | base =>
      rw [left_step,wt,prefix_same v _ hr]
      simp [zz,pref]
    | succ r hr' ih =>
      rw [left,dif_pos (show r < d from hd),ih (by omega)]
      have h : k < (⟨r,hd⟩ : Fin d) := hr'
      simp [zz,pref,h.ne',h.not_gt]
  rw [invGood_iff]
  constructor
  · intro i hi
    rcases lt_trichotomy i k with h|rfl|h
    · exact .inr (.inr ⟨by simpa [pref,h] using hi,.inr ⟨k,h,hk⟩⟩)
    · exact .inr (.inl hk)
    · simp [pref,h.not_gt,h.ne'] at hi
  intro i hi
  rw [wt] at hi
  rcases lt_trichotomy i k with h|rfl|h
  · rw [prefix_same v i.val (fun j hj => hr j (lt_trans hj h)),hr i h] at hi
    simp at hi
  · exact .inr (.inl hk)
  rw [hz i.val h i.isLt.le] at hi
  simp [zz,pref,h.not_gt,h.ne'] at hi

lemma chart_term (h : Segment L δ v) (hs : mixed s) :
    ∃ a : Nvec d, (∑ i, a i) = δ ∧ term a ∈ L ∧ invGood v a 1 s := by
  obtain ⟨⟨r,hr⟩,hb⟩ := hs
  have ht := (h.last v h.degree).mpr le_rfl
  rcases hb with ⟨k,hk⟩|hstar
  · by_cases hn : ∃ i, k < i ∧ 0 < v i
    · obtain ⟨t,hkt,ht'⟩ := hn
      have he : ff (pref v k) + Finsupp.single t 1 ≤ ff v + Finsupp.single k 1 := by
        intro i
        simp only [Finsupp.add_apply,Finsupp.single_apply,ffA,pref]
        split_ifs <;> subst_vars <;> omega
      have hc := Finsupp.degree_mono he
      rw [map_add,map_add,Finsupp.degree_single,Finsupp.degree_single] at hc
      simp only [Finsupp.degree_eq_sum,ffA,h.degree] at hc
      let n := δ - ∑ i, pref v k i
      let a := pref v k + (Finsupp.single r n : Exp d)
      have ha : ∑ i, a i = δ := by
        simp only [a,Pi.add_apply,sum_add_distrib,← Finsupp.degree_eq_sum,Finsupp.degree_single]
        unfold n
        omega
      have hl : toLex v < toLex (pref v k) := (show lexLess v (pref v k) from
        ⟨k,fun i hi => by simp [pref,hi],by simp [pref]⟩)
      have hu : toLex (pref v k) ≤ toLex a := Pi.toLex_monotone (by intro i;simp [a])
      exact ⟨a,ha,(h.last _ ha).mpr (hl.le.trans hu),
        by simpa using invGood_add (prefGood v hk) (padGood v n r hr)⟩
    refine ⟨v,h.degree,ht,lastGood v ?_⟩
    intro i hi
    rcases lt_trichotomy i k with e|rfl|e
    · exact .inr (.inr ⟨k,e,hk⟩)
    · exact .inl hk
    · exact (hn ⟨i,e,hi⟩).elim
  · exact ⟨v,h.degree,ht,lastGood v (fun _ _ => .inr (.inl hstar))⟩

end LexCore

-- Divide the reduction identity for a power of that monomial by the same
-- power. Using this identity twice improves the distinguished coefficient.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ n : ℕ} {K : Type} [Field K] {v a : Nvec d} {j : Fin d}
  {L : Ideal (Poly d K)} {s : Face d} {I : Type} {F : I → Poly d K}

lemma OK.pow {u b : ℤ} {z : LR d K} (h : OK v u b s z) (r : ℕ) :
    OK v (r*u) (r*b) s (z^r) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,pow_zero]
    have ho := okSingle (v:=v) (u:=0) (s:=s) (a:=0) (q:=0) (by simp [deg])
      (by simp [good]) (1:K)
    exact ho
  | succ r ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    exact ih.mul h

lemma local_inverse [Fintype I] (h : Segment L δ v) (hr : reduces (Ideal.span (Set.range F)) L)
    (s : Face d) (hs : mixed s) :
    ∃ e : I → LR d K, (∀ i, OK v (-1) (-δ) s (e i)) ∧ ∑ i, e i * inc K d (F i) = 1 := by
  obtain ⟨r,he⟩ := hr.2
  obtain ⟨a,ha,hm,hg⟩ := chart_term h hs
  have hp : term a ^ (r+1) ∈ Ideal.span (Set.range F) * L^r := by
    rw [he]
    exact Ideal.pow_mem_pow hm _
  obtain ⟨P,hP,hPe⟩ := combo.mp hp
  let z := AddMonoidAlgebra.single (-zz a) (1:K)
  have hz : OK v (-1) (-δ) s z := okSingle (q:=-zz a) (by simp [deg,zz]; exact_mod_cast ha.le) hg _
  refine ⟨fun i => z^(r+1) * inc K d (P i),?_,?_⟩
  · intro i
    have hh := (hz.pow (r+1)).mul ((valid_power h r (hP i) :
      OK v r (r*(δ:ℤ)) ∅ (inc K d (P i))).up (empty_subset s))
    convert hh using 1 <;> push_cast <;> ring
  simp only [mul_assoc,← map_mul,← mul_sum,← map_sum,hPe,map_pow,← mul_pow]
  rw [inc_term]
  simp [z,AddMonoidAlgebra.single_mul_single];rfl

def embed (F : I → Poly d K) := fun i => inc K d (F i)

lemma embed_valid (h : Segment L δ v) (hr : reduces (Ideal.span (Set.range F)) L) :
    ∀ i, OK v 1 δ ∅ (embed F i) :=
  fun i => valid_in h (hr.1 (Ideal.subset_span (Set.mem_range_self i)))

def append (c : Poly d K) (F : I → Poly d K) : WithTop I → Poly d K :=
  fun i => (show Option I from i).elim c F

lemma append_span (c : Poly d K) (F : I → Poly d K) :
    Ideal.span (Set.range (append c F)) = Ideal.span {c} ⊔ Ideal.span (Set.range F) := by
  rw [← Ideal.span_union]
  congr 1
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    induction i using WithTop.recTopCoe
    · exact .inl rfl
    · rename_i i; exact .inr ⟨i,rfl⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact ⟨⊤,rfl⟩
    · exact ⟨↑i,rfl⟩

variable [Fintype I]

lemma units_of_reduce (h : Segment L δ v) (hr : reduces (Ideal.span (Set.range F)) L) :
    Nonempty (Units v δ (embed F) 0) := by
  classical
  have he (s : Face d) : ∃ e : I → LR d K, mixed s →
      (∀ i, OK v (-1) (-δ) s (e i)) ∧ ∑ i, e i * embed F i = 1 := by
    by_cases hs : mixed s
    · obtain ⟨e,hg,hh⟩ := local_inverse h hr s hs
      exact ⟨e,fun _ => ⟨hg,hh⟩⟩
    exact ⟨0,fun ht => (hs ht).elim⟩
  choose e he using he
  exact ⟨⟨e,0,embed_valid h hr,fun s hs => (he s hs).1,fun _ _ => okZero,
    fun s hs => by simp [(he s hs).2]⟩⟩

lemma units_extra (h : Segment L δ v) {c : Poly d K}
    (hr : reduces (Ideal.span (Set.range (append c F))) L) (hc : Valid v 2 δ c) :
    Nonempty (Units v δ (embed F) (inc K d c)) := by
  classical
  have he (s : Face d) : ∃ e : WithTop I → LR d K, mixed s →
      (∀ i, OK v (-1) (-δ) s (e i)) ∧
        e ⊤ * inc K d c + (∑ i : I, e ↑i * embed F i) = 1 := by
    by_cases hs : mixed s
    · obtain ⟨e,hg,hh⟩ := local_inverse h hr s hs
      refine ⟨e,fun _ => ⟨hg,?_⟩⟩
      change (∑ i : Option I, e i * inc K d (append c F i)) = _ at hh
      rw [Fintype.sum_option] at hh
      exact hh
    exact ⟨0,fun ht => (hs ht).elim⟩
  choose e he using he
  let b := inc K d c
  refine ⟨⟨fun s i => e s ↑i + (e s ⊤ * b) * e s ↑i,
    fun s => e s ⊤ * b * e s ⊤,
    fun i => embed_valid h hr (↑i : WithTop I),?_,?_,?_⟩⟩
  · intro s hs i
    have ht := (he s hs).1
    have hy := ((ht ⊤).mul (OK.up hc (empty_subset s))).mul (ht ↑i)
    apply (ht ↑i).add
    exact hy.weaken (by norm_num) (by linarith)
  · intro s hs
    have ht := (he s hs).1
    have hy := ((ht ⊤).mul (OK.up hc (empty_subset s))).mul (ht ⊤)
    exact hy.weaken (by norm_num) (by linarith)
  intro s hs
  have hz : e s ⊤ * b + (∑ i : I, e s ↑i * embed F i) = 1 := (he s hs).2
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  change _ + _ + _ * (b * (_ * b)) = 1
  linear_combination (1 + e s ⊤ * b) * hz

end LexCore

-- Apply descent to arbitrary reductions and to cancellation by c. For d
-- homogeneous generators the extremal obstruction rules out the lower cutoff.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ n : ℕ} {K : Type} [Field K] {v a : Nvec d} {j : Fin d}
  {L : Ideal (Poly d K)} {I : Type} [Fintype I] [LinearOrder I] {F : I → Poly d K}

omit [LinearOrder I] in
lemma back_combo {p : Poly d K} {t : ℤ}
    (hr : ∃ P : I → LR d K, (∀ i, OK v 0 t ∅ (P i)) ∧ ∑ i, P i * embed F i = inc K d p) :
    p ∈ Ideal.span (Set.range F) := by
  obtain ⟨P,hP,h⟩ := hr
  choose Q hQ using fun i => OK_poly (hP i)
  apply Ideal.mem_span_range_iff_exists_fun.mpr
  refine ⟨Q,inc_inj ?_⟩
  simp only [map_sum,map_mul,hQ]
  exact h

lemma reduce_contains (h : Segment L δ v) (hf : First v j)
    {p : Poly d K} (hp : Valid v 1 (cut δ j) p)
    (hr : reduces (Ideal.span (Set.range F)) L) : p ∈ Ideal.span (Set.range F) := by
  obtain ⟨data⟩ := units_of_reduce h hr
  exact back_combo (generate data hf (fun _ => le_rfl) hp ⟨0,fun _ => okZero,by simp⟩)

lemma lower (h : Segment L δ v) (hf : First v j)
    (hn : (δ:ℤ)+n = cut δ j) : L * homogeneousMaximal d K ^ n ≤ core L := by
  apply le_sInf
  intro J hJ
  obtain ⟨r,F,he⟩ := Submodule.fg_iff_exists_fin_generating_family.mp J.fg_of_isNoetherianRing
  have he' : Ideal.span (Set.range F) = J := he
  rw [← he']
  intro p hp
  have hv := (valid_Lm h).mpr hp
  rw [Nat.cast_add,hn] at hv
  exact reduce_contains h hf hv (by rw [he'];exact hJ)

lemma cancel_aux (h : Segment L δ v) (hf : First v j) (hi : Fintype.card I < d)
    {c : Poly d K} (hr : reduces (Ideal.span (Set.range (append c F))) L)
    (hc : Valid v 2 δ c)
    {p : Poly d K} (hp : p ∈ L) (he : c*p ∈ Ideal.span (Set.range F)) :
    p ∈ Ideal.span (Set.range F) := by
  obtain ⟨data⟩ := units_extra h hr hc
  obtain ⟨P,hP⟩ := Ideal.mem_span_range_iff_exists_fun.mp he
  have hp' : Valid v 1 0 p := OK.weaken (valid_in h hp) le_rfl (by positivity)
  apply back_combo (generate data hf (fun he' => (hi.not_ge he').elim) hp' _)
  refine ⟨fun i => inc K d (P i),fun i => valid_all _,?_⟩
  simpa only [map_sum,map_mul,embed] using congrArg (inc K d) hP

lemma comp_mul {p : Poly d K} (hp : p.IsHomogeneous δ) (q : Poly d K) (m : ℕ) :
    homogeneousComponent (m+δ) (q*p) = homogeneousComponent m q * p := by
  induction q using MvPolynomial.induction_on' with
  | monomial u c =>
    have hu := isHomogeneous_monomial (σ:=Fin d) c (rfl : u.degree = _)
    rw [homogeneousComponent_of_mem (hu.mul hp),homogeneousComponent_of_mem hu]
    simp [ite_mul]
  | add q r hq hr => simp [add_mul,hq,hr]

omit [LinearOrder I] in
lemma span_high (hF : ∀ i, (F i).IsHomogeneous δ) {p : Poly d K} (hp : p ∈ Ideal.span (Set.range F))
    (hm : p ∈ homogeneousMaximal d K ^ (δ+n)) :
    p ∈ Ideal.span (Set.range F) * homogeneousMaximal d K ^ n := by
  obtain ⟨P,hP⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [← sum_homogeneousComponent p]
  apply Ideal.sum_mem
  intro t _
  by_cases he : δ+n ≤ t
  · obtain ⟨m,ht⟩ := Nat.exists_eq_add_of_le (show δ ≤ t by omega)
    rw [ht,add_comm,← hP,map_sum]
    apply Ideal.sum_mem
    intro i _
    rw [comp_mul (hF i)]
    apply Ideal.mul_mem_mul_rev (Ideal.subset_span (Set.mem_range_self i))
    apply (mem_pow_idealOfVars_iff _ _).mpr
    intro k hk
    rw [support_homogeneousComponent] at hk
    have := (mem_filter.mp hk).2
    omega
  · have hz := homogeneousComponent_eq_zero' t p (by
      intro k hk
      have := (mem_pow_idealOfVars_iff _ _).mp hm k hk
      omega)
    rw [hz]
    exact zero_mem _

lemma fails_high (h : Segment L δ v) (hf : First v j) (hd : 2 ≤ δ)
    (hi : Fintype.card I = d)
    (hr : reduces (Ideal.span (Set.range F)) L) (hF : ∀ i, (F i).IsHomogeneous δ)
    (hn : (δ:ℤ)+n = cut δ j-1) :
    ¬ L * homogeneousMaximal d K ^ n ≤ Ideal.span (Set.range F) := by
  intro hle
  obtain ⟨data⟩ := units_of_reduce h hr
  have he : ∑ i,(v i:ℤ) = (δ:ℤ) := by exact_mod_cast h.degree
  obtain ⟨q,hq,hm⟩ := missing hi data hf (by exact_mod_cast hd) he
  obtain ⟨p,rfl⟩ := OK_poly hq
  have hp : p ∈ L * homogeneousMaximal d K ^ n :=
    (valid_Lm h).mp (by rw [Nat.cast_add,hn];exact hq)
  have hg := span_high hF (hle hp) ((LM_iff h).mp hp).2
  obtain ⟨P,hP,hPe⟩ := combo.mp hg
  apply hm
  refine ⟨fun i => inc K d (P i),fun i => ?_,?_⟩
  · rw [← hn,add_sub_cancel_left]
    exact (valid_pow n _).mpr (hP i)
  simpa only [map_sum,map_mul,embed] using congrArg (inc K d) hPe

end LexCore

-- Find a homogeneous relation among more than d forms which remains nonzero
-- after setting the distinguished indeterminate to zero.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ n : ℕ} {K : Type} [Field K] {I : Type} {F : I → Poly d K}

lemma many_dep [Fintype I] (hc : d < Fintype.card I) (F : I → Poly d K) :
    ∃ P : MvPolynomial I K, aeval F P = 0 ∧ P ≠ 0 := by
  by_contra! hh
  have hi : AlgebraicIndependent K F := algebraicIndependent_iff.mpr hh
  have ht := hi.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at ht
  simp [Cardinal.mk_fintype] at ht
  omega

lemma homogeneous_kernel (hd : 0 < δ) (hf : ∀ i, (F i).IsHomogeneous δ)
    {P : MvPolynomial I K} (hp : aeval F P = 0) (n : ℕ) :
    aeval F (homogeneousComponent n P) = 0 := by
  have he : (∑ i ∈ range (P.totalDegree+1),
      homogeneousComponent (δ*n) (aeval F (homogeneousComponent i P))) = 0 := by
    rw [← map_sum,← map_sum,sum_homogeneousComponent,hp,map_zero]
  by_cases hn : n ∈ range (P.totalDegree+1)
  · rw [sum_eq_single_of_mem n hn] at he
    · rwa [homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous _ _).aeval F hf)] at he
    intro i _ hi
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ _).aeval F hf),
      if_neg (fun h => hi (Nat.eq_of_mul_eq_mul_left hd h.symm))]
  rw [homogeneousComponent_eq_zero n P (by simp at hn;omega),map_zero]

lemma avoid_factor [Fintype I] (hc : d < Fintype.card I) (k : I) (hn : F k ≠ 0)
    (hd : 0 < δ) (hf : ∀ i, (F i).IsHomogeneous δ) :
    ∃ (n : ℕ) (P : MvPolynomial I K), P.IsHomogeneous n ∧ aeval F P = 0 ∧ ¬X k ∣ P := by
  classical
  obtain ⟨P,hp,hne⟩ := many_dep hc F
  have he : ∃ m : ℕ, ∃ p : MvPolynomial I K, aeval F p = 0 ∧ p ≠ 0 ∧ p.totalDegree = m :=
    ⟨_,P,hp,hne,rfl⟩
  obtain ⟨p,hp',hpne,hpt⟩ := Nat.find_spec he
  have hnd : ¬X k ∣ p := by
    rintro ⟨q,hq⟩
    rw [hq] at hpne hp' hpt
    have hqn := right_ne_zero_of_mul hpne
    rw [map_mul,aeval_X] at hp'
    have hmin := Nat.find_min' he ⟨q,(mul_eq_zero.mp hp').resolve_left hn,hqn,rfl⟩
    rw [totalDegree_mul_of_isDomain (X_ne_zero _) hqn,totalDegree_X] at hpt
    omega
  by_contra! h
  apply hnd
  rw [← sum_homogeneousComponent p]
  exact Finset.dvd_sum fun i _ => h i _ (homogeneousComponent_isHomogeneous i p)
    (homogeneous_kernel hd hf hp' i)

lemma eval_away [Infinite K] (P : MvPolynomial I K) (k : I) (hp : ¬X k ∣ P) :
    ∃ y : I → K, y k = 0 ∧ eval y P ≠ 0 := by
  classical
  let g (i : I) : MvPolynomial I K := if i = k then 0 else X i
  have hg (p : MvPolynomial I K) : X k ∣ p - aeval g p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => rw [map_add,add_sub_add_comm]; exact dvd_add hp hq
    | mul_X p i hp =>
      rw [map_mul,aeval_X]
      by_cases h : i = k
      · subst i; simp [g]
      simp only [g,if_neg h,← sub_mul]
      exact dvd_mul_of_dvd_left hp _
  by_contra! hn
  have hz : aeval g P = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero]
    let b := fun i => if i = k then 0 else a i
    have he : (eval a).comp (aeval g).toRingHom = eval b := by
      apply ringHom_ext <;> intro i <;> simp [g,b,apply_ite]
      split <;> simp_all
    change ((eval a).comp (aeval g).toRingHom) P = 0
    rw [he,hn b (by simp [b])]
  exact hp (by simpa only [hz,sub_zero] using hg P)

lemma eval_nonzero_pos {P : MvPolynomial I K} (hP : P.IsHomogeneous n)
    (hp : aeval F P = 0) {a : I → K} (ha : eval a P ≠ 0) :
    0 < n ∧ ∃ i, a i ≠ 0 := by
  have hn : 0 < n := by
    by_contra! hn
    have h0 : n = 0 := by omega
    subst n
    have he := homogeneousComponent_eq_self hP
    rw [homogeneousComponent_zero] at he
    rw [← he] at hp ha
    simp at hp
    simp [hp] at ha
  refine ⟨hn,?_⟩
  by_contra! h
  apply ha
  have h0 : a = 0 := funext h
  rw [h0]
  have he := hP.coeff_eq_zero (d:=0) (by simp;omega)
  rw [eval_zero]
  exact he

end LexCore

-- Translate the relation into a reduction after removing one generator.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ m n : ℕ} {K : Type} [Field K] {I : Type} {F : I → Poly d K}

section ideals
variable {R : Type} [CommRing R] {A B J : Ideal R} {b : R}

lemma reduces.refl (A : Ideal R) : reduces A A :=
  ⟨le_rfl,0,by simp⟩

lemma reduces.trans (h : reduces J A) (k : reduces A B) : reduces J B := by
  obtain ⟨hj,n,hn⟩ := h
  obtain ⟨ha,m,hm⟩ := k
  have he (r : ℕ) : A^r * B^m = B^(r+m) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ',mul_assoc,ih,pow_add,mul_left_comm A,hm,← pow_add]
      congr 1
      omega
  refine ⟨hj.trans ha,n+m,?_⟩
  rw [← he,← mul_assoc,hn,he,show n+1+m=n+m+1 by omega]

lemma one_drop (he : A = J ⊔ Ideal.span {b})
    (hb : b^(n+1) ∈ J * A^n) : reduces J A := by
  have hj : J ≤ A := he.symm ▸ le_sup_left
  have hba : Ideal.span {b} ≤ A := he.symm ▸ le_sup_right
  have hle (r : ℕ) : A^(r+1) ≤ J * A^r ⊔ (Ideal.span {b})^(r+1) := by
    induction r with
    | zero => simpa using he.le
    | succ r ih =>
      rw [pow_succ' A (r+1)]
      calc
        _ ≤ A * (J * A^r ⊔ (Ideal.span {b})^(r+1)) := mul_le_mul_right ih _
        _ ≤ _ := by
          rw [Ideal.mul_sup,mul_left_comm,← pow_succ']
          apply sup_le le_sup_left
          nth_rw 1 [he]
          rw [Ideal.sup_mul,← pow_succ']
          exact sup_le_sup (mul_le_mul_right (pow_le_pow_left' hba _) _) le_rfl
  refine ⟨hj,n,le_antisymm ?_ ?_⟩
  · rw [pow_succ' A]
    exact mul_le_mul_left hj _
  apply (hle n).trans
  rw [Ideal.span_singleton_pow]
  exact sup_le le_rfl (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb))

end ideals

lemma rel_mono {A J : Ideal (Poly d K)} {b : Poly d K} {a : I → K}
    (hf : ∀ i, F i ∈ A) (hb : b ∈ A) (hd : ∀ i, F i - C (a i)*b ∈ J)
    (t : I →₀ ℕ) (c : K) (n : ℕ) (ht : t.degree = n) :
    aeval F (monomial t c) - C (eval a (monomial t c)) * b^n ∈ J * A^(n-1) := by
  classical
  induction n generalizing t with
  | zero =>
    have := (Finsupp.degree_eq_zero_iff _).mp ht
    subst t
    simp
  | succ n ih =>
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr (show t ≠ 0 by intro h; simp [h] at ht)
    have hle : Finsupp.single i 1 ≤ t := Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
    obtain ⟨u,rfl⟩ := le_iff_exists_add.mp hle
    rw [map_add,Finsupp.degree_single] at ht
    have hu : u.degree = n := by omega
    rw [show monomial (Finsupp.single i 1 + u) c = X i * monomial u c by
      rw [X,monomial_mul,one_mul],map_mul,aeval_X,map_mul,eval_X,map_mul,pow_succ',Nat.succ_sub_one]
    have h1 : (F i - C (a i)*b) * (C (eval a (monomial u c)) * b^n) ∈ J * A^n :=
      Ideal.mul_mem_mul (hd i) (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hb _))
    have h2 : F i * (aeval F (monomial u c) - C (eval a (monomial u c)) * b^n) ∈ J * A^n := by
      by_cases hn : n = 0
      · rw [hn] at hu ⊢
        rw [(Finsupp.degree_eq_zero_iff _).mp hu]
        simp
      have hx := Ideal.mul_mem_mul (hf i) (ih u hu)
      rw [mul_left_comm A,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)] at hx
      exact hx
    convert add_mem h1 h2 using 1
    ring

lemma rel_power {A J : Ideal (Poly d K)} {b : Poly d K} {a : I → K}
    (hf : ∀ i, F i ∈ A) (hb : b ∈ A) (hd : ∀ i, F i - C (a i)*b ∈ J)
    {P : MvPolynomial I K} (hP : P.IsHomogeneous n) (he : aeval F P = 0)
    (ha : eval a P ≠ 0) : b ^ n ∈ J * A^(n-1) := by
  have hh : aeval F P - C (eval a P) * b^n ∈ J * A^(n-1) := by
    rw [P.as_sum,map_sum,map_sum,map_sum,sum_mul,← sum_sub_distrib]
    apply Ideal.sum_mem
    intro t ht
    exact rel_mono hf hb hd t _ n (by rw [Finsupp.degree_eq_weight_one];exact hP (mem_support_iff.mp ht))
  rw [he,zero_sub,neg_mem_iff] at hh
  have := Ideal.mul_mem_left _ (C (eval a P)⁻¹) hh
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul] at this

end LexCore

-- Keep a prescribed nonzero form and shorten the list until d forms suffice.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ m n : ℕ} {K : Type} [Field K] {I : Type} {F : I → Poly d K} {v : Nvec d}
  {L : Ideal (Poly d K)} {c : Poly d K}

abbrev gen {R : Type} [CommRing R] (F : I → R) := Ideal.span (Set.range F)
lemma gen_mem {R : Type} [CommRing R] (F : I → R) (i : I) : F i ∈ gen F :=
  Ideal.subset_span (Set.mem_range_self i)

lemma gen_le {R : Type} [CommRing R] {J : Ideal R} {F : I → R} :
    gen F ≤ J ↔ ∀ i, F i ∈ J := by rw [gen,Ideal.span_le,Set.range_subset_iff]; rfl

lemma append_deg (hc : c.IsHomogeneous δ) (hF : ∀ i, (F i).IsHomogeneous δ) :
    ∀ i, (append c F i).IsHomogeneous δ := by
  intro i
  induction i using WithTop.recTopCoe
  · exact hc
  · exact hF _

lemma card_top (n : ℕ) : Fintype.card (WithTop (Fin n)) = n+1 := by
  change Fintype.card (Option (Fin n)) = _
  simp

lemma drop_form [Infinite K] (hd : 0 < δ) (hc : c.IsHomogeneous δ) (hc' : c ≠ 0)
    (hle : d ≤ m+1) {F : Fin (m+1) → Poly d K} (hF : ∀ i, (F i).IsHomogeneous δ) :
    ∃ G : Fin m → Poly d K, (∀ i, (G i).IsHomogeneous δ) ∧
      reduces (gen (append c G)) (gen (append c F)) := by
  classical
  let E := append c F
  obtain ⟨n,P,hP,hp,hx⟩ := avoid_factor (F:=E) (by rw [card_top];omega) ⊤ hc' hd
    (append_deg hc hF)
  obtain ⟨a,hat,ha⟩ := eval_away P ⊤ hx
  obtain ⟨hn,hk⟩ := eval_nonzero_pos hP hp ha
  obtain ⟨k,hk⟩ : ∃ k : Fin (m+1), a ↑k ≠ 0 := by
    by_contra! h
    obtain ⟨i,hi⟩ := hk
    induction i using WithTop.recTopCoe
    · exact hi hat
    · exact hi (h _)
  let b := C (a ↑k)⁻¹ * F k
  let G (i : Fin m) := F (k.succAbove i) - C (a ↑(k.succAbove i)) * b
  let J := gen (append c G)
  let A := gen E
  have hb : b ∈ A := A.mul_mem_left _ (gen_mem E (↑k))
  have hb' : b.IsHomogeneous δ := (hF k).C_mul _
  have hg : ∀ i, (G i).IsHomogeneous δ :=
    fun i => (hF _).sub (hb'.C_mul _)
  have hr (i) : E i - C (a i) * b ∈ J := by
    induction i using WithTop.recTopCoe
    · rw [hat,map_zero,zero_mul,sub_zero]
      exact gen_mem (append c G) ⊤
    · rename_i i
      rcases k.eq_self_or_eq_succAbove i with rfl|⟨l,rfl⟩
      · change F _ - C _ * (C _ * F _) ∈ J
        rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hk,map_one,one_mul,sub_self]
        exact zero_mem _
      · exact gen_mem (append c G) (↑l)
  have hj : J ≤ A := by
    apply gen_le.mpr
    intro i
    induction i using WithTop.recTopCoe
    · exact gen_mem E ⊤
    · rename_i i
      exact A.sub_mem (gen_mem E (↑(k.succAbove i))) (A.mul_mem_left _ hb)
  have he : A = J ⊔ Ideal.span {b} := by
    apply le_antisymm _ (sup_le hj (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)))
    apply gen_le.mpr
    intro i
    have hl : C (a i) * b ∈ Ideal.span {b} :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    exact Submodule.mem_sup.mpr ⟨_,hr i,_,hl,sub_add_cancel _ _⟩
  have hr' := rel_power (gen_mem E) hb hr hP hp ha
  refine ⟨G,hg,one_drop (n:=n-1) he ?_⟩
  rwa [Nat.sub_add_cancel hn]

lemma small_family [Infinite K] (h : Segment L δ v) (hd : 0 < δ) (hdd : 1 ≤ d)
    (hc : c.IsHomogeneous δ) (hc' : c ≠ 0) (hcL : c ∈ L) :
    ∃ F : Fin (d-1) → Poly d K, (∀ i, (F i).IsHomogeneous δ) ∧
      reduces (gen (append c F)) L := by
  classical
  let Q := fun n => ∃ F : Fin n → Poly d K, (∀ i, (F i).IsHomogeneous δ) ∧
    reduces (gen (append c F)) L
  have hq : ∃ n, Q n := by
    obtain ⟨n,F,hF⟩ := (basis_finite L δ).fin_embedding
    refine ⟨n,F,?_,?_⟩
    · intro i
      have hi : F i ∈ BasisSet L δ := by rw [← hF];exact Set.mem_range_self _
      obtain ⟨a,ha,_,hfa⟩ := hi
      rw [hfa,term_eq]
      exact isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_sum])
    · have he : gen (append c F) = L := by
        rw [gen,append_span,hF,show Ideal.span (BasisSet L δ) = L from h.lex.1.symm]
        exact sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hcL))
      rw [he]
      exact reduces.refl _
  obtain ⟨F,hF,hr⟩ := Nat.find_spec hq
  have hle : Nat.find hq < d := by
    by_contra! he
    generalize hh : Nat.find hq = n at F hF hr he
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨G,hG,hG'⟩ := drop_form hd hc hc' he hF
      have := Nat.find_min' hq (m:=m) ⟨G,hG,hG'.trans hr⟩
      omega
  let G (i : Fin (d-1)) := if hi : i.val < Nat.find hq then F ⟨i.val,hi⟩ else 0
  refine ⟨G,?_,?_⟩
  · intro i
    unfold G
    split
    · exact hF _
    exact (homogeneousSubmodule (Fin d) K δ).zero_mem
  have he : gen G = gen F := by
    apply le_antisymm
    · apply gen_le.mpr
      intro i
      unfold G
      split
      · exact gen_mem F _
      exact zero_mem _
    · apply gen_le.mpr
      intro i
      have ht := gen_mem G (⟨i.val,by omega⟩ : Fin (d-1))
      simpa only [G,dif_pos i.isLt,Fin.eta] using ht
  unfold gen at he
  rw [gen,append_span,he,← append_span]
  exact hr

end LexCore

-- Work in finite dimensional homogeneous components of ideals and their powers.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ m n : ℕ} {K : Type} [Field K] {I : Type} {F : I → Poly d K}
  {v : Nvec d} {L J : Ideal (Poly d K)} {p q : Poly d K}

lemma hom_degree (hp : p.IsHomogeneous n) {e : Exp d} (he : e ∈ p.support) :
    e.degree = n := by
  rw [Finsupp.degree_eq_weight_one]
  exact hp (mem_support_iff.mp he)

lemma hom_mem (hp : p.IsHomogeneous n) :
    p ∈ homogeneousMaximal d K ^ n := by
  apply (mem_pow_idealOfVars_iff _ _).mpr
  exact fun _ he => (hom_degree hp he).ge

def layer (J : Ideal (Poly d K)) (n : ℕ) : Submodule K (Poly d K) :=
  J.restrictScalars K ⊓ homogeneousSubmodule (Fin d) K n

lemma in_layer : p ∈ layer J n ↔ p ∈ J ∧ p.IsHomogeneous n := Iff.rfl

lemma hom_finite (d : ℕ) (K : Type) [Field K] (n : ℕ) :
    Module.Finite K (homogeneousSubmodule (Fin d) K n) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

lemma layer_finite (J : Ideal (Poly d K)) (n : ℕ) : Module.Finite K (layer J n) := by
  have := hom_finite d K n
  have ht : layer J n ≤ homogeneousSubmodule (Fin d) K n := inf_le_right
  exact Module.Finite.of_injective (Submodule.inclusion ht) (Submodule.inclusion_injective ht)

lemma spans_pow (h : Segment L δ v) (r : ℕ) :
    L^r = Ideal.span (layer (L^r) (r*δ) : Set (Poly d K)) := by
  apply le_antisymm _ (Ideal.span_le.mpr (fun _ hp => hp.1))
  induction r with
  | zero =>
    simp only [pow_zero,zero_mul]
    have hm : (1 : Poly d K) ∈ layer (1 : Ideal (Poly d K)) 0 :=
      ⟨by simp,by simp;exact ⟨1,map_one _⟩⟩
    rw [Ideal.one_eq_top]
    rw [Ideal.one_eq_top] at hm
    exact ((Ideal.eq_top_iff_one _).mpr (Ideal.subset_span hm)).ge
  | succ r ih =>
    have he : L = Ideal.span (BasisSet L δ) := h.lex.1
    rw [pow_succ,Nat.succ_mul]
    calc
      _ ≤ Ideal.span (layer (L^r) (r*δ) : Set (Poly d K)) * Ideal.span (BasisSet L δ) :=
        (mul_le_mul_left ih _).trans (mul_le_mul_right he.le _)
      _ ≤ _ := by
        rw [Ideal.span_mul_span']
        apply Ideal.span_le.mpr
        rintro _ ⟨x,hx,y,⟨a,ha,hy,rfl⟩,rfl⟩
        have hyh : (term (K:=K) a).IsHomogeneous δ := by
          rw [term_eq]; exact isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_sum])
        exact Ideal.subset_span (show x * term a ∈ layer _ _ from
          ⟨Ideal.mul_mem_mul hx.1 hy, IsHomogeneous.mul hx.2 hyh⟩)

lemma comp_layer (h : Segment L δ v) (r : ℕ) (hp : p ∈ L^r) :
    homogeneousComponent (r*δ) p ∈ L^r := by
  rw [spans_pow h r] at hp
  suffices ∀ a, homogeneousComponent (r*δ) (a*p) ∈ L^r by simpa using this 1
  induction hp using Submodule.span_induction with
  | mem p hp =>
    intro a
    have hz := comp_mul (in_layer.mp hp).2 a 0
    rw [zero_add] at hz
    rw [hz]
    exact Ideal.mul_mem_left _ _ (in_layer.mp hp).1
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    intro a
    rw [mul_add,map_add]
    exact add_mem (h₁ a) (h₂ a)
  | smul a x _ ih =>
    intro b
    simpa only [smul_eq_mul,mul_assoc] using ih (b*a)

lemma gen_component [Fintype I] (hF : ∀ i, (F i).IsHomogeneous δ)
    (hp : p ∈ gen F) (m : ℕ) : homogeneousComponent m p ∈ gen F := by
  obtain ⟨P,hP⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [← hP,map_sum]
  apply Ideal.sum_mem
  intro i _
  by_cases hm : δ ≤ m
  · obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hm
    rw [ha,add_comm,comp_mul (hF i)]
    exact Ideal.mul_mem_left _ _ (gen_mem _ _)
  have hmem : P i * F i ∈ homogeneousMaximal d K ^ δ :=
    Ideal.mul_mem_left _ _ (hom_mem (hF i))
  rw [homogeneousComponent_eq_zero' m _ (by
    intro e he
    have := (mem_pow_idealOfVars_iff _ _).mp hmem e he
    omega)]
  exact zero_mem _

end LexCore

-- Replace c by t c - b. The excluded scalars are contained in the eigenvalues
-- of an endomorphism of one homogeneous component of a power of L.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486 Filter
variable {d δ m n : ℕ} {K : Type} [Field K] {I : Type} {F : I → Poly d K}
  {v : Nvec d} {L J : Ideal (Poly d K)} {p q c b : Poly d K}

lemma variation {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (M : K → Submodule K V) (h : ∀ x : V, ∃ y, ∀ t : K, t • x - y ∈ M t) :
    ∀ᶠ t in cofinite, ∀ x, x ∈ M t := by
  classical
  let e := Module.finBasis K V
  choose y hy using fun i => h (e i)
  let T : Module.End K V := e.constr K y
  have ht : ∀ᶠ t in cofinite, ¬T.HasEigenvalue t := T.finite_hasEigenvalue.compl_mem_cofinite
  filter_upwards [ht] with t hn
  let D : Module.End K V := t • LinearMap.id - T
  have hi : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx'
    apply hn
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=x)
    exact ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hx).symm,hx'⟩
  have he : ⊤ ≤ Submodule.comap D (M t) := by
    rw [← e.span_eq,Submodule.span_le,Set.range_subset_iff]
    intro i
    change D (e i) ∈ M t
    simpa [D,T] using hy i t
  intro x
  obtain ⟨a,rfl⟩ := LinearMap.surjective_of_injective hi x
  exact he (Submodule.mem_top (x:=a))

def vary (c b : Poly d K) (F : I → Poly d K) (t : K) := append (C t * c - b) F

lemma vary_span (t : K) :
    gen (vary c b F t) = Ideal.span {C t * c - b} ⊔ gen F := append_span _ _

lemma vary_le (hc : c ∈ L) (hb : b ∈ L) (hh : gen F ≤ L) (t : K) :
    gen (vary c b F t) ≤ L := by
  rw [vary_span]
  exact sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (L.sub_mem (L.mul_mem_left (C t) hc) hb))) hh

lemma vary_reduces [Fintype I] (h : Segment L δ v) (hr : reduces (gen (append c F)) L)
    (hc : c.IsHomogeneous δ) (hF : ∀ i, (F i).IsHomogeneous δ)
    (hb : b ∈ L) (hb' : b.IsHomogeneous δ) :
    ∀ᶠ t in cofinite, reduces (gen (vary c b F t)) L := by
  classical
  have hcL : c ∈ L := hr.1 (gen_mem (append c F) ⊤)
  have hle : gen F ≤ L := gen_le.mpr fun i => hr.1 (gen_mem (append c F) ↑i)
  obtain ⟨r,he⟩ := hr.2
  let W := layer (L^(r+1)) ((r+1)*δ)
  let M (t : K) := gen (vary c b F t) * L^r
  have : Module.Finite K W := layer_finite _ _
  let N (t : K) := Submodule.comap W.subtype ((M t).restrictScalars K)
  have hm : ∀ x : W, ∃ y : W, ∀ t : K, t • x - y ∈ N t := by
    intro x
    have hx : (x : Poly d K) ∈ gen (append c F) * L^r := he.symm ▸ x.property.1
    obtain ⟨P,hP,hPe⟩ := combo.mp hx
    let Q (i : WithTop I) := homogeneousComponent (r*δ) (P i)
    have hQ (i) : Q i ∈ L^r := comp_layer h r (hP i)
    have heq : (∑ i : WithTop I, Q i * append c F i) = (x : Poly d K) := by
      have hx' : (x : Poly d K).IsHomogeneous (r*δ+δ) := by
        rw [← Nat.succ_mul];exact x.property.2
      have ht := congrArg (homogeneousComponent (r*δ+δ)) hPe
      rw [map_sum,homogeneousComponent_eq_self hx'] at ht
      rw [← ht]
      exact sum_congr rfl fun i _ => (comp_mul (append_deg hc hF i) _ _).symm
    change (∑ i : Option I, Q i * append c F i) = _ at heq
    rw [Fintype.sum_option] at heq
    change Q ⊤ * c + (∑ i : I, Q ↑i * F i) = _ at heq
    have hy : Q ⊤ * b ∈ W := by
      apply in_layer.mpr
      rw [pow_succ,Nat.succ_mul]
      exact ⟨Ideal.mul_mem_mul (hQ _) hb,(homogeneousComponent_isHomogeneous _ _).mul hb'⟩
    refine ⟨⟨_,hy⟩,fun t => ?_⟩
    change t • (x : Poly d K) - Q ⊤ * b ∈ M t
    rw [← heq,smul_eq_C_mul]
    have h1 : Q ⊤ * (C t*c-b) ∈ M t :=
      Ideal.mul_mem_mul_rev (gen_mem (vary c b F t) ⊤) (hQ _)
    have h2 : ∑ i : I, Q ↑i * F i ∈ M t :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul_rev
        (gen_mem (vary c b F t) ↑i) (hQ _)
    convert (M t).add_mem h1 ((M t).mul_mem_left (C t) h2) using 1
    ring
  filter_upwards [variation N hm] with t ht
  have ht' := vary_le hcL hb hle t
  refine ⟨ht',r,le_antisymm ?_ ?_⟩
  · rw [pow_succ']
    exact mul_le_mul_left ht' _
  rw [spans_pow h (r+1)]
  exact Ideal.span_le.mpr fun x hx => ht ⟨x,hx⟩

end LexCore

-- If p lies in these varying ideals for cofinitely many t, prove membership
-- in the original ideal. Otherwise the coefficient forms obtained for distinct
-- parameters would be linearly independent in a finite dimensional space.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486 Filter
variable {d δ m n : ℕ} {K : Type} [Field K] {I : Type} {F : I → Poly d K}
  {v : Nvec d} {L J : Ideal (Poly d K)} {p q c b : Poly d K}

lemma scalar_mem {r : K} (hr : r ≠ 0) (hp : C r * p ∈ J) : p ∈ J := by
  have he := J.mul_mem_left (C (r⁻¹)) hp
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hr,map_one,one_mul] at he

lemma sum_aux (i : I → K) (a : I → Poly d K)
    (h : ∀ k, c * (C (i k) * a k) - b * a k - p ∈ J)
    (s : Finset I) (f : I → K) :
    c * (∑ k ∈ s, C (f k * i k) * a k) - b * (∑ k ∈ s, C (f k) * a k)
       - C (∑ k ∈ s, f k) * p ∈ J := by
  rw [mul_sum,mul_sum,map_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib]
  apply Ideal.sum_mem
  intro k _
  rw [map_mul]
  convert J.mul_mem_left (C (f k)) (h k) using 1
  ring

lemma force_zero (i : I → K) (hinj : Function.Injective i) (a : I → Poly d K)
    (h : ∀ k, c * (C (i k) * a k) - b * a k - p ∈ J)
    (hc : ∀ w, c*w ∈ J → b*w ∈ J)
    (hne : p ∉ Ideal.span {c} ⊔ J)
    (s : Finset I) (f : I → K)
    (hm : b * (∑ k ∈ s, C (f k) * a k) ∈ J) : ∀ k ∈ s, f k = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert t s ht ih =>
    have hh := J.add_mem (sum_aux i a h (insert t s) f) hm
    rw [sub_right_comm,sub_add_cancel] at hh
    have hs : (∑ k ∈ insert t s, f k) = 0 := by
      by_contra hy
      apply hne
      apply scalar_mem hy
      have hJ : c * (∑ k ∈ insert t s, C (f k * i k) * a k) ∈ Ideal.span {c} ⊔ J :=
        Submodule.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)))
      simpa only [sub_sub_cancel] using
        (Ideal.span {c} ⊔ J : Ideal (Poly d K)).sub_mem hJ (Submodule.mem_sup_right hh)
    rw [hs,map_zero,zero_mul,sub_zero] at hh
    have hsub := J.sub_mem (hc _ hh) (J.mul_mem_left (C (i t)) hm)
    let g (k) := f k * (i k - i t)
    have hg : b * (∑ k ∈ s, C (g k) * a k) ∈ J := by
      have he : ∀ k, C (g k) * a k =
          C (f k * i k) * a k - C (i t) * (C (f k) * a k) := by
        intro k
        simp only [g,map_mul,map_sub]
        ring
      rw [show (∑ k ∈ s, C (g k) * a k) = ∑ k ∈ insert t s, C (g k) * a k by
        rw [sum_insert ht,show g t = 0 by simp [g],map_zero,zero_mul,zero_add]]
      simp only [he,sum_sub_distrib,← mul_sum]
      rw [mul_sub,mul_left_comm b (C _)]
      exact hsub
    have hz (k : I) (hk : k ∈ s) : f k = 0 := by
      have hn : k ≠ t := by rintro rfl; contradiction
      exact (mul_eq_zero.mp (ih g hg k hk)).resolve_right (sub_ne_zero.mpr (hinj.ne hn))
    rw [sum_insert ht,sum_eq_zero hz,add_zero] at hs
    intro k hk
    rcases mem_insert.mp hk with rfl|hh'
    · exact hs
    exact hz k hh'

lemma specialize [Infinite K] (hc : ∀ w, c*w ∈ J → b*w ∈ J)
    (h : ∀ᶠ t in cofinite, ∃ a : Poly d K, a.IsHomogeneous n ∧
      c * (C t * a) - b*a - p ∈ J) : p ∈ Ideal.span {c} ⊔ J := by
  classical
  by_contra hn
  let S := {t : K | ∃ a : Poly d K, a.IsHomogeneous n ∧ c * (C t * a) - b*a - p ∈ J}
  have hS : S.Infinite := Set.infinite_iff_frequently_cofinite.mpr h.frequently
  have : Infinite S := hS.to_subtype
  have := hom_finite d K n
  choose a ha he using fun t : S => (show ∃ a : Poly d K, a.IsHomogeneous n ∧
    c * (C t.val * a) - b*a - p ∈ J from t.property)
  let A : S → homogeneousSubmodule (Fin d) K n := fun t => ⟨a t,ha t⟩
  have hlin : LinearIndependent K A := by
    apply linearIndependent_iff'.mpr
    intro s f hh
    apply force_zero (fun t : S => t.val) Subtype.val_injective a he hc hn
    have hz : ∑ i ∈ s, C (f i) * a i = 0 := by
      have hx := congrArg (homogeneousSubmodule (Fin d) K n).subtype hh
      simpa only [map_sum,map_smul,Submodule.subtype_apply,A,smul_eq_C_mul,map_zero] using hx
    rw [hz,mul_zero]
    exact zero_mem _
  have := hlin.finite
  exact not_finite S

end LexCore

-- Over a field of characteristic zero, extract coefficients of powers of
-- linear forms to reach the full power of the homogeneous maximal ideal.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486 Filter
variable {d δ m n : ℕ} {K : Type} [Field K] {I : Type} {F : I → Poly d K}
  {v : Nvec d} {L J : Ideal (Poly d K)} {p q c b : Poly d K}

lemma scalar_sep (hp : p ∉ J) :
    ∃ f : Poly d K →ₗ[K] K, f p ≠ 0 ∧ ∀ y ∈ J, f y = 0 := by
  obtain ⟨f,hf,hl⟩ := Submodule.exists_le_ker_of_notMem (p:=J.restrictScalars K) hp
  exact ⟨f,hf,fun _ h => hl h⟩

lemma take_coeff [Infinite K] (p : ℕ → Poly d K) (s : Finset ℕ) (hi : n ∈ s)
    (h : ∀ t : K, (∑ i ∈ s, t^i • p i) ∈ J) : p n ∈ J := by
  by_contra hn
  obtain ⟨f,hf,he⟩ := scalar_sep hn
  let P : Polynomial K := ∑ i ∈ s, Polynomial.C (f (p i)) * Polynomial.X ^ i
  have hz : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hzero (t : K) : Polynomial.eval t P = Polynomial.eval t 0 := by
      have ht := he _ (h t)
      simp only [P,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero]
      simp only [map_sum,map_smul,smul_eq_mul] at ht
      exact (sum_congr rfl fun i _ => mul_comm _ _).trans ht
    simpa [hzero] using (Set.infinite_univ : (Set.univ : Set K).Infinite)
  apply hf
  have hc := congrArg (fun Q : Polynomial K => Q.coeff n) hz
  simpa [P,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,hi] using hc

lemma lower_power [CharZero K] (h : ∀ y : Poly d K, y.IsHomogeneous 1 → p*y^(n+1) ∈ J)
    (i : Fin d) (y : Poly d K) (hy : y.IsHomogeneous 1) :
    p * X i * y^n ∈ J := by
  let b (k : ℕ) := p * (X i ^ k * y^(n+1-k) * (↑((n+1).choose k) : Poly d K))
  have hb : b 1 ∈ J := by
    apply take_coeff b (range (n+2)) (by simp)
    intro t
    have ht := h (C t * X i + y) ((isHomogeneous_C_mul_X _ _).add hy)
    rw [add_pow, mul_sum] at ht
    convert ht using 1
    apply sum_congr rfl
    intro k _
    rw [smul_eq_C_mul,map_pow,mul_pow]
    unfold b
    ring
  apply scalar_mem (r:=((n:K)+1)) (by exact_mod_cast Nat.succ_ne_zero n)
  simpa only [b,pow_one,Nat.add_sub_cancel,Nat.choose_one_right,Nat.cast_add,Nat.cast_one,
    map_add,map_natCast,map_one,mul_comm,mul_left_comm,mul_assoc] using hb

lemma powers_all [CharZero K] (h : ∀ y : Poly d K, y.IsHomogeneous 1 → p*y^n ∈ J)
    (hq : q ∈ homogeneousMaximal d K ^ n) : p*q ∈ J := by
  induction n generalizing p q with
  | zero =>
    have hp := h 0 ((homogeneousSubmodule (Fin d) K 1).zero_mem)
    simp at hp
    exact J.mul_mem_right _ hp
  | succ n ih =>
    rw [pow_succ'] at hq
    induction hq using Submodule.mul_induction_on' with
    | add x hx y hy h₁ h₂ => rw [mul_add];exact J.add_mem h₁ h₂
    | mem_mul_mem x hx y hy =>
      rw [← mul_assoc]
      unfold homogeneousMaximal at hx
      induction hx using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i,rfl⟩ := hz
        exact ih (lower_power h i) hy
      | zero => simp
      | add _ _ _ _ h₁ h₂ =>
        rw [mul_add,add_mul]
        exact add_mem h₁ h₂
      | smul r z _ hz =>
        rw [smul_eq_mul,mul_left_comm p r,mul_assoc r]
        exact J.mul_mem_left _ hz

end LexCore

-- The substitutions X_i ↦ t X_i + a_i X_0 preserve L. Their specialization
-- at t = 0 takes a homogeneous form to a scalar times a pure power.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486 Filter
variable {d δ m n : ℕ} {K : Type} [Field K] {I : Type} {F : I → Poly d K}
  {v : Nvec d} {L J : Ideal (Poly d K)} {p q c b : Poly d K} {j k : Fin d}

lemma first_mult (h : Segment L δ v) (hf : First v j) (hk : k.val = 0)
    (hp : p.IsHomogeneous δ) (hm : X k ∣ p) : p ∈ L := by
  apply (valid_L h).mp
  rw [valid_iff]
  have ht : p ∈ Ideal.span (X '' ({k} : Set (Fin d))) := by
    rw [Set.image_singleton,Ideal.mem_span_singleton]
    exact hm
  intro t he
  have h0 := mem_ideal_span_X_image.mp ht t he
  simp at h0
  refine ⟨by rw [hom_degree hp he],(wt_term_iff _ _).mpr (le_of_lt ?_)⟩
  have hkj : k < j := by have := hf.ge;omega
  exact (show lexLess v t from ⟨k,by intro i hi;omega,by rw [hf.prev k hkj];omega⟩)

lemma first_valid (hf : First v j) (hk : k.val = 0)
    (hd : 2 ≤ δ) : Valid v 2 δ ((X k : Poly d K)^δ) := by
  rw [valid_iff,X_pow_eq_monomial]
  intro t ht
  have he : Finsupp.single k δ = t := by
    by_contra hne
    simp [mem_support_iff,coeff_monomial,hne] at ht
  subst t
  let q := zz (Finsupp.single k δ : Exp d)
  have hv := hf.prev k (by have := hf.ge;omega)
  have hz : 0 ≤ wt v q 2 k := by
    simp [wt,hv,zz,q]
  have hr : left v q 2 (k.val+1) ≤ 0 := by
    rw [left_step,wt,hv,hk,left]
    simp [q,zz]
    omega
  refine ⟨by simp,fun i => ?_⟩
  rcases eq_or_ne i k with rfl|hne
  · exact hz
  have hr' : left v q 2 i.val ≤ 0 :=
    left_nonpos (m:=k.val+1) (by omega) i.isLt.le hr (fun _ _ _ => Int.natCast_nonneg _)
  exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hr').trans
    (Int.natCast_nonneg _))

def move (k : Fin d) (a : Fin d → K) (t : K) : Poly d K →ₐ[K] Poly d K :=
  aeval fun i => C t * X i + C (a i) * X k

lemma move_X (k : Fin d) (a : Fin d → K) (t : K) (i : Fin d) :
    move k a t (X i) = C t * X i + C (a i) * X k := aeval_X _ _

lemma move_C (k : Fin d) (a : Fin d → K) (t r : K) :
    move k a t (C r) = C r := by simp [move]

lemma move_deg (k : Fin d) (a : Fin d → K) (t : K) (hp : p.IsHomogeneous n) :
    (move k a t p).IsHomogeneous n := by
  simpa only [move,one_mul] using hp.aeval (fun i => C t * X i + C (a i) * X k)
    (fun i => (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _))

lemma move_component (k : Fin d) (a : Fin d → K) (t : K) (p : Poly d K) (n : ℕ) :
    homogeneousComponent n (move k a t p) = move k a t (homogeneousComponent n p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial u r =>
    have hp := isHomogeneous_monomial (σ:=Fin d) r (rfl : u.degree = _)
    rw [homogeneousComponent_of_mem (move_deg k a t hp),homogeneousComponent_of_mem hp]
    split <;> simp
  | add x y hx hy => simp only [map_add,hx,hy]

lemma move_eval (k : Fin d) (a : Fin d → K) (hp : p.IsHomogeneous n) :
    move k a 0 p = C (eval a p) * X k ^ n := by
  rw [p.as_sum,map_sum,map_sum,map_sum,sum_mul]
  apply sum_congr rfl
  intro u hu
  rw [← hom_degree hp hu]
  simp only [move,aeval_monomial,eval_monomial,map_zero,zero_mul,zero_add,mul_pow,
    Finsupp.prod,Finsupp.degree_apply,prod_mul_distrib,prod_pow_eq_pow_sum,map_mul,map_prod,map_pow,
    algebraMap_eq]
  ring

lemma move_mod (k : Fin d) (a : Fin d → K) (t : K) (p : Poly d K) :
    X k ∣ move k a t p - move k (0 : Fin d → K) t p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add,map_add,add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,move_X,move_X,Pi.zero_apply,map_zero,zero_mul,add_zero,
      mul_add,add_sub_right_comm,← sub_mul]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

lemma move_mem (h : Segment L δ v) (hf : First v j) (hk : k.val = 0)
    (a : Fin d → K) (t : K) (hp : p ∈ L) : move k a t p ∈ L := by
  have he : L = Ideal.span (BasisSet L δ) := h.lex.1
  rw [he] at hp
  induction hp using Submodule.span_induction with
  | mem p ht =>
    obtain ⟨b,hb,hm,rfl⟩ := ht
    have hh : (term (K:=K) b).IsHomogeneous δ := by
      rw [term_eq]
      exact isHomogeneous_monomial _ (by simpa [Finsupp.degree_eq_sum])
    have hx := first_mult h hf hk ((move_deg k a t hh).sub
      (move_deg k (0 : Fin d → K) t hh)) (move_mod k a t _)
    have hy : move k (0 : Fin d → K) t (term b) ∈ L := by
      simp only [term,map_prod,map_pow,move_X,Pi.zero_apply,map_zero,zero_mul,add_zero,
        mul_pow,prod_mul_distrib]
      exact L.mul_mem_left _ hm
    simpa using L.add_mem hx hy
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact L.add_mem h₁ h₂
  | smul a p _ hp => rw [smul_eq_mul,map_mul];exact L.mul_mem_left _ hp

end LexCore

-- For generic t the substitution is invertible. Separate by a linear
-- functional to pass membership in a reduction to the value at t = 0.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486 Filter
variable {d δ m n : ℕ} {K : Type} [Field K] {I : Type} {F : I → Poly d K}
  {v : Nvec d} {L J : Ideal (Poly d K)} {p q : Poly d K} {j k : Fin d}

lemma move_comp {a b : Fin d → K} {t u : K} (hut : u*t = 1)
    (hb : ∀ i, u*a i + b i*(t+a k) = 0) (p : Poly d K) :
    move k a t (move k b u p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [move_C,move_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,move_X,map_add,map_mul,map_mul,move_C,move_C,move_X,move_X]
    congr 1
    have ht : (C u : Poly d K)*C t = 1 := by rw [← map_mul,hut,map_one]
    have hi := congrArg (C : K →+* Poly d K) (hb i)
    rw [map_add,map_mul,map_mul,map_add,map_zero] at hi
    linear_combination X i * ht + X k * hi

lemma core_invariance {R : Type} [CommRing R] {L J : Ideal R} {p : R}
    (M N : R →+* R) (hl : ∀ q, M (N q) = q) (hr' : ∀ q, N (M q) = q)
    (hM : ∀ q ∈ L, M q ∈ L) (hN : ∀ q ∈ L, N q ∈ L)
    (hp : p ∈ core L) (hr : reduces J L) : M p ∈ J := by
  have he : L.map N = L := by
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr hN
    intro q hq
    exact hr' q ▸ Ideal.mem_map_of_mem N (hM q hq)
  have hred : reduces (J.map N) L := by
    obtain ⟨hle,r,heq⟩ := hr
    refine ⟨(Ideal.map_mono hle).trans he.le,r,?_⟩
    have hx := congrArg (Ideal.map N) heq
    rwa [Ideal.map_mul,Ideal.map_pow,Ideal.map_pow,he] at hx
  have hs : J.map N ≤ Ideal.comap M J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    change M (N y) ∈ J
    rwa [hl]
  exact hs (hred.mem hp)

lemma move_core (h : Segment L δ v) (hf : First v j) (hk : k.val = 0)
    (a : Fin d → K) (t : K) (ht : t ≠ 0) (ht' : t+a k ≠ 0)
    (hp : p ∈ core L) (hr : reduces J L) : move k a t p ∈ J := by
  let b := fun i => -a i * t⁻¹ * (t+a k)⁻¹
  let M := move k a t
  let N := move k b t⁻¹
  have hl (q) : M (N q) = q := move_comp (inv_mul_cancel₀ ht)
    (by intro i;unfold b;field_simp;ring) _
  have hr' (q) : N (M q) = q := move_comp (mul_inv_cancel₀ ht)
    (by intro i;unfold b;field_simp;ring) _
  exact core_invariance M.toRingHom N.toRingHom hl hr'
    (fun _ hq => move_mem h hf hk a t hq) (fun _ hq => move_mem h hf hk b _ hq) hp hr

lemma move_polynomial (k : Fin d) (a : Fin d → K) (p : Poly d K)
    (f : Poly d K →ₗ[K] K) :
    ∃ Q : Polynomial K, ∀ t, Q.eval t = f (move k a t p) := by
  induction p using MvPolynomial.induction_on generalizing f with
  | C c => exact ⟨Polynomial.C (f (C c)),fun _ => by rw [Polynomial.eval_C,move_C]⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp f
    obtain ⟨Q,hQ⟩ := hq f
    exact ⟨P+Q,fun t => by rw [Polynomial.eval_add,hP,hQ,map_add,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp (f.comp (LinearMap.mulRight K (X i)))
    obtain ⟨Q,hQ⟩ := hp (f.comp (LinearMap.mulRight K (X k)))
    refine ⟨Polynomial.X * P + Polynomial.C (a i) * Q,fun t => ?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C,hP,hQ,map_mul,move_X,mul_add,
      mul_left_comm _ (C t),mul_left_comm _ (C (a i)),← smul_eq_C_mul,← smul_eq_C_mul,
      map_add,map_smul,map_smul]
    rfl

lemma move_limit [Infinite K] (h : Segment L δ v) (hf : First v j) (hk : k.val = 0)
    (a : Fin d → K) (hp : p ∈ core L) (hr : reduces J L) : move k a 0 p ∈ J := by
  by_contra hn
  obtain ⟨f,hf',hker⟩ := scalar_sep hn
  obtain ⟨Q,hQ⟩ := move_polynomial k a p f
  have hz : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_iff_frequently_cofinite.mpr
    apply Eventually.frequently
    filter_upwards [eventually_cofinite_ne (0:K),eventually_cofinite_ne (-a k)] with t ht hta
    change Q.eval t = 0
    rw [hQ]
    exact hker _ (move_core h hf hk a t ht (by intro e;exact hta (eq_neg_of_add_eq_zero_left e)) hp hr)
  apply hf'
  rw [← hQ,hz,Polynomial.eval_zero]

lemma forced_power [Infinite K] [Fintype I] (h : Segment L δ v) (hf : First v j)
    (hk : k.val = 0) (hp : p ∈ core L) (hm : homogeneousComponent m p ≠ 0)
    (hmn : m ≤ n) (hr : reduces (gen F) L) (hF : ∀ i, (F i).IsHomogeneous δ) :
    X k ^ n ∈ gen F := by
  obtain ⟨a,ha⟩ : ∃ a : Fin d → K, eval a (homogeneousComponent m p) ≠ 0 := by
    by_contra! he
    exact hm (MvPolynomial.funext (fun a => by rw [he,map_zero]))
  have ht := gen_component hF (move_limit h hf hk a hp hr) m
  rw [move_component,move_eval k a (homogeneousComponent_isHomogeneous _ _)] at ht
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  exact Ideal.mul_mem_right _ _ (scalar_mem ha ht)

end LexCore

-- Iterate specialization with c = X_0^δ and b = X_0^(δ-1) y. At each step
-- the identity X_0 b = y c trades one factor of X_0 for a linear form y.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486 Filter
variable {d δ m n : ℕ} {K : Type} [Field K] {I : Type} {F : I → Poly d K}
  {v : Nvec d} {L J : Ideal (Poly d K)} {p q c b y : Poly d K} {j k : Fin d}

lemma hom_split [Fintype I] (hF : ∀ i, (F i).IsHomogeneous δ)
    (hc : c.IsHomogeneous δ) (hp : p.IsHomogeneous (n+δ))
    (hm : p ∈ Ideal.span {c} ⊔ gen F) :
    ∃ a : Poly d K, a.IsHomogeneous n ∧ c*a - p ∈ gen F := by
  obtain ⟨u,hu,w,hw,huw⟩ := Submodule.mem_sup.mp hm
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hu
  have he := congrArg (homogeneousComponent (n+δ)) huw
  rw [map_add,mul_comm c,comp_mul hc,homogeneousComponent_eq_self hp] at he
  refine ⟨_,homogeneousComponent_isHomogeneous n a,?_⟩
  rw [mul_comm c,← he,sub_add_cancel_left]
  exact neg_mem (gen_component hF hw _)

variable [Fintype I]

def often_in (F : I → Poly d K) (c b p : Poly d K) : Prop :=
  ∀ᶠ t in cofinite, p ∈ gen (vary c b F t)

lemma vary_special [Infinite K]
    (hF : ∀ i, (F i).IsHomogeneous δ) (hc : c.IsHomogeneous δ) (hb : b.IsHomogeneous δ)
    (hcancel : ∀ w, c*w ∈ gen F → b*w ∈ gen F)
    (hp : p.IsHomogeneous (n+δ)) (h : often_in F c b p) :
    p ∈ Ideal.span {c} ⊔ gen F := by
  apply specialize (n:=n) hcancel
  unfold often_in at h
  filter_upwards [h] with t ht
  rw [vary_span] at ht
  obtain ⟨a,ha,he⟩ := hom_split hF ((hc.C_mul t).sub hb) hp ht
  exact ⟨a,ha,by convert he using 1;ring⟩

omit [Fintype I] in
lemma vary_next (h : often_in F c b p) {a : Poly d K} (he : c*a-p ∈ gen F) :
    often_in F c b (b*a) := by
  unfold often_in at *
  filter_upwards [h] with t ht
  let M := gen (vary c b F t)
  have hle : gen F ≤ M := by rw [show M = _ from vary_span t]; exact le_sup_right
  have hx : c*a ∈ M := by simpa using M.add_mem (hle he) ht
  have hy : C t * c - b ∈ M := gen_mem (vary c b F t) ⊤
  convert M.sub_mem (M.mul_mem_left (C t) hx) (M.mul_mem_right a hy) using 1
  ring

lemma transfer_power [Infinite K] (hF : ∀ i, (F i).IsHomogeneous δ)
    (hc : c.IsHomogeneous δ) (hb : b.IsHomogeneous δ)
    (hcancel : ∀ w, c*w ∈ gen F → b*w ∈ gen F)
    (hc' : X k * b = y * c)
    (h : often_in F c b (X k ^ (n+δ))) :
    X k ^ (n+δ) * y ^ (n+δ) ∈
      gen F ⊔ Ideal.span {X k ^ (n+δ)} * (Ideal.span {c} ⊔ gen F) := by
  have ha (r : ℕ) : ∃ p : Poly d K, p.IsHomogeneous (n+δ) ∧ often_in F c b p ∧
      X k ^ r * p - X k ^ (n+δ) * y ^ r ∈ gen F := by
    induction r with
    | zero => exact ⟨_,isHomogeneous_X_pow k _,h,by simp⟩
    | succ r ih =>
      obtain ⟨p,hp,ht,he⟩ := ih
      obtain ⟨a,ha,hg⟩ := hom_split hF hc hp (vary_special hF hc hb hcancel hp ht)
      refine ⟨b*a,by rw [Nat.add_comm]; exact hb.mul ha,vary_next ht hg,?_⟩
      have hm := (gen F).add_mem ((gen F).mul_mem_left (X k^r * y) hg) ((gen F).mul_mem_left y he)
      rw [pow_succ,pow_succ y]
      convert hm using 1
      linear_combination X k ^ r * a * hc'
  obtain ⟨p,hp,ht,he⟩ := ha (n+δ)
  have hm := vary_special hF hc hb hcancel hp ht
  have hg : X k^(n+δ) * p ∈ Ideal.span {X k^(n+δ)} * (Ideal.span {c} ⊔ gen F) :=
    Ideal.mem_span_singleton_mul.mpr ⟨p,hm,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,neg_mem he,_,hg,by ring⟩

variable [LinearOrder I]

lemma cancel_first (h : Segment L δ v) (hf : First v j) (hk : k.val = 0)
    (hd : 2 ≤ δ) (hi : Fintype.card I < d)
    (hr : reduces (gen (append (X k ^ δ) F)) L)
    (hp : p ∈ L) (hm : X k ^ m * p ∈ gen F) : p ∈ gen F := by
  induction m with
  | zero => simpa using hm
  | succ m ih =>
    apply ih
    apply cancel_aux h hf hi hr (first_valid hf hk hd) (L.mul_mem_left _ hp)
    have ht := (gen F).mul_mem_left (X k ^ (δ-1)) hm
    rwa [pow_succ' (X k) m,mul_assoc,← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ δ)] at ht

lemma vary_all [CharZero K] (h : Segment L δ v) (hf : First v j) (hk : k.val = 0)
    (hd : 2 ≤ δ) (hi : Fintype.card I < d)
    (hr : reduces (gen (append (X k ^ δ) F)) L)
    (hF : ∀ i, (F i).IsHomogeneous δ)
    (hp : p ∈ core L) (hm : homogeneousComponent m p ≠ 0) (hmn : m ≤ n+δ)
    (hy : y.IsHomogeneous 1) :
    X k ^ (n+δ) * y ^ (n+δ) ∈
      gen F ⊔ Ideal.span {X k ^ (n+δ)} * (Ideal.span {X k ^ δ} ⊔ gen F) := by
  let c : Poly d K := X k ^ δ
  let b : Poly d K := X k ^ (δ-1) * y
  have hc : c.IsHomogeneous δ := isHomogeneous_X_pow _ _
  have hb : b.IsHomogeneous δ := by
    have h' := (isHomogeneous_X_pow k (δ-1)).mul hy
    rw [Nat.sub_add_cancel (by omega : 1 ≤ δ)] at h'
    exact h'
  have hbL : b ∈ L := first_mult h hf hk hb
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _)
  have hcan (w : Poly d K) (hw : c*w ∈ gen F) : b*w ∈ gen F := by
    apply cancel_first (m:=δ) h hf hk hd hi hr (L.mul_mem_right _ hbL)
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ hw
  have hbc : X k * b = y * c := by
    unfold b c
    rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ δ),mul_comm]
  apply transfer_power hF hc hb hcan hbc
  unfold often_in
  filter_upwards [vary_reduces h hr hc hF hbL hb] with t ht
  exact forced_power h hf hk hp hm hmn ht (append_deg ((hc.C_mul _).sub hb) hF)

end LexCore

-- A nonzero component below cut would force the entire truncation at cut - 1
-- into one homogeneous reduction. This contradicts fails_high.
namespace LexCore
open Finset MvPolynomial OMA.S_arxiv_2303_10486
variable {d δ m n : ℕ} {K : Type} [Field K] [CharZero K] {I : Type}
  {v : Nvec d} {L : Ideal (Poly d K)} {p : Poly d K} {j k : Fin d}

lemma no_low (h : Segment L δ v) (hf : First v j) (hd : 2 ≤ δ)
    (hn : (δ:ℤ)+n = cut δ j-1)
    (hp : p ∈ core L) (hmn : m ≤ n+δ) : homogeneousComponent m p = 0 := by
  by_contra hm
  let k : Fin d := ⟨0,by have := j.isLt;omega⟩
  have hk : k.val = 0 := rfl
  let c : Poly d K := X k ^ δ
  have hc : c.IsHomogeneous δ := isHomogeneous_X_pow _ _
  have hcL : c ∈ L := first_mult h hf hk hc (dvd_pow_self _ (by omega))
  have hc' : c ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  obtain ⟨F,hF,hr⟩ := small_family h (by omega) (by have := j.isLt;omega) hc hc' hcL
  have hfcard : Fintype.card (Fin (d-1)) < d := by simp;have := j.isLt;omega
  have hicard : Fintype.card (WithTop (Fin (d-1))) = d := by
    rw [card_top];have := j.isLt;omega
  let A := gen (append c F)
  have ha : A = Ideal.span {c} ⊔ gen F := append_span _ _
  have hpow (y : Poly d K) (hy : y.IsHomogeneous 1) :
      X k ^ (n+δ) * y ^ (n+δ) ∈ gen F ⊔ Ideal.span {X k ^ (n+δ)} * A := by
    rw [ha]
    exact vary_all h hf hk hd hfcard hr hF hp hm hmn hy
  apply fails_high h hf hd hicard hr (append_deg hc hF) hn
  intro q hq
  obtain ⟨hqL,hq'⟩ := (LM_iff h).mp hq
  rw [Nat.add_comm δ] at hq'
  obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp (powers_all hpow hq')
  obtain ⟨y,hy,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
  have hdiff : q-y ∈ gen F := by
    apply cancel_first (m:=n+δ) h hf hk hd hfcard hr (L.sub_mem hqL (hr.1 hy))
    rw [mul_sub,← he,add_sub_cancel_right]
    exact hw
  have hsub : gen F ≤ A := ha.symm ▸ le_sup_right
  exact (sub_add_cancel q y) ▸ A.add_mem (hsub hdiff) hy

lemma upper (h : Segment L δ v) (hf : First v j) (hd : 2 ≤ δ)
    (hn : (δ:ℤ)+n = cut δ j) : core L ≤ L * homogeneousMaximal d K ^ n := by
  intro p hp
  apply (LM_iff h).mpr
  refine ⟨(reduces.refl L).mem hp,?_⟩
  apply (mem_pow_idealOfVars_iff _ _).mpr
  intro m hm
  by_contra! he
  have hl := cut_ge hf (show (2:ℤ) ≤ δ by exact_mod_cast hd)
  have hz := no_low (m:=m.degree) (n:=n-1) h hf hd (by omega) hp (by omega)
  have hh := coeff_homogeneousComponent m.degree p m
  rw [hz,coeff_zero,if_pos rfl] at hh
  exact (mem_support_iff.mp hm) hh.symm

end LexCore
end

open LexCore OMA.S_arxiv_2303_10486

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_10486.main := by
  intro d K hK hzero L δ g hd hg hheight hlex
  have hne : L ≠ ⊥ := by
    intro he
    rw [he,Ideal.height_bot] at hheight
    have : (0:ℕ) = g := by exact_mod_cast hheight
    omega
  obtain ⟨v,h⟩ := get_segment hlex hne
  obtain ⟨j,hf,hg'⟩ := first_index h hd hg hheight
  have hcut : (δ:ℤ) + ((d * (δ - 2) + g + 1 - δ : ℕ) : ℤ) = cut δ j := by
    have hl := cut_ge hf (show (2:ℤ) ≤ δ by exact_mod_cast hd)
    have ht : ((d * (δ - 2) + g + 1 : ℕ) : ℤ) = cut δ j := by
      rw [hg',cut,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd]
      push_cast
      ring
    omega
  exact le_antisymm (upper h hf hd hcut) (lower h hf hcut)
