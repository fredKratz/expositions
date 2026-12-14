import OMAStatements.S_oeis_a370237

/-!
# Genus-three set partitions (OEIS A370237)

The formula is due to Coquereaux and Zuber (arXiv:2305.01100); an earlier
univariate argument is linked from PR #171143, which is not a dependency.
This is a direct combinatorial proof using transitive star transpositions,
in the spirit of Goulden and Jackson, J. Algebra 321 (2009), 1826-1835.
Their enumeration theorem is not assumed.

Label blocks by order of first appearance. Conjugating successive swaps
turns the word into a star-transposition history, with identity letters at
repetitions. A cycle-count invariant identifies the genus with the number
of times the pivot joins an already present different cycle. We need only
mark the split-off cycles that will eventually be rejoined. We sum over
possible markings, accounting for each possible letter at a join.

With j joins still to make and l marked circles of lengths 1+r_i, write
the ordinary series of completions, for pivot cycle length 1+B, as

  X^(2*j-l) * c^(B+2+sum(1+r_i)) * U(j,B,r),

where c=1+X*c^2, p=(c-1)/(2-c). The tables below give U in the basis
choose(B,a) * product choose(r_i,d_i) * p^q. We verify both the ordinary
step and every exceptional transition as polynomial identities by kernel
reduction. There is no interpolation in n or assumed bound on its range.
Finally square-root differentiation gives the coefficients for all n >= 8.
-/

/-! ## A370Part -/

section
namespace A370

abbrev Partition (n : ℕ) := Finpartition (Finset.univ : Finset (Fin n))

def Canonical {n : ℕ} (w : Fin n → Fin n) : Prop :=
  ∀ i j : Fin n, j < w i → ∃ k : Fin n, k < i ∧ w k = j

def Word (n : ℕ) := {w : Fin n → Fin n // Canonical w}

private def fiberSetoid {n : ℕ} (w : Fin n → Fin n) : Setoid (Fin n) where
  r i j := w i = w j
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private instance fiberDecidable {n : ℕ} (w : Fin n → Fin n) :
    DecidableRel (fiberSetoid w).r :=
  fun i j => inferInstanceAs (Decidable (w i = w j))

noncomputable def fromWord {n : ℕ} (w : Fin n → Fin n) : Partition n := by
  classical
  exact Finpartition.ofSetoid (fiberSetoid w)

theorem fromWord_part {n : ℕ} (w : Fin n → Fin n) (i : Fin n) :
    (fromWord w).part i = Finset.univ.filter (fun j => w j = w i) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := Finpartition.mem_part_ofSetoid_iff_rel (s := fiberSetoid w) (a := i) (b := j)
  change j ∈ (fromWord w).part i ↔ w i = w j at h
  exact h.trans eq_comm

private noncomputable def rep {n : ℕ} (P : Partition n) (i : Fin n) : Fin n :=
  (P.part i).min' (P.part_nonempty.2 (Finset.mem_univ i))

private theorem rep_mem {n : ℕ} (P : Partition n) (i : Fin n) :
    rep P i ∈ P.part i := Finset.min'_mem _ _

private theorem rep_le {n : ℕ} (P : Partition n) (i : Fin n) : rep P i ≤ i :=
  Finset.min'_le _ i (P.mem_part (Finset.mem_univ i))

private theorem rep_eq_iff {n : ℕ} (P : Partition n) (i j : Fin n) :
    rep P i = rep P j ↔ P.part i = P.part j := by
  constructor
  · intro h
    have hi := rep_mem P i
    have hj := rep_mem P j
    rw [← h] at hj
    exact ((P.mem_part_iff_part_eq_part (Finset.mem_univ (rep P i)) (Finset.mem_univ i)).mp hi).symm.trans
      ((P.mem_part_iff_part_eq_part (Finset.mem_univ (rep P i)) (Finset.mem_univ j)).mp hj)
  · intro h
    unfold rep
    congr

private noncomputable def reps {n : ℕ} (P : Partition n) : Finset (Fin n) :=
  Finset.univ.image (rep P)

private theorem reps_card_le {n : ℕ} (P : Partition n) : (reps P).card ≤ n := by
  simpa only [Fintype.card_fin, Finset.card_univ] using
    (Finset.card_le_univ (s := reps P))

private theorem rep_idem {n : ℕ} (P : Partition n) (i : Fin n) :
    rep P (rep P i) = rep P i :=
  (rep_eq_iff P _ _).mpr ((P.mem_part_iff_part_eq_part
    (Finset.mem_univ _) (Finset.mem_univ _)).mp (rep_mem P i))

private noncomputable def rankRep {n : ℕ} (P : Partition n) (i : Fin n) : Fin (reps P).card :=
  ((reps P).orderIsoOfFin rfl).symm
    ⟨rep P i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

noncomputable def toWord {n : ℕ} (P : Partition n) (i : Fin n) : Fin n :=
  Fin.castLE (reps_card_le P) (rankRep P i)

theorem toWord_eq_iff {n : ℕ} (P : Partition n) (i j : Fin n) :
    toWord P i = toWord P j ↔ P.part i = P.part j := by
  rw [← rep_eq_iff P]
  unfold toWord rankRep
  constructor
  · intro h
    have h' := (Fin.castLE_injective (reps_card_le P)) h
    exact congrArg Subtype.val (((reps P).orderIsoOfFin rfl).symm.injective h')
  · intro h
    congr

theorem toWord_canonical {n : ℕ} (P : Partition n) : Canonical (toWord P) := by
  intro i j h
  let j' : Fin (reps P).card := ⟨j.val, lt_trans h (rankRep P i).isLt⟩
  let e := (reps P).orderIsoOfFin rfl
  let k : Fin n := (e j').val
  have hj : j' < rankRep P i := h
  have hk : k < rep P i := by
    have hh : e j' < e (rankRep P i) := e.strictMono hj
    change (e j').val < (e (rankRep P i)).val at hh
    have hri : e (rankRep P i) = ⟨rep P i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ :=
      e.apply_symm_apply _
    rw [hri] at hh
    exact hh
  have hkr : rep P k = k := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (e j').property
    have hx' : rep P x = k := hx
    rw [← hx', rep_idem]
  refine ⟨k, lt_of_lt_of_le hk (rep_le P i), ?_⟩
  have hr : rankRep P k = j' := by
    apply e.injective
    rw [rankRep, OrderIso.apply_symm_apply]
    exact Subtype.ext hkr
  apply Fin.ext
  change (rankRep P k).val = j'.val
  exact congrArg Fin.val hr

private theorem by_parts {n : ℕ} {P Q : Partition n}
    (h : ∀ i, P.part i = Q.part i) : P = Q := by
  apply Finpartition.ext
  ext b
  constructor
  · intro hb
    obtain ⟨i, _, hi⟩ := P.part_surjOn hb
    rw [← hi, h]
    exact Q.part_mem.mpr (Finset.mem_univ _)
  · intro hb
    obtain ⟨i, _, hi⟩ := Q.part_surjOn hb
    rw [← hi, ← h]
    exact P.part_mem.mpr (Finset.mem_univ _)

theorem canonical_unique {n : ℕ} {w v : Fin n → Fin n} (hw : Canonical w) (hv : Canonical v)
    (h : ∀ i j, w i = w j ↔ v i = v j) : w = v := by
  funext i
  apply (WellFounded.induction (InvImage.wf Fin.val Nat.lt_wfRel.wf) i)
  intro i ih
  by_contra hn
  rcases lt_or_gt_of_ne hn with hh | hh
  · obtain ⟨k, hk, hki⟩ := hv i (w i) hh
    have hek : w k = v k := ih k hk
    have hwki : w k = w i := hek.trans hki
    exact hn (hki.symm.trans ((h k i).mp hwki))
  · obtain ⟨k, hk, hki⟩ := hw i (v i) hh
    have hek : w k = v k := ih k hk
    have hvki : v k = v i := hek.symm.trans hki
    exact hn (((h k i).mpr hvki).symm.trans hki)

theorem toWord_part {n : ℕ} (P : Partition n) (i : Fin n) :
    P.part i = Finset.univ.filter (fun j => toWord P j = toWord P i) := by
  ext j
  exact (P.mem_part_iff_part_eq_part (Finset.mem_univ j) (Finset.mem_univ i)).trans
    ((toWord_eq_iff P j i).symm.trans (by simp))

noncomputable def partEquiv (n : ℕ) : Partition n ≃ Word n where
  toFun P := ⟨toWord P, toWord_canonical P⟩
  invFun w := fromWord w.val
  left_inv P := by
    apply by_parts
    intro i
    exact (fromWord_part (toWord P) i).trans (toWord_part P i).symm
  right_inv w := by
    apply Subtype.ext
    apply canonical_unique (toWord_canonical _) w.property
    intro i j
    rw [toWord_eq_iff]
    constructor
    · intro h
      have hi := (fromWord w.val).mem_part (Finset.mem_univ i)
      rw [h, fromWord_part] at hi
      exact (Finset.mem_filter.mp hi).2
    · intro h
      rw [fromWord_part, fromWord_part, h]

theorem partEquiv_part {n : ℕ} (P : Partition n) (i : Fin n) :
    P.part i = Finset.univ.filter (fun j => (partEquiv n P).val j = (partEquiv n P).val i) :=
  toWord_part P i

theorem partEquiv_card {n : ℕ} (P : Partition n) :
    P.parts.card = (Finset.univ.image (partEquiv n P).val).card := by
  classical
  symm
  apply Finset.card_bij (fun k hk => Finset.univ.filter (fun j => (partEquiv n P).val j = k))
  · intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    rw [← partEquiv_part]
    exact P.part_mem.mpr (Finset.mem_univ _)
  · intro k hk l hl h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    have hi : i ∈ Finset.univ.filter (fun j => (partEquiv n P).val j = (partEquiv n P).val i) := by simp
    rw [h] at hi
    exact (Finset.mem_filter.mp hi).2
  · intro b hb
    obtain ⟨i, _, hi⟩ := P.part_surjOn hb
    refine ⟨(partEquiv n P).val i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (partEquiv_part P i).symm.trans hi

end A370
end

/-! ## A370Prev -/

section
namespace A370

def fiber {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) (d : κ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => w j = d)

theorem mem_fiber {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) (d : κ) (j : Fin n) : j ∈ fiber w d ↔ w j = d := by
  simp [fiber]

/-- The same cyclic predecessor expression as on the frozen partition, applied to a fiber. -/
def cycPrev {n : ℕ} (B : Finset (Fin n)) (i : Fin n) : Fin n :=
  if h : (B.filter (· < i)).Nonempty then (B.filter (· < i)).max' h
  else if h' : B.Nonempty then B.max' h' else i

def wordPrev {κ : Type*} [DecidableEq κ] {n : ℕ} (w : Fin n → κ) (i : Fin n) : Fin n :=
  cycPrev (fiber w (w i)) i

def First {κ : Type*} {n : ℕ} (w : Fin n → κ) (i : Fin n) : Prop :=
  ∀ j : Fin n, j < i → w j ≠ w i

def Last {κ : Type*} {n : ℕ} (w : Fin n → κ) (d : κ) (i : Fin n) : Prop :=
  w i = d ∧ ∀ j : Fin n, w j = d → j ≤ i

theorem last_fiber {κ : Type*} [DecidableEq κ] {n : ℕ} {w : Fin n → κ}
    {d : κ} (h : (fiber w d).Nonempty) : Last w d ((fiber w d).max' h) := by
  exact ⟨(mem_fiber _ _ _).mp (Finset.max'_mem _ _),
    fun j hj => Finset.le_max' _ _ ((mem_fiber _ _ _).mpr hj)⟩

theorem wordPrev_of_first {κ : Type*} [DecidableEq κ] {n : ℕ} {w : Fin n → κ}
    {i j : Fin n} (hi : First w i) (hj : Last w (w i) j) : wordPrev w i = j := by
  have h₁ : ¬ ((fiber w (w i)).filter (· < i)).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨hx₁,hx₂⟩ := Finset.mem_filter.mp hx
    exact hi x hx₂ ((mem_fiber _ _ _).mp hx₁)
  have h₂ : (fiber w (w i)).Nonempty := ⟨i,(mem_fiber _ _ _).mpr rfl⟩
  simp only [wordPrev,cycPrev,dif_neg h₁,dif_pos h₂]
  exact le_antisymm
    (Finset.max'_le _ _ _ (fun x hx => hj.2 x ((mem_fiber _ _ _).mp hx)))
    (Finset.le_max' _ _ ((mem_fiber _ _ _).mpr hj.1))

theorem wordPrev_of_prior {κ : Type*} [DecidableEq κ] {n : ℕ} {w : Fin n → κ}
    {i j : Fin n} (hji : j < i) (hj : w j = w i)
    (hm : ∀ x : Fin n, x < i → w x = w i → x ≤ j) : wordPrev w i = j := by
  have hjm : j ∈ (fiber w (w i)).filter (· < i) :=
    Finset.mem_filter.mpr ⟨(mem_fiber _ _ _).mpr hj,hji⟩
  simp only [wordPrev,cycPrev,dif_pos (show ((fiber w (w i)).filter (· < i)).Nonempty from ⟨j,hjm⟩)]
  exact le_antisymm
    (Finset.max'_le _ _ _ (fun x hx => hm x (Finset.mem_filter.mp hx).2
      ((mem_fiber _ _ _).mp (Finset.mem_filter.mp hx).1)))
    (Finset.le_max' _ _ hjm)

theorem wordPrev_prior_spec {κ : Type*} [DecidableEq κ] {n : ℕ} {w : Fin n → κ}
    (i : Fin n) (hn : ¬ First w i) :
    wordPrev w i < i ∧ w (wordPrev w i) = w i ∧
      ∀ x : Fin n, x < i → w x = w i → x ≤ wordPrev w i := by
  classical
  obtain ⟨x,hxi,hx⟩ : ∃ x : Fin n, x < i ∧ w x = w i := by
    simpa [First, not_forall, Classical.not_imp] using hn
  let S := (fiber w (w i)).filter (· < i)
  have h : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨(mem_fiber _ _ _).mpr hx,hxi⟩⟩
  change _ ∧ _ ∧ _
  have hp : wordPrev w i = S.max' h := by simp [wordPrev,cycPrev,S,h]
  rw [hp]
  have hm := Finset.mem_filter.mp (Finset.max'_mem S h)
  exact ⟨hm.2, (mem_fiber _ _ _).mp hm.1, fun y hy hw =>
    Finset.le_max' S y (Finset.mem_filter.mpr ⟨(mem_fiber _ _ _).mpr hw,hy⟩)⟩

def truncate {κ : Type*} {n : ℕ} (W : Fin (n+1) → κ) (i : Fin n) : κ :=
  W i.castSucc

theorem first_castSucc {κ : Type*} {n : ℕ} (W : Fin (n+1) → κ) (i : Fin n) :
    First W i.castSucc ↔ First (truncate W) i := by
  constructor
  · intro h j hj
    exact h j.castSucc (by simpa using hj)
  · intro h j
    induction j using Fin.lastCases with
    | last => exact fun hj => False.elim (not_lt_of_ge (Fin.le_last _) hj)
    | cast j => intro hj; exact h j (by simpa using hj)

theorem last_castSucc_of_fresh {κ : Type*} {n : ℕ} (W : Fin (n+1) → κ)
    {d : κ} {L : Fin n} (hL : Last (truncate W) d L) (h : W (Fin.last n) ≠ d) :
    Last W d L.castSucc := by
  refine ⟨hL.1, ?_⟩
  intro j
  induction j using Fin.lastCases with
  | last => exact fun hj => False.elim (h hj)
  | cast j => intro hj; simpa using hL.2 j hj

theorem wordPrev_castSucc_prior {κ : Type*} [DecidableEq κ] {n : ℕ}
    (W : Fin (n+1) → κ) (i : Fin n) (h : ¬ First (truncate W) i) :
    wordPrev W i.castSucc = (wordPrev (truncate W) i).castSucc := by
  obtain ⟨hlt,he, hmax⟩ := wordPrev_prior_spec i h
  apply wordPrev_of_prior (w := W) (by simpa using hlt) he
  intro j
  induction j using Fin.lastCases with
  | last => exact fun hj => False.elim (not_lt_of_ge (Fin.le_last _) hj)
  | cast j => intro hj hw; simpa using hmax j (by simpa using hj) hw

theorem wordPrev_castSucc_first_hit {κ : Type*} [DecidableEq κ] {n : ℕ}
    (W : Fin (n+1) → κ) (i : Fin n) (h : First (truncate W) i)
    (he : W (Fin.last n) = truncate W i) :
    wordPrev W i.castSucc = Fin.last n :=
  wordPrev_of_first ((first_castSucc W i).mpr h) ⟨he,fun j _ => Fin.le_last j⟩

theorem wordPrev_castSucc_first_miss {κ : Type*} [DecidableEq κ] {n : ℕ}
    (W : Fin (n+1) → κ) (i : Fin n) (h : First (truncate W) i)
    (he : W (Fin.last n) ≠ truncate W i) :
    wordPrev W i.castSucc = (wordPrev (truncate W) i).castSucc := by
  have hne : (fiber (truncate W) (truncate W i)).Nonempty :=
    ⟨i,(mem_fiber _ _ _).mpr rfl⟩
  have hL := last_fiber hne
  rw [wordPrev_of_first h hL]
  exact wordPrev_of_first ((first_castSucc W i).mpr h) (last_castSucc_of_fresh W hL he)

theorem wordPrev_last_hit {κ : Type*} [DecidableEq κ] {n : ℕ}
    (W : Fin (n+1) → κ) {L : Fin n} (h : Last (truncate W) (W (Fin.last n)) L) :
    wordPrev W (Fin.last n) = L.castSucc := by
  apply wordPrev_of_prior (Fin.castSucc_lt_last _) h.1
  intro j
  induction j using Fin.lastCases with
  | last => simp
  | cast j => intro _ hj; simpa using h.2 j hj

theorem wordPrev_last_miss {κ : Type*} [DecidableEq κ] {n : ℕ}
    (W : Fin (n+1) → κ) (h : ∀ j, truncate W j ≠ W (Fin.last n)) :
    wordPrev W (Fin.last n) = Fin.last n := by
  refine wordPrev_of_first ?_ ⟨rfl,fun j _ => Fin.le_last j⟩
  intro j
  induction j using Fin.lastCases with
  | last => simp
  | cast j => intro _; exact h j

end A370
end

/-! ## A370Cycle -/

section
namespace A370

open Equiv

/-- Include every orbit, including one-point orbits. -/
abbrev Cycles {α : Type*} (σ : Perm α) := Quotient (Equiv.Perm.SameCycle.setoid σ)

noncomputable def c {α : Type*} (σ : Perm α) := Nat.card (Cycles σ)

private theorem edge {α : Type*} (σ : Perm α) (x : α) : σ.SameCycle x (σ x) := by
  exact ⟨1, by simp⟩

private theorem cycle_map {α β : Type*} [Finite α] {σ : Perm α} {τ : Perm β} (f : α → β)
    (hf : ∀ x, τ.SameCycle (f x) (f (σ x))) {x y : α} (h : σ.SameCycle x y) :
    τ.SameCycle (f x) (f y) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (hf _)

/-- Insert a fresh point directly after (a) in its cycle. -/
def insertCycles {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α) (a : α) :
    Cycles (σ.optionCongr * swap (some a) none) ≃ Cycles σ := by
  let τ : Perm (Option α) := σ.optionCongr * swap (some a) none
  have hnone : τ none = some (σ a) := by simp [τ, Equiv.Perm.mul_apply, Equiv.optionCongr_apply]
  have ha : τ (some a) = none := by simp [τ, Equiv.Perm.mul_apply, Equiv.optionCongr_apply]
  have hother (x : α) (hx : x ≠ a) : τ (some x) = some (σ x) := by
    simp [τ, Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Equiv.swap_apply_def, hx]
  let f : Option α → α := fun x => x.getD a
  have hf (x : Option α) : σ.SameCycle (f x) (f (τ x)) := by
    cases x with
    | none => simpa [f, hnone] using edge σ a
    | some x =>
      by_cases hx : x = a
      · subst x
        simpa [f, ha] using Equiv.Perm.SameCycle.refl σ a
      · simpa [f, hother _ hx] using edge σ x
  have hs (x : α) : τ.SameCycle (some x) (some (σ x)) := by
    by_cases hx : x = a
    · subst x
      exact ((show τ.SameCycle (some a) none from ha ▸ edge τ (some a))).trans
        (show τ.SameCycle none (some (σ a)) from hnone ▸ edge τ none)
    · simpa [hother x hx] using edge τ (some x)
  refine
    { toFun := Quotient.map f (fun _ _ h => cycle_map f hf h)
      invFun := Quotient.map some (fun _ _ h => cycle_map some hs h)
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    induction z using Quotient.inductionOn with
    | h x =>
      apply Quotient.sound
      change τ.SameCycle (some (f x)) x
      cases x with
      | none => simpa [f,ha] using edge τ (some a)
      | some x => exact Equiv.Perm.SameCycle.refl _ _
  · intro z
    induction z using Quotient.inductionOn with
    | h x => rfl

theorem c_insert {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α) (a : α) :
    c (σ.optionCongr * swap (some a) none) = c σ :=
  Nat.card_congr (insertCycles σ a)


private theorem opt_none {α : Type*} (σ : Perm α) :
    σ.optionCongr none = none := rfl

private theorem opt_some {α : Type*} (σ : Perm α) (a : α) :
    σ.optionCongr (some a) = some (σ a) := rfl

private theorem opt_pow_some {α : Type*} (σ : Perm α) (a : α) (n : ℕ) :
    (σ.optionCongr ^ n) (some a) = some ((σ ^ n) a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, opt_some]

private theorem opt_same_some {α : Type*} [Finite α] (σ : Perm α) (a b : α) :
    Perm.SameCycle σ.optionCongr (some a) (some b) ↔ σ.SameCycle a b := by
  constructor
  · intro h
    obtain ⟨n, he⟩ := h.exists_nat_pow_eq
    rw [opt_pow_some, Option.some.injEq] at he
    exact ⟨n, by simpa only [zpow_natCast] using he⟩
  · intro h
    exact cycle_map some (fun x => by simpa only [opt_some] using edge σ.optionCongr (some x)) h

def optionCycles {α : Type*} [Finite α] (σ : Perm α) :
    Cycles σ.optionCongr ≃ Option (Cycles σ) := by
  let packOpt (x : Option α) : Option (Cycles σ) := x.map (Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
  have ht (a b : Option α) (h : Perm.SameCycle σ.optionCongr a b) : packOpt a = packOpt b := by
    cases a with
    | none => rw [h.eq_of_left (opt_none σ)]
    | some a =>
      cases b with
      | none => exact False.elim (Option.some_ne_none a (h.eq_of_right (opt_none σ)))
      | some b =>
        change some (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a) = some (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) b)
        exact congrArg some (Quotient.sound ((opt_same_some σ a b).mp h))
  let unpackOpt : Cycles σ → Cycles σ.optionCongr :=
    Quotient.map some (fun _ _ h => (opt_same_some σ _ _).mpr h)
  refine
    { toFun := Quotient.lift packOpt ht
      invFun := fun x => x.elim (Quotient.mk (Equiv.Perm.SameCycle.setoid (σ.optionCongr)) none) unpackOpt
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    induction z using Quotient.inductionOn with
    | h x => cases x <;> rfl
  · intro z
    cases z with
    | none => rfl
    | some z =>
      induction z using Quotient.inductionOn with
      | h x => rfl

theorem c_option {α : Type*} [Finite α] (σ : Perm α) :
    c σ.optionCongr = c σ + 1 :=
  (Nat.card_congr (optionCycles σ)).trans Finite.card_option

theorem c_conj {α : Type*} (σ g : Perm α) : c (g * σ * g⁻¹) = c σ := by
  apply Nat.card_congr
  apply Quotient.congr (g⁻¹ : Perm α)
  intro x y
  exact Perm.sameCycle_conj

theorem c_mul_comm {α : Type*} (σ g : Perm α) : c (σ * g) = c (g * σ) := by
  have h := c_conj (σ * g) g
  simpa [mul_assoc] using h.symm

theorem swap_triangle {α : Type*} [DecidableEq α] {a r l : α}
    (har : a ≠ r) (hal : a ≠ l) (hrl : r ≠ l) :
    (swap a r : Perm α) * swap r l = swap a l * swap a r := by
  ext x
  by_cases ha : x = a
  · subst x
    simp [Perm.mul_apply, swap_apply_def, har, hal, hrl, Ne.symm har, Ne.symm hal, Ne.symm hrl]
  by_cases hr : x = r
  · subst x
    simp [Perm.mul_apply, swap_apply_def, har, hal, hrl, Ne.symm har, Ne.symm hal, Ne.symm hrl]
  by_cases hl : x = l
  · subst x
    simp [Perm.mul_apply, swap_apply_def, har, hal, hrl, Ne.symm har, Ne.symm hal, Ne.symm hrl]
  simp [Perm.mul_apply, swap_apply_def, ha, hr, hl]

theorem option_mul {α : Type*} (g h : Perm α) :
    (g * h).optionCongr = (g.optionCongr : Perm (Option α)) * h.optionCongr := by
  ext x
  cases x <;> rfl

theorem c_append_same {α : Type*} [Finite α] (g : Perm α) :
    c g.optionCongr = c g + 1 := c_option g

theorem c_append_known {α : Type*} [Finite α] [DecidableEq α]
    (g : Perm α) (a l : α) (hal : a ≠ l) :
    c (g.optionCongr * (swap (some a) none * swap none (some l))) =
      c (g * swap a l) := by
  rw [swap_triangle (by simp) (by simpa) (by simp), ← mul_assoc, ← Equiv.optionCongr_swap, ← option_mul]
  change c ((g * swap a l).optionCongr * swap (some a) none) = _
  exact c_insert _ _

theorem c_append_fresh {α : Type*} [Finite α] [DecidableEq α]
    (g : Perm α) (a l : α) :
    c (g.optionCongr * swap (some a) (some l)) = c (g * swap a l) + 1 := by
  rw [← Equiv.optionCongr_swap, ← option_mul]
  exact c_option _

end A370
end

/-! ## A370PredPerm -/

section
namespace A370

open Equiv

def endOpt (n : ℕ) : Fin (n+1) ≃ Option (Fin n) := finSuccEquiv' (Fin.last n)

@[simp] theorem endOpt_last (n : ℕ) : endOpt n (Fin.last n) = none :=
  finSuccEquiv'_at _

@[simp] theorem endOpt_cast {n : ℕ} (i : Fin n) : endOpt n i.castSucc = some i :=
  finSuccEquiv'_last_apply_castSucc i

@[simp] theorem endOpt_symm_none (n : ℕ) : (endOpt n).symm none = Fin.last n :=
  (endOpt n).symm_apply_eq.mpr (endOpt_last n |>.symm)

@[simp] theorem endOpt_symm_some {n : ℕ} (i : Fin n) : (endOpt n).symm (some i) = i.castSucc :=
  (endOpt n).symm_apply_eq.mpr (endOpt_cast i |>.symm)

def lastPos {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) (b : κ) : Option (Fin n) :=
  if h : (fiber w b).Nonempty then some ((fiber w b).max' h) else none

theorem lastPos_spec {κ : Type*} [DecidableEq κ] {n : ℕ}
    {w : Fin n → κ} {b : κ} {i : Fin n} (h : lastPos w b = some i) : Last w b i := by
  unfold lastPos at h
  split at h
  next hh => cases h; exact last_fiber hh
  next => contradiction

theorem lastPos_none {κ : Type*} [DecidableEq κ] {n : ℕ}
    {w : Fin n → κ} {b : κ} (h : lastPos w b = none) : ∀ j, w j ≠ b := by
  intro j hj
  have hn : (fiber w b).Nonempty := ⟨j,(mem_fiber _ _ _).mpr hj⟩
  simp [lastPos,hn] at h

theorem lastPos_of_last {κ : Type*} [DecidableEq κ] {n : ℕ}
    {w : Fin n → κ} {b : κ} {i : Fin n} (h : Last w b i) : lastPos w b = some i := by
  have hi := (mem_fiber w b i).mpr h.1
  have hn : (fiber w b).Nonempty := ⟨i,hi⟩
  simp only [lastPos,dif_pos hn, Option.some.injEq]
  exact le_antisymm (Finset.max'_le _ _ _ (fun j hj => h.2 j ((mem_fiber _ _ _).mp hj)))
    (Finset.le_max' _ _ hi)

private theorem pred_eq_last_iff {κ : Type*} [DecidableEq κ] {n : ℕ}
    {w : Fin n → κ} {i L : Fin n} (hL : Last w (w i) L) :
    wordPrev w i = L ↔ First w i := by
  exact ⟨fun he => by
    by_contra hn
    have hlt := (wordPrev_prior_spec i hn).1
    rw [he] at hlt
    exact (not_lt_of_ge (hL.2 i rfl)) hlt,
    fun hh => wordPrev_of_first hh hL⟩

private theorem pred_label {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) (i : Fin n) : w (wordPrev w i) = w i := by
  classical
  by_cases h : First w i
  · have hp := last_fiber (w := w) (d := w i)
        ⟨i,(mem_fiber _ _ _).mpr rfl⟩
    rw [wordPrev_of_first h hp]; exact hp.1
  · exact (wordPrev_prior_spec i h).2.1

theorem wordPrev_snoc {κ : Type*} [DecidableEq κ] {n : ℕ}
    (W : Fin (n+1) → κ) (i : Fin (n+1)) :
    endOpt n (wordPrev W i) =
      swap none (lastPos (truncate W) (W (Fin.last n)))
        ((endOpt n i).map (wordPrev (truncate W))) := by
  classical
  let w := truncate W
  let d := W (Fin.last n)
  change endOpt n (wordPrev W i) = swap none (lastPos w d)
    ((endOpt n i).map (wordPrev w))
  cases hL : lastPos w d with
  | none =>
    have hf := lastPos_none hL
    induction i using Fin.lastCases with
    | last => rw [wordPrev_last_miss W hf]; simp [Equiv.swap_self, w]
    | cast i =>
      by_cases hi : First w i
      · rw [wordPrev_castSucc_first_miss W i hi (Ne.symm (hf i))]
        simp [Equiv.swap_self, w]
      · rw [wordPrev_castSucc_prior W i hi]; simp [Equiv.swap_self, w]
  | some L =>
    have hLast := lastPos_spec hL
    induction i using Fin.lastCases with
    | last => simp [wordPrev_last_hit W hLast]
    | cast i =>
      by_cases hi : First w i
      · by_cases he : d = w i
        · have hLast' : Last w (w i) L := he ▸ hLast
          rw [wordPrev_castSucc_first_hit W i hi he]
          simp [wordPrev_of_first hi hLast']
        · rw [wordPrev_castSucc_first_miss W i hi he]
          have hne : wordPrev w i ≠ L := fun hz => he
            (hLast.1.symm.trans (hz ▸ pred_label w i))
          simp [Equiv.swap_apply_of_ne_of_ne, hne, w]
      · rw [wordPrev_castSucc_prior W i hi]
        have hne : wordPrev w i ≠ L := by
          intro hz
          have hdi : d = w i := hLast.1.symm.trans (hz ▸ pred_label w i)
          exact hi ((pred_eq_last_iff (hdi ▸ hLast)).mp hz)
        simp [Equiv.swap_apply_of_ne_of_ne, hne, w]

private theorem wordPrev_bijective {κ : Type*} [DecidableEq κ] (n : ℕ) :
    ∀ w : Fin n → κ, Function.Bijective (wordPrev w) := by
  induction n with
  | zero =>
    intro w
    exact ⟨fun x => x.elim0,fun x => x.elim0⟩
  | succ n ih =>
    intro W
    let v := Equiv.ofBijective (wordPrev (truncate W)) (ih (truncate W))
    let p : Perm (Option (Fin n)) := swap none (lastPos (truncate W) (W (Fin.last n))) * v.optionCongr
    have he : ((endOpt n).symm.permCongr p : Fin (n+1) → Fin (n+1)) = wordPrev W := by
      funext i
      apply (endOpt n).injective
      simpa [Equiv.permCongr_apply, p, v, Perm.mul_apply, Equiv.optionCongr_apply] using
        (wordPrev_snoc W i).symm
    rw [← he]
    exact ((endOpt n).symm.permCongr p).bijective

noncomputable def predPerm {κ : Type*} [DecidableEq κ] {n : ℕ} (w : Fin n → κ) : Perm (Fin n) :=
  Equiv.ofBijective (wordPrev w) (wordPrev_bijective n w)

@[simp] theorem predPerm_apply {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) (i : Fin n) : predPerm w i = wordPrev w i := rfl

theorem predPerm_snoc {κ : Type*} [DecidableEq κ] {n : ℕ} (W : Fin (n+1) → κ) :
    (endOpt n).permCongr (predPerm W) =
      swap none (lastPos (truncate W) (W (Fin.last n))) * (predPerm (truncate W)).optionCongr := by
  ext1 x
  change endOpt n (wordPrev W ((endOpt n).symm x)) =
    swap none (lastPos (truncate W) (W (Fin.last n))) (x.map (wordPrev (truncate W)))
  have h := wordPrev_snoc W ((endOpt n).symm x)
  rw [Equiv.apply_symm_apply] at h
  exact h

end A370
end

/-! ## A370Transport -/

section
namespace A370

open Equiv

theorem same_transport {α β : Type*} (e : α ≃ β) (σ : Perm α) (x y : α) :
    Equiv.Perm.SameCycle (e.permCongr σ) (e x) (e y) ↔ σ.SameCycle x y := by
  change Equiv.Perm.SameCycle (e.permCongrHom σ) (e x) (e y) ↔ _
  unfold Equiv.Perm.SameCycle
  apply exists_congr
  intro i
  rw [← map_zpow]
  change e ((σ ^ i) (e.symm (e x))) = e y ↔ _
  rw [Equiv.symm_apply_apply, e.injective.eq_iff]

theorem c_transport {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    c (e.permCongr σ) = c σ := by
  symm
  apply Nat.card_congr
  exact Quotient.congr e (fun x y => (same_transport e σ x y).symm)

theorem c_one (α : Type*) : c (1 : Perm α) = Nat.card α := by
  apply Nat.card_congr
  refine ⟨Quotient.lift id (by intro x y h; exact Perm.sameCycle_one.mp h),
    Quotient.mk (Perm.SameCycle.setoid 1), ?_, fun x => rfl⟩
  intro z
  induction z using Quotient.inductionOn with
  | h x => rfl

private theorem sum_zpow {α β : Type*} (p : Perm α) (q : Perm β) (i : ℤ) :
    (Equiv.sumCongr p q : Perm (α ⊕ β)) ^ i = Equiv.sumCongr (p ^ i) (q ^ i) := by
  let F := Perm.sumCongrHom α β
  change F (p,q) ^ i = F (p ^ i, q ^ i)
  rw [← map_zpow]
  rfl

def cycles_sum {α β : Type*} (p : Perm α) (q : Perm β) :
    Cycles (Equiv.sumCongr p q) ≃ (Cycles p ⊕ Cycles q) := by
  let F : α ⊕ β → Cycles p ⊕ Cycles q :=
    fun x => x.map (Quotient.mk (Perm.SameCycle.setoid p)) (Quotient.mk (Perm.SameCycle.setoid q))
  have hf (x y : α ⊕ β) (h : Perm.SameCycle (Equiv.sumCongr p q) x y) : F x = F y := by
    obtain ⟨i,hi⟩ := h
    rw [sum_zpow] at hi
    cases x <;> cases y
    · exact congrArg Sum.inl (Quotient.sound ⟨i,Sum.inl.inj hi⟩)
    · exact False.elim (Sum.inl_ne_inr hi)
    · exact False.elim (Sum.inr_ne_inl hi)
    · exact congrArg Sum.inr (Quotient.sound ⟨i,Sum.inr.inj hi⟩)
  let L : Cycles p → Cycles (Equiv.sumCongr p q) := Quotient.map Sum.inl (by
    intro x y h
    change p.SameCycle x y at h
    obtain ⟨i,h⟩ := h
    refine ⟨i,?_⟩
    rw [sum_zpow]
    exact congrArg Sum.inl h)
  let R : Cycles q → Cycles (Equiv.sumCongr p q) := Quotient.map Sum.inr (by
    intro x y h
    change q.SameCycle x y at h
    obtain ⟨i,h⟩ := h
    refine ⟨i,?_⟩
    rw [sum_zpow]
    exact congrArg Sum.inr h)
  refine
    {toFun := Quotient.lift F hf
     invFun := fun x => x.elim L R
     left_inv := ?_
     right_inv := ?_}
  · intro x
    induction x using Quotient.inductionOn with
    | h x => cases x <;> rfl
  · intro x
    cases x with
    | inl x => induction x using Quotient.inductionOn <;> rfl
    | inr x => induction x using Quotient.inductionOn <;> rfl

theorem c_sum {α β : Type*} [Finite α] [Finite β] (p : Perm α) (q : Perm β) :
    c (Equiv.sumCongr p q) = c p + c q :=
  (Nat.card_congr (cycles_sum p q)).trans (by
    letI := Fintype.ofFinite (Cycles p)
    letI := Fintype.ofFinite (Cycles q)
    simp only [c,Nat.card_eq_fintype_card, Fintype.card_sum])

theorem c_sum_fix {α β : Type*} [Finite α] [Finite β] (p : Perm α) :
    c (Equiv.sumCongr p (1 : Perm β)) = c p + Nat.card β := by
  rw [c_sum,c_one]

end A370
end

/-! ## A370Mesh -/

section
namespace A370
open Equiv

def cut (n : ℕ) (κ : Type*) : (Fin (n+1) ⊕ κ) ≃ Option (Fin n ⊕ κ) where
  toFun
    | .inl j => (endOpt n j).map Sum.inl
    | .inr b => some (.inr b)
  invFun
    | none => .inl (Fin.last n)
    | some (.inl j) => .inl j.castSucc
    | some (.inr b) => .inr b
  left_inv := by
    intro x
    cases x with
    | inr b => rfl
    | inl x =>
      induction x using Fin.lastCases <;> simp_all
  right_inv := by
    intro x
    rcases x with _ | x
    · change (endOpt n (Fin.last n)).map Sum.inl = none
      simp
    · cases x
      · change (endOpt n _).map Sum.inl = some _
        simp
      · rfl

@[simp] theorem cut_last (n : ℕ) (κ : Type*) :
    cut n κ (.inl (Fin.last n)) = none := by
  change (endOpt n (Fin.last n)).map Sum.inl = none
  simp

@[simp] theorem cut_cast {n : ℕ} {κ : Type*} (i : Fin n) :
    cut n κ (.inl i.castSucc) = some (.inl i) := by
  change (endOpt n i.castSucc).map Sum.inl = _
  simp

@[simp] theorem cut_inr (n : ℕ) {κ : Type*} (b : κ) :
    cut n κ (.inr b) = some (.inr b) := rfl

@[simp] theorem cut_symm_none (n : ℕ) (κ : Type*) :
    (cut n κ).symm none = .inl (Fin.last n) := rfl

@[simp] theorem cut_symm_inl {n : ℕ} {κ : Type*} (i : Fin n) :
    (cut n κ).symm (some (.inl i)) = .inl i.castSucc := rfl

@[simp] theorem cut_symm_inr (n : ℕ) {κ : Type*} (b : κ) :
    (cut n κ).symm (some (.inr b)) = .inr b := rfl

def representative {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) (b : κ) : Fin n ⊕ κ :=
  (lastPos w b).elim (.inr b) Sum.inl

theorem representative_inj {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) : Function.Injective (representative w) := by
  intro a b h
  unfold representative at h
  cases ha : lastPos w a <;> cases hb : lastPos w b <;> rw [ha,hb] at h
  · exact Sum.inr.inj h
  · contradiction
  · contradiction
  next i j =>
    obtain rfl : i = j := Sum.inl.inj h
    exact ((lastPos_spec ha).1).symm.trans (lastPos_spec hb).1

def repEmb {κ : Type*} [DecidableEq κ] {n : ℕ} (w : Fin n → κ) : κ ↪ (Fin n ⊕ κ) :=
  ⟨representative w, representative_inj w⟩

theorem representative_tail {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin (n+1) → κ) :
    representative w (w (Fin.last n)) = .inl (Fin.last n) := by
  unfold representative
  rw [lastPos_of_last (show Last w (w (Fin.last n)) (Fin.last n) from ⟨rfl,fun i _ => Fin.le_last i⟩)]
  rfl

private theorem lastPos_snoc_other {κ : Type*} [DecidableEq κ] {n : ℕ}
    (W : Fin (n+1) → κ) (b : κ) (hb : W (Fin.last n) ≠ b) :
    lastPos W b = (lastPos (truncate W) b).map Fin.castSucc := by
  cases he : lastPos (truncate W) b with
  | none =>
    have hf := lastPos_none he
    have hn : ¬ (fiber W b).Nonempty := by
      rintro ⟨j,hj⟩
      have hh := (mem_fiber _ _ _).mp hj
      induction j using Fin.lastCases with
      | last => exact hb hh
      | cast i => exact hf i hh
    simp [lastPos,hn]
  | some L => exact lastPos_of_last (last_castSucc_of_fresh W (lastPos_spec he) hb)

theorem rep_snoc {κ : Type*} [DecidableEq κ] {n : ℕ}
    (W : Fin (n+1) → κ) (b : κ) :
    cut n κ (representative W b) =
      swap none (some (representative (truncate W) (W (Fin.last n))))
        (some (representative (truncate W) b)) := by
  classical
  by_cases he : W (Fin.last n) = b
  · rw [← he, representative_tail]
    simp
  · have hn : representative (truncate W) b ≠ representative (truncate W) (W (Fin.last n)) :=
      (representative_inj _).ne (Ne.symm he)
    rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using hn)]
    unfold representative
    rw [lastPos_snoc_other W b he]
    cases lastPos (truncate W) b <;> simp [Option.elim]

noncomputable def liftRep {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) (τ : Perm κ) : Perm (Fin n ⊕ κ) := τ.viaEmbedding (repEmb w)

@[simp] theorem liftRep_mul {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) (τ σ : Perm κ) :
    liftRep w (τ*σ) = liftRep w τ * liftRep w σ :=
  map_mul (Perm.viaEmbeddingHom (repEmb w)) τ σ

@[simp] theorem liftRep_one {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) : liftRep w 1 = 1 := map_one (Perm.viaEmbeddingHom (repEmb w))

theorem liftRep_swap {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) (b d : κ) :
    liftRep w (swap b d) = swap (representative w b) (representative w d) := by
  classical
  ext1 x
  by_cases hx : x ∈ Set.range (repEmb w)
  · obtain ⟨a,rfl⟩ := hx
    rw [liftRep, Perm.viaEmbedding_apply]
    change representative w (swap b d a) = swap _ _ (representative w a)
    simp only [swap_apply_def, (representative_inj w).eq_iff]
    by_cases ha : a = b <;> by_cases hd : a = d <;> simp [ha,hd] <;> split <;> rfl
  · rw [liftRep, Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
    exact (swap_apply_of_ne_of_ne (fun h => hx ⟨b,h.symm⟩) (fun h => hx ⟨d,h.symm⟩)).symm

theorem inv_swap_none {α : Type*} [DecidableEq α] (a : α) :
    (swap none (some a) : Perm (Option α))⁻¹ = swap none (some a) :=
  Equiv.symm_swap _ _

theorem liftRep_snoc {κ : Type*} [DecidableEq κ] {n : ℕ}
    (W : Fin (n+1) → κ) (τ : Perm κ) :
    let S := swap none (some (representative (truncate W) (W (Fin.last n))))
    (cut n κ).permCongr (liftRep W τ) = S * (liftRep (truncate W) τ).optionCongr * S := by
  classical
  dsimp only
  let w := truncate W
  let S : Perm (Option (Fin n ⊕ κ)) :=
    swap none (some (representative w (W (Fin.last n))))
  have s_invol : ∀ y, S (S y) = y := by intro y; exact congrArg (fun e : Option (Fin n ⊕ κ) ≃ Option (Fin n ⊕ κ) => e y) (Equiv.swap_swap _ _)
  change (cut n κ).permCongr (liftRep W τ) = S * (liftRep w τ).optionCongr * S
  ext1 x
  change cut n κ (liftRep W τ ((cut n κ).symm x)) = S ((liftRep w τ).optionCongr (S x))
  by_cases hX : (cut n κ).symm x ∈ Set.range (repEmb W)
  · obtain ⟨a,ha⟩ := hX
    rw [← ha, liftRep, Perm.viaEmbedding_apply]
    have hx : x = S (some (representative w a)) := by
      rw [← rep_snoc W a]
      have hh := congrArg (cut n κ) ha
      simpa [repEmb] using hh.symm
    rw [hx,s_invol]
    simp only [Equiv.optionCongr_apply, Option.map_some]
    rw [liftRep, ← show repEmb w a = representative w a from rfl, Perm.viaEmbedding_apply]
    exact rep_snoc W (τ a)
  · rw [liftRep, Perm.viaEmbedding_apply_of_notMem _ _ _ hX, Equiv.apply_symm_apply]
    have hMem : ∀ y, S x = some y → y ∉ Set.range (repEmb w) := by
      intro y hy hy'
      obtain ⟨a,ha⟩ := hy'
      have hx : x = S (some (representative w a)) := by
        rw [← s_invol x,hy,← ha]; rfl
      rw [← rep_snoc W a] at hx
      apply hX
      refine ⟨a,(cut n κ).injective ?_⟩
      simpa [repEmb] using hx.symm
    cases he : S x with
    | none =>
      change x = S ((liftRep w τ).optionCongr none)
      change x = S none
      rw [← he,s_invol]
    | some y =>
      change x = S ((liftRep w τ).optionCongr (some y))
      change x = S (some (liftRep w τ y))
      rw [liftRep, Perm.viaEmbedding_apply_of_notMem _ _ _ (hMem y he), ← he, s_invol]

end A370
end

/-! ## A370WordPerm -/

section
namespace A370

open Equiv

def wordPerm {κ : Type*} [DecidableEq κ] (l : List κ) : Perm κ := l.formPerm⁻¹

theorem formPerm_snoc {κ : Type*} [DecidableEq κ] (l : List κ) (h : l ≠ [])
    (d : κ) : (l ++ [d]).formPerm = l.formPerm * swap (l.getLast h) d := by
  induction l with
  | nil => contradiction
  | cons b t ih =>
    cases t with
    | nil => simp [List.formPerm_pair]
    | cons a t =>
      simpa [mul_assoc] using congrArg (fun p : Perm κ => swap b a * p)
        (ih (List.cons_ne_nil a t))

theorem wordPerm_snoc {κ : Type*} [DecidableEq κ] (l : List κ) (h : l ≠ [])
    (d : κ) : wordPerm (l ++ [d]) = swap (l.getLast h) d * wordPerm l := by
  simp [wordPerm,formPerm_snoc l h d, mul_inv_rev]

theorem wordPerm_fixes_absent {κ : Type*} [DecidableEq κ] {l : List κ} {d : κ} (h : d ∉ l) :
    wordPerm l d = d := by
  apply l.formPerm.injective
  change l.formPerm (l.formPerm.symm d) = l.formPerm d
  rw [Equiv.apply_symm_apply, List.formPerm_apply_of_notMem h]

end A370
end

/-! ## A370Beta -/

section
namespace A370
open Equiv

def across {α β : Type*} (p : Perm α) : Perm (α ⊕ β) := Equiv.sumCongr p (1 : Perm β)

@[simp] theorem across_apply_l {α β : Type*} (p : Perm α) (x : α) :
    (across (β := β) p) (.inl x) = .inl (p x) := rfl

@[simp] theorem across_apply_r {α β : Type*} (p : Perm α) (x : β) :
    across p (.inr x) = .inr x := rfl

def optL {α β : Type*} : Option α ↪ Option (α ⊕ β) where
  toFun := Option.map Sum.inl
  inj' := by intro x y h; cases x <;> cases y <;> simp_all

@[simp] theorem optL_none {α β : Type*} :
    optL (α := α) (β := β) none = none := rfl

@[simp] theorem optL_some {α β : Type*} (x : α) :
    optL (β := β) (some x) = some (.inl x) := rfl

private theorem swap_emb {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (a b x : α) : e (swap a b x) = swap (e a) (e b) (e x) := by
  simp only [swap_apply_def, e.injective.eq_iff]
  split <;> first | rfl | (split <;> rfl)

private theorem cut_left_option {κ : Type*} {n : ℕ} (i : Fin (n+1)) :
    cut n κ (.inl i) = optL (β := κ) (endOpt n i) := rfl

theorem predOmega_snoc {κ : Type*} [DecidableEq κ] {n : ℕ} (W : Fin (n+1) → κ) :
    (cut n κ).permCongr (across (predPerm W)) =
      swap none (optL (β := κ) (lastPos (truncate W) (W (Fin.last n)))) *
        (across (predPerm (truncate W))).optionCongr := by
  classical
  ext1 x
  cases x with
  | none =>
    have he := congrArg (fun y : Option (Fin n) => optL (β := κ) y) (wordPrev_snoc W (Fin.last n))
    simpa [Equiv.permCongr_apply, Perm.mul_apply, Equiv.optionCongr_apply, swap_emb,
      cut_left_option] using he
  | some x =>
    cases x with
    | inr b =>
      have hn : (some (.inr b) : Option (Fin n ⊕ κ)) ≠
          optL (lastPos (truncate W) (W (Fin.last n))) := by
        cases lastPos (truncate W) (W (Fin.last n)) <;> simp
      simp only [Equiv.permCongr_apply,cut_symm_inr,across_apply_r,cut_inr,Perm.mul_apply,
        Equiv.optionCongr_apply,Option.map_some]
      exact (Equiv.swap_apply_of_ne_of_ne (by simp) hn).symm
    | inl x =>
      have he := congrArg (fun y : Option (Fin n) => optL (β := κ) y) (wordPrev_snoc W x.castSucc)
      simpa [Equiv.permCongr_apply, Perm.mul_apply, Equiv.optionCongr_apply, swap_emb,
        cut_left_option] using he

private theorem rotate_cast_of_ne_last {n : ℕ} (j : Fin (n+1)) (h : j ≠ Fin.last n) :
    finRotate (n+2) j.castSucc = (finRotate (n+1) j).castSucc := by
  apply Fin.ext
  have hn : j.castSucc ≠ Fin.last (n+1) := Fin.castSucc_ne_last j
  change (finRotate (n+2) j.castSucc).val = (finRotate (n+1) j).val
  rw [coe_finRotate_of_ne_last hn, coe_finRotate_of_ne_last h]
  rfl

private theorem rotate_cast_last (n : ℕ) :
    finRotate (n+2) (Fin.last n).castSucc = Fin.last (n+1) := by
  apply Fin.ext
  simp [coe_finRotate, Fin.castSucc_ne_last]

theorem gammaOmega_snoc (κ : Type*) [DecidableEq κ] (n : ℕ) :
    (cut (n+1) κ).permCongr (across (finRotate (n+2))) =
      (across (finRotate (n+1))).optionCongr * swap (some (.inl (Fin.last n))) none := by
  ext1 x
  cases x with
  | none =>
    simpa [Equiv.permCongr_apply, Perm.mul_apply, Equiv.optionCongr_apply] using
      (cut_cast (κ:=κ) (0 : Fin (n+1)))
  | some x =>
    cases x with
    | inr b =>
      simp [Equiv.permCongr_apply, Perm.mul_apply, Equiv.optionCongr_apply,
        Equiv.swap_apply_of_ne_of_ne]
    | inl j =>
      by_cases h : j = Fin.last n
      · subst j
        simp [Equiv.permCongr_apply, Perm.mul_apply, Equiv.optionCongr_apply, rotate_cast_last]
      · simp [Equiv.permCongr_apply, Perm.mul_apply, Equiv.optionCongr_apply,
          Equiv.swap_apply_of_ne_of_ne, h, rotate_cast_of_ne_last _ h]

noncomputable def betaWord {κ : Type*} [DecidableEq κ] {n : ℕ} (w : Fin n → κ) : Perm (Fin n) :=
  predPerm w * finRotate n

noncomputable def betaOmega {κ : Type*} [DecidableEq κ] {n : ℕ}
    (w : Fin n → κ) : Perm (Fin n ⊕ κ) := across (betaWord w)

private theorem across_mul {α β : Type*} (p q : Perm α) :
    across (β := β) (p*q) = across p * across q := by
  ext1 x
  cases x <;> rfl

theorem betaOmega_snoc {κ : Type*} [DecidableEq κ] {n : ℕ} (W : Fin (n+2) → κ) :
    (cut (n+1) κ).permCongr (betaOmega W) =
      swap none (optL (β := κ) (lastPos (truncate W) (W (Fin.last (n+1))))) *
        (betaOmega (truncate W)).optionCongr * swap (some (.inl (Fin.last n))) none := by
  unfold betaOmega betaWord
  simp only [across_mul]
  change (cut (n+1) κ).permCongrHom (_*_) = _
  rw [map_mul]
  change (cut (n+1) κ).permCongr _ * (cut (n+1) κ).permCongr _ = _
  rw [predOmega_snoc,gammaOmega_snoc, option_mul]
  simp only [mul_assoc]

end A370
end

/-! ## A370Min -/

section
namespace A370

open Equiv

private theorem bound_iff_sameCycle {α : Type*} [Finite α] [LinearOrder α]
    (σ : Perm α) (x : α) :
    (∀ k : ℕ, x ≤ (σ : α → α)^[k] x) ↔ ∀ y : α, σ.SameCycle x y → x ≤ y := by
  constructor
  · intro h y hy
    obtain ⟨k,rfl⟩ := hy.exists_nat_pow_eq
    simpa only [Perm.iterate_eq_pow] using h k
  · intro h k
    rw [Perm.iterate_eq_pow]
    exact h _ ⟨k, by rw [zpow_natCast]⟩

theorem count_min {α : Type*} [Fintype α] [LinearOrder α] (σ : Perm α) :
    open Classical in
    (Finset.univ.filter fun x : α => ∀ k : ℕ, x ≤ (σ : α → α)^[k] x).card = c σ := by
  classical
  let F : Finset α := Finset.univ.filter fun x : α => ∀ k : ℕ, x ≤ (σ : α → α)^[k] x
  change F.card = c σ
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun x : F => (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x.val)) ⟨?_,?_⟩
  · intro x y h
    have hs : σ.SameCycle x.val y.val := Quotient.exact h
    have hx := (bound_iff_sameCycle σ x.val).mp (Finset.mem_filter.mp x.property).2
    have hy := (bound_iff_sameCycle σ y.val).mp (Finset.mem_filter.mp y.property).2
    exact Subtype.ext (le_antisymm (hx _ hs) (hy _ hs.symm))
  · intro q
    induction q using Quotient.inductionOn with
    | h x =>
      let O : Finset α := Finset.univ.filter (σ.SameCycle x)
      have hO : O.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,Perm.SameCycle.refl _ _⟩⟩
      let m := O.min' hO
      have hm : m ∈ O := O.min'_mem hO
      have hxm : σ.SameCycle x m := (Finset.mem_filter.mp hm).2
      have hmin : ∀ y, σ.SameCycle m y → m ≤ y := by
        intro y hy
        exact O.min'_le y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxm.trans hy⟩)
      refine ⟨⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(bound_iff_sameCycle σ m).mpr hmin⟩⟩,?_⟩
      exact Quotient.sound hxm.symm

end A370
end

/-! ## A370WordCount -/

section
namespace A370
open Equiv

def wordUsed {κ : Type*} [DecidableEq κ] {n : ℕ} (w : Fin n → κ) : Finset κ :=
  Finset.univ.image w

theorem mem_wordUsed {κ : Type*} [DecidableEq κ] {n : ℕ} (w : Fin n → κ) (d : κ) :
    d ∈ wordUsed w ↔ ∃ i, w i = d := by simp [wordUsed]

theorem wordUsed_snoc {κ : Type*} [DecidableEq κ] {n : ℕ} (W : Fin (n+1) → κ) :
    wordUsed W = insert (W (Fin.last n)) (wordUsed (truncate W)) := by
  ext b
  simp only [Finset.mem_insert,mem_wordUsed]
  constructor
  · rintro ⟨j,hj⟩
    induction j using Fin.lastCases with
    | last => exact Or.inl hj.symm
    | cast i => exact Or.inr ⟨i,hj⟩
  · rintro (rfl | ⟨i,hi⟩)
    · exact ⟨Fin.last n,rfl⟩
    · exact ⟨i.castSucc,hi⟩

def equalAdj {κ : Type*} [DecidableEq κ] : (n : ℕ) → (Fin n → κ) → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n+2, W => equalAdj (n+1) (truncate W) +
      (if truncate W (Fin.last n) = W (Fin.last (n+1)) then 1 else 0)

private theorem lift_empty {κ : Type*} [DecidableEq κ] (w : Fin 0 → κ) (τ : Perm κ) :
    liftRep w τ = Equiv.sumCongr (1 : Perm (Fin 0)) τ := by
  have hr (b : κ) : repEmb w b = .inr b := by
    change representative w b = _
    have hn : ¬ (fiber w b).Nonempty := by rintro ⟨i,_⟩; exact i.elim0
    simp [representative,lastPos,hn]
  ext1 x
  cases x with
  | inl i => exact i.elim0
  | inr b =>
    change liftRep w τ (.inr b) = .inr (τ b)
    rw [← hr b, liftRep, Perm.viaEmbedding_apply, hr]

private theorem beta_empty {κ : Type*} [DecidableEq κ] (w : Fin 0 → κ) :
    betaOmega w = 1 := by
  ext1 x
  cases x with
  | inl i => exact i.elim0
  | inr b => rfl

private theorem beta_single {κ : Type*} [DecidableEq κ] (w : Fin 1 → κ) :
    betaOmega w = 1 := by
  ext1 x
  cases x with
  | inl i => exact congrArg Sum.inl (Subsingleton.elim (_ : Fin 1) i)
  | inr b => rfl

private theorem commute_swap {α : Type*} [DecidableEq α] (p : Perm α) (a b : α)
    (ha : p a = a) (hb : p b = b) :
    swap a b * p = p * swap a b := by
  have e : swap a b = p * swap a b * p⁻¹ := by
    simpa only [ha,hb] using swap_apply_apply p a b
  calc
    swap a b * p = (p * swap a b * p⁻¹) * p := by rw [← e]
    _ = p * swap a b := by simp [mul_assoc]

private theorem wordPerm_snoc_fin {κ : Type*} [DecidableEq κ] {n : ℕ} (W : Fin (n+2) → κ) :
    wordPerm (List.ofFn W) =
      swap (truncate W (Fin.last n)) (W (Fin.last (n+1))) *
        wordPerm (List.ofFn (truncate W)) := by
  have hne : List.ofFn (truncate W) ≠ [] :=
    mt List.ofFn_eq_nil_iff.mp (Nat.succ_ne_zero _)
  have h := List.ofFn_succ' W
  change List.ofFn W = (List.ofFn (truncate W)).concat (W (Fin.last (n+1))) at h
  rw [h, List.concat_eq_append, wordPerm_snoc _ hne, List.getLast_ofFn_succ]

private theorem swap_test {κ : Type*} [DecidableEq κ] [Finite κ] {n : ℕ}
    (w : Fin n → κ) (τ : Perm κ) (b d : κ) :
    c (liftRep w τ * betaOmega w * swap (representative w b) (representative w d)) =
      c (liftRep w ((swap b d)*τ) * betaOmega w) := by
  rw [c_mul_comm _ (swap _ _), liftRep_mul, liftRep_swap]
  congr 1

/-- Master invariant for arbitrary test permutations supported on the representatives. -/
theorem wordCycle_test {κ : Type*} [DecidableEq κ] [Finite κ] (n : ℕ) :
    ∀ (w : Fin n → κ) (τ : Perm κ),
    c (liftRep w τ * betaOmega w) =
      c (τ * (wordPerm (List.ofFn w))⁻¹) + equalAdj n w + (wordUsed w).card := by
  induction n with
  | zero =>
    intro w τ
    rw [beta_empty, mul_one, lift_empty, c_sum,c_one]
    simp [wordPerm,equalAdj,wordUsed,c]
  | succ n ih =>
    cases n with
    | zero =>
      intro W τ
      have h := ih (truncate W) τ
      have e : c (liftRep (truncate W) τ) = c τ := by
        simpa [beta_empty,wordPerm,equalAdj,wordUsed] using h
      rw [beta_single,mul_one, ← c_transport (cut 0 κ), liftRep_snoc]
      let S : Perm (Option (Fin 0 ⊕ κ)) :=
        swap none (some (representative (truncate W) (W (Fin.last 0))))
      have hc : c (S * (liftRep (truncate W) τ).optionCongr * S) =
          c (liftRep (truncate W) τ).optionCongr := by
        simpa only [S, Equiv.swap_inv] using
          c_conj (liftRep (truncate W) τ).optionCongr S
      rw [hc,c_option,e, wordUsed_snoc]
      simp [List.ofFn_succ, wordPerm,equalAdj,wordUsed]
    | succ n =>
      intro W τ
      let w := truncate W
      let b := w (Fin.last n)
      let d := W (Fin.last (n+1))
      let A : Fin (n+1) ⊕ κ := .inl (Fin.last n)
      let L := representative w d
      let S : Perm (Option (Fin (n+1) ⊕ κ)) := swap none (some L)
      let R : Perm (Option (Fin (n+1) ⊕ κ)) := swap (some A) none
      let E : Perm (Option (Fin (n+1) ⊕ κ)) := swap none (optL (lastPos w d))
      let T := liftRep w τ
      let B := betaOmega w
      have hA : representative w b = A := representative_tail w
      have hu := wordUsed_snoc W
      change wordUsed W = insert d (wordUsed w) at hu
      have hp := wordPerm_snoc_fin W
      change wordPerm (List.ofFn W) = swap b d * wordPerm (List.ofFn w) at hp
      have hs : equalAdj (n+2) W = equalAdj (n+1) w + (if b=d then 1 else 0) := rfl
      have hc : c (liftRep W τ * betaOmega W) =
        c ((S * T.optionCongr * S) * (E * B.optionCongr * R)) := by
        rw [← c_transport (cut (n+1) κ)]
        change c ((cut (n+1) κ).permCongrHom (_*_)) = _
        rw [map_mul]
        change c ((cut (n+1) κ).permCongr _ * (cut (n+1) κ).permCongr _) = _
        rw [liftRep_snoc,betaOmega_snoc]
      have hOld : c (T * B * swap A L) =
          c (τ * (wordPerm (List.ofFn W))⁻¹) + equalAdj (n+1) w + (wordUsed w).card := by
        rw [← hA, swap_test, ih w ((swap b d)*τ), hp, mul_inv_rev, swap_inv]
        congr 1
        congr 1
        simpa only [mul_assoc] using
          (c_mul_comm (swap b d) (τ * (wordPerm (List.ofFn w))⁻¹))
      rw [hc,hu,hs]
      cases hL : lastPos w d with
      | none =>
        have hl : L = .inr d := by simp [L,representative,hL,Option.elim]
        have hE : E = 1 := by simp [E,hL]; rfl
        have hused : d ∉ wordUsed w := by
          rw [mem_wordUsed]
          rintro ⟨i,hi⟩
          exact lastPos_none hL i hi
        have hbd : b ≠ d := fun h => hused ((mem_wordUsed _ _).mpr ⟨_,h⟩)
        have hcomm : S * B.optionCongr = (B.optionCongr : Perm (Option (Fin (n+1) ⊕ κ))) * S := by
          apply commute_swap
          · rfl
          · rw [hl]; rfl
        have hR : S * R * S = swap (some A) (some L) := by
          have hh : (some A : Option (Fin (n+1) ⊕ κ)) ≠ some L := by simp [A,hl]
          simpa [S,R,swap_comm] using
            (swap_mul_swap_mul_swap (x:=some A) (y:=none) (z:=some L) (by simp) hh)
        rw [hE,one_mul, if_neg hbd, Finset.card_insert_of_notMem hused]
        simp only [Nat.add_zero]
        calc
          c ((S * T.optionCongr * S) * (B.optionCongr * R)) =
              c ((T.optionCongr * S * B.optionCongr * R) * S) := by
            simpa only [mul_assoc] using
              (c_mul_comm S (T.optionCongr * S * B.optionCongr * R))
          _ = c ((T * B).optionCongr * (S * R * S)) := by
            rw [option_mul]
            have hh : (T.optionCongr * S : Perm _) * B.optionCongr =
                (T.optionCongr * B.optionCongr : Perm _) * S := by
              rw [mul_assoc,hcomm,← mul_assoc]
            rw [hh]
            simp only [mul_assoc]
          _ = _ := by rw [hR,c_append_fresh,hOld]; omega
      | some a =>
        have hu' : d ∈ wordUsed w := (mem_wordUsed _ _).mpr ⟨a,(lastPos_spec hL).1⟩
        have he : E = S := by simp [E,S,L,representative,hL,Option.elim]
        have hh : c ((S * T.optionCongr * S) * (E * B.optionCongr * R)) =
            c ((T * B).optionCongr * (R * S)) := by
          rw [he,option_mul]
          calc
            c ((S * T.optionCongr * S) * (S * B.optionCongr * R)) =
                c (S * (T.optionCongr * B.optionCongr * R)) := by
              simp [mul_assoc, swap_mul_self_mul, S]
            _ = c (T.optionCongr * B.optionCongr * R * S) := c_mul_comm _ _
            _ = _ := by rw [mul_assoc]
        rw [hh, Finset.insert_eq_of_mem hu']
        by_cases hbd : b=d
        · have hLA : L = A := by
            rw [← hA]
            simp [L, ← hbd]
          have hRS : R*S = 1 := by simp [R,S,hLA,swap_comm,swap_mul_self]
          rw [if_pos hbd,hRS,mul_one,c_option,ih w τ,hp, ← hbd]
          rw [show swap b b = (1 : Perm κ) from swap_self b,one_mul]
          omega
        · have hAL : A ≠ L := by
            rw [← hA]
            exact (representative_inj w).ne hbd
          rw [if_neg hbd]
          simp only [Nat.add_zero]
          change c ((T*B).optionCongr * (swap (some A) none * swap none (some L))) = _
          rw [c_append_known _ A L hAL,hOld]

theorem wordCycle {κ : Type*} [DecidableEq κ] [Finite κ] {n : ℕ} (w : Fin n → κ) :
    c (betaWord w) + Nat.card κ =
      c (wordPerm (List.ofFn w)) + equalAdj n w + (wordUsed w).card := by
  have h := wordCycle_test n w 1
  simp only [liftRep_one,one_mul,betaOmega,across,c_sum_fix] at h
  -- Inversion only reverses the order around each cycle.
  have hi (p : Perm κ) : c p⁻¹ = c p := by
    apply Nat.card_congr
    exact Quotient.congr (Equiv.refl _) (fun x y => Equiv.Perm.sameCycle_inv)
  simpa only [hi] using h

theorem wordCycle_of_frozen {n : ℕ} (w : Fin n → Fin n)
    (f : Fin n → Fin n) (parts : ℕ)
    (hparts : parts = (wordUsed w).card) (hf : ∀ i, f i = wordPrev w (finRotate n i)) :
    open Classical in
    (parts + (Finset.univ.filter fun i : Fin n => ∀ k : ℕ, i ≤ f^[k] i).card + 6 = n+1) ↔
       (wordUsed w).card + c (wordPerm (List.ofFn w)) + equalAdj n w + (wordUsed w).card + 6 = n+1+n := by
  classical
  have he : f = (betaWord w : Fin n → Fin n) := by
    funext i
    simpa [betaWord,Perm.mul_apply] using hf i
  rw [hparts, he, count_min]
  have h := wordCycle w
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at h
  omega

end A370
end

/-! ## A370WordExact -/

section
namespace A370

def wordPartitionF {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n))) (i : Fin n) :
    Fin n := cycPrev (P.part (finRotate n i)) (finRotate n i)

noncomputable def wordPartitionCycles {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) : ℕ :=
  open Classical in
  (Finset.univ.filter fun i : Fin n => ∀ k : ℕ, i ≤ (wordPartitionF P)^[k] i).card

theorem wordUsed_card {κ : Type*} [DecidableEq κ] {n : ℕ} (w : Fin n → κ) :
    (wordUsed w).card = (Set.range w).ncard := by
  have e : ((wordUsed w : Finset κ) : Set κ) = Set.range w := by
    ext k
    exact mem_wordUsed w k
  rw [← e, Set.ncard_coe_finset]

theorem wordCycle_partition {n : ℕ} (P : Finpartition (Finset.univ : Finset (Fin n)))
    (w : Fin n → Fin n)
    (hpart : ∀ i : Fin n, P.part i = Finset.univ.filter (fun j => w j = w i))
    (hparts : P.parts.card = (Set.range w).ncard) :
    P.parts.card + wordPartitionCycles P + 6 = n+1 ↔
      (Set.range w).ncard + c (wordPerm (List.ofFn w)) + equalAdj n w +
        (Set.range w).ncard + 6 = n+1+n := by
  rw [← wordUsed_card w] at hparts ⊢
  exact wordCycle_of_frozen w (wordPartitionF P) P.parts.card hparts (by
    intro i
    unfold wordPartitionF
    rw [hpart] <;> rfl
    )

end A370
end

/-! ## A370Card -/

section
namespace A370

/-- Definitionally the frozen sequence value (on replacing its local cycle names). -/
noncomputable def frozenCard (n : ℕ) : ℕ :=
  {P : Partition n | P.parts.card + wordPartitionCycles P + 2 * 3 = n + 1}.ncard

def WordGenusThree {n : ℕ} (w : Word n) : Prop :=
  (wordUsed w.val).card + c (wordPerm (List.ofFn w.val)) + equalAdj n w.val +
    (wordUsed w.val).card + 6 = n + 1 + n

theorem frozenCard_word (n : ℕ) :
    frozenCard n = Nat.card {w : Word n // WordGenusThree w} := by
  change Nat.card {P : Partition n // P.parts.card + wordPartitionCycles P + 6 = n+1} = _
  apply Nat.card_congr
  refine (partEquiv n).subtypeEquiv (fun P => ?_)
  have hp := partEquiv_card P
  change P.parts.card = (wordUsed (partEquiv n P).val).card at hp
  have he := wordUsed_card (partEquiv n P).val
  have h := wordCycle_partition P (partEquiv n P).val (partEquiv_part P) (hp.trans he)
  rw [← he] at h
  exact h

end A370
end

/-! ## A370Prefix -/

section
namespace A370

theorem canonical_val_le {n : ℕ} {w : Fin n → Fin n} (hw : Canonical w) (i : Fin n) :
    (w i).val ≤ i.val := by
  apply (WellFounded.induction (InvImage.wf Fin.val Nat.lt_wfRel.wf) i)
  intro i ih
  by_contra! h
  obtain ⟨k, hk, he⟩ := hw i i h
  have hl := ih k hk
  rw [he] at hl
  exact (not_lt_of_ge hl) hk

def used {n : ℕ} (w : Word n) : Finset ℕ :=
  Finset.univ.image fun i => (w.val i).val

theorem used_initial {n : ℕ} (w : Word n) : used w = Finset.range (used w).card := by
  classical
  by_cases hn : (used w).Nonempty
  · let m := (used w).max' hn
    have hm : m ∈ used w := Finset.max'_mem _ _
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    have hr : used w = Finset.range (m + 1) := by
      ext p
      simp only [Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · intro hp
        exact Finset.le_max' _ _ hp
      · intro hp
        rcases lt_or_eq_of_le hp with hp | rfl
        · let j : Fin n := ⟨p, lt_trans (lt_of_lt_of_eq hp hi.symm) (w.val i).isLt⟩
          have hji : j < w.val i := by
            change p < (w.val i).val
            exact lt_of_lt_of_eq hp hi.symm
          obtain ⟨k, _, hk⟩ := w.property i j hji
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, congrArg Fin.val hk⟩
        · exact hm
    rw [hr, Finset.card_range]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem used_card_le {n : ℕ} (w : Word n) : (used w).card ≤ n := by
  exact (Finset.card_image_le).trans (by simp)

private def prefixVal {n : ℕ} (w : Word (n+1)) (i : Fin n) : Fin n :=
  ⟨(w.val i.castSucc).val,
    lt_of_le_of_lt (canonical_val_le w.property i.castSucc) i.isLt⟩

def wordPrefix {n : ℕ} (w : Word (n+1)) : Word n := by
  refine ⟨prefixVal w, ?_⟩
  intro i j h
  have hj : j.castSucc < w.val i.castSucc := h
  obtain ⟨k, hk, he⟩ := w.property i.castSucc j.castSucc hj
  let l : Fin n := ⟨k.val, lt_trans hk i.isLt⟩
  refine ⟨l, hk, Fin.ext ?_⟩
  have hkl : l.castSucc = k := Fin.ext rfl
  change (w.val l.castSucc).val = j.val
  rw [hkl, he]
  rfl

@[simp] theorem prefix_cast {n : ℕ} (w : Word (n+1)) (i : Fin n) :
    ((wordPrefix w).val i).castSucc = w.val i.castSucc := Fin.ext rfl

def appendWord {n : ℕ} (w : Word n) (k : Fin ((used w).card+1)) : Word (n+1) := by
  have hkn : k.val < n+1 := lt_of_lt_of_le k.isLt (Nat.succ_le_succ (used_card_le w))
  let x : Fin (n+1) := ⟨k.val, hkn⟩
  let L : Fin (n+1) → Fin (n+1) := Fin.snoc (fun i => (w.val i).castSucc) x
  refine ⟨L, ?_⟩
  intro i j h
  refine Fin.lastCases ?_ (fun i => ?_) i h
  · rw [show L (Fin.last n) = x by exact Fin.snoc_last _ _]
    intro hj
    have hmem : j.val ∈ used w := by
      rw [used_initial w]
      exact Finset.mem_range.mpr (lt_of_lt_of_le hj (Nat.le_of_lt_succ k.isLt))
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hmem
    exact ⟨a.castSucc, Fin.castSucc_lt_last _, (Fin.snoc_castSucc _ _ _).trans (Fin.ext ha)⟩
  · rw [show L i.castSucc = (w.val i).castSucc by exact Fin.snoc_castSucc _ _ _]
    intro hj
    let j' : Fin n := ⟨j.val, lt_trans hj (w.val i).isLt⟩
    obtain ⟨a, ha, hja⟩ := w.property i j' hj
    exact ⟨a.castSucc, ha, (Fin.snoc_castSucc _ _ _).trans (Fin.ext (show (w.val a).val = j'.val from congrArg Fin.val hja))⟩

@[simp] theorem appendWord_castSucc {n : ℕ} (w : Word n) (k : Fin ((used w).card+1)) (i : Fin n) :
    (appendWord w k).val i.castSucc = (w.val i).castSucc := by
  change @Fin.snoc n (fun _ => Fin (n+1)) (fun a : Fin n => (w.val a).castSucc)
    (⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_succ (used_card_le w))⟩ : Fin (n+1))
    i.castSucc = (w.val i).castSucc
  exact Fin.snoc_castSucc _ _ _

@[simp] theorem appendWord_last {n : ℕ} (w : Word n) (k : Fin ((used w).card+1)) :
    ((appendWord w k).val (Fin.last n)).val = k.val := by
  change (@Fin.snoc n (fun _ => Fin (n+1)) (fun a : Fin n => (w.val a).castSucc)
    (⟨k.val, lt_of_lt_of_le k.isLt (Nat.succ_le_succ (used_card_le w))⟩ : Fin (n+1))
    (Fin.last n)).val = k.val
  rw [Fin.snoc_last]

def lastChoice {n : ℕ} (w : Word (n+1)) : Fin ((used (wordPrefix w)).card+1) := by
  let x := w.val (Fin.last n)
  refine ⟨x.val, Nat.lt_succ_of_le ?_⟩
  by_contra! hi
  let j : Fin (n+1) := ⟨(used (wordPrefix w)).card, lt_trans hi x.isLt⟩
  obtain ⟨k, hk, he⟩ := w.property (Fin.last n) j hi
  let i : Fin n := ⟨k.val, hk⟩
  have hki : i.castSucc = k := Fin.ext rfl
  have hm : j.val ∈ used (wordPrefix w) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by
      change (w.val i.castSucc).val = j.val
      rw [hki,he]⟩
  rw [used_initial] at hm
  exact (Nat.lt_irrefl _ (Finset.mem_range.mp hm))

def wordSnocEquiv (n : ℕ) :
    Word (n+1) ≃ Σ w : Word n, Fin ((used w).card+1) where
  toFun w := ⟨wordPrefix w, lastChoice w⟩
  invFun p := appendWord p.1 p.2
  left_inv w := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Fin.ext (appendWord_last _ _)
    · rw [appendWord_castSucc, prefix_cast]
  right_inv := by
    rintro ⟨w,k⟩
    have hw : wordPrefix (appendWord w k) = w := by
      apply Subtype.ext
      funext i
      apply Fin.castSucc_injective
      rw [prefix_cast, appendWord_castSucc]
    apply Sigma.ext hw
    have hval : (lastChoice (appendWord w k)).val = k.val := by
      change ((appendWord w k).val (Fin.last n)).val = k.val
      exact appendWord_last w k
    exact (Fin.heq_ext_iff (congrArg (fun x : Word n => (used x).card+1) hw)).mpr hval

end A370
end

/-! ## A370WordList -/

section
namespace A370

def wordList {n : ℕ} (w : Word n) : List ℕ :=
  List.ofFn (fun i => (w.val i).val)

theorem wordList_snoc {n : ℕ} (w : Word n) (k : Fin ((used w).card+1)) :
    wordList (appendWord w k) = wordList w ++ [k.val] := by
  unfold wordList
  rw [List.ofFn_succ_last]
  simp only [appendWord_last, appendWord_castSucc, Fin.val_castSucc]

theorem mem_wordList {n : ℕ} (w : Word n) (a : ℕ) :
    a ∈ wordList w ↔ a < (used w).card := by
  have h := used_initial w
  rw [← Finset.mem_range, ← h]
  simp only [wordList, List.mem_ofFn, used, Finset.mem_image, Finset.mem_univ, true_and]

theorem used_append {n : ℕ} (w : Word n) (k : Fin ((used w).card+1)) :
    used (appendWord w k) = insert k.val (used w) := by
  ext a
  have h : a ∈ wordList w ↔ a ∈ used w := by
    rw [mem_wordList, ← Finset.mem_range, ← used_initial]
  have h' : a ∈ wordList (appendWord w k) ↔ a ∈ used (appendWord w k) := by
    rw [mem_wordList, ← Finset.mem_range, ← used_initial]
  rw [← h', wordList_snoc, List.mem_append, List.mem_singleton, Finset.mem_insert, h, or_comm]

theorem used_append_card {n : ℕ} (w : Word n) (k : Fin ((used w).card+1)) :
    (used (appendWord w k)).card = if k.val = (used w).card then (used w).card+1 else (used w).card := by
  rw [used_append]
  have hm : k.val ∈ used w ↔ k.val < (used w).card := by
    have H (x : ℕ) : x ∈ used w ↔ x < (used w).card := by
      rw [← Finset.mem_range, ← used_initial]
    exact H k.val
  split
  · rename_i he
    rw [Finset.card_insert_of_notMem]
    exact fun h => (Nat.ne_of_lt (hm.mp h)) he
  · rename_i he
    rw [Finset.insert_eq_of_mem]
    exact hm.mpr (lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) he)

end A370
end

/-! ## A370Mark -/

section
namespace A370

open scoped BigOperators

def subSum (L : List ℕ) (f : List ℕ → ℕ) : ℕ :=
  match L with
  | [] => f []
  | q :: S => subSum S f + subSum S (fun A => f (q :: A))

def chooseJoin (L : List ℕ) (f : ℕ → List ℕ → ℕ) : ℕ :=
  match L with
  | [] => 0
  | q :: S => q * f q S + chooseJoin S (fun r A => f r (q :: A))

theorem subSum_congr (L : List ℕ) {f g : List ℕ → ℕ}
    (h : ∀ S, f S = g S) : subSum L f = subSum L g := by
  exact congrArg (subSum L) (funext h)

theorem subSum_zero (L : List ℕ) : subSum L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons q S ih => simp [subSum, ih]

theorem subSum_add (L : List ℕ) (f g : List ℕ → ℕ) :
    subSum L (fun A => f A + g A) = subSum L f + subSum L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons q S ih => simp only [subSum, ih]; ac_rfl

theorem subSum_mul (L : List ℕ) (a : ℕ) (f : List ℕ → ℕ) :
    subSum L (fun A => a * f A) = a * subSum L f := by
  induction L generalizing f with
  | nil => rfl
  | cons q S ih => simp only [subSum, ih, Nat.mul_add]

theorem subSum_finset {ι : Type*} (L : List ℕ) (U : Finset ι)
    (f : ι → List ℕ → ℕ) :
    subSum L (fun A => ∑ q ∈ U, f q A) = ∑ q ∈ U, subSum L (f q) := by
  induction L generalizing f with
  | nil => rfl
  | cons q S ih =>
    simp only [subSum, ih, Finset.sum_add_distrib]

theorem chooseJoin_add (L : List ℕ) (f g : ℕ → List ℕ → ℕ) :
    chooseJoin L (fun q A => f q A + g q A) = chooseJoin L f + chooseJoin L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons q S ih => simp only [chooseJoin, Nat.mul_add, ih]; ac_rfl

theorem subSum_chooseJoin (L : List ℕ) (f : ℕ → List ℕ → ℕ) :
    subSum L (fun S => chooseJoin S f) =
      chooseJoin L (fun q S => subSum S (f q)) := by
  induction L generalizing f with
  | nil => rfl
  | cons q S ih =>
    simp only [subSum, chooseJoin, subSum_add, subSum_mul, ih, chooseJoin_add]
    ac_rfl

def markCount : ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, L, j => if L = [] ∧ j = 0 then 1 else 0
  | d+1, b, L, j =>
    markCount d b L j + markCount d (b+1) L j +
      (∑ q ∈ Finset.range (b-1),
        (markCount d (b-(q+1)) L j + markCount d (b-(q+1)) ((q+1)::L) j)) +
      (match j with
      | 0 => 0
      | i+1 => chooseJoin L (fun q S => markCount d (b+q) S i))

def trueCount : ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, j => if j = 0 then 1 else 0
  | d+1, b, L, j =>
    trueCount d b L j + trueCount d (b+1) L j +
      (∑ q ∈ Finset.range (b-1), trueCount d (b-(q+1)) ((q+1)::L) j) +
      (match j with
      | 0 => 0
      | i+1 => chooseJoin L (fun q S => trueCount d (b+q) S i))

theorem subSum_nilTest (L : List ℕ) (j : ℕ) :
    subSum L (fun S => if S = [] ∧ j = 0 then 1 else 0) =
      (if j = 0 then 1 else 0) := by
  induction L with
  | nil => simp [subSum]
  | cons q S ih => simp [subSum, ih, subSum_zero]

theorem true_eq_subsum (d b : ℕ) (L : List ℕ) (j : ℕ) :
    trueCount d b L j = subSum L (fun S => markCount d b S j) := by
  induction d generalizing b L j with
  | zero => exact (subSum_nilTest L j).symm
  | succ d ih =>
    cases j <;>
      simp only [trueCount, markCount, subSum_add, subSum_finset, subSum_chooseJoin,
        Nat.add_zero, ih, subSum]

theorem trueCount_empty (d b j : ℕ) : trueCount d b [] j = markCount d b [] j :=
  true_eq_subsum d b [] j

end A370
end

/-! ## A370CountBridge -/

section
namespace A370

abbrev cleanMove (b : ℕ) (L : List ℕ) :=
  Unit ⊕ (Unit ⊕ (Fin (b-1) ⊕ Σ i : Fin L.length, Fin L[i]))

def moveState {b : ℕ} {L : List ℕ} : cleanMove b L → ℕ × List ℕ
  | .inl () => (b,L)
  | .inr (.inl ()) => (b+1,L)
  | .inr (.inr (.inl q)) => (b-(q.val+1),(q.val+1)::L)
  | .inr (.inr (.inr ⟨i,_⟩)) => (b+L[i],L.eraseIdx i.val)

def moveCost {b : ℕ} {L : List ℕ} : cleanMove b L → ℕ
  | .inr (.inr (.inr _)) => 1
  | _ => 0

private theorem sum_chooseJoin (L : List ℕ) (f : ℕ → List ℕ → ℕ) :
    (∑ i : Fin L.length, ∑ _ : Fin L[i], f L[i] (L.eraseIdx i.val)) = chooseJoin L f := by
  induction L generalizing f with
  | nil => simp [chooseJoin]
  | cons q L ih =>
    have hs := Fin.sum_univ_succ (fun i : Fin (q::L).length =>
      ∑ _ : Fin ((q::L)[i]), f ((q::L)[i]) ((q::L).eraseIdx i.val))
    refine hs.trans ?_
    simp only [List.eraseIdx_cons_zero, Fin.val_zero, Fin.val_succ,
      List.eraseIdx_cons_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, chooseJoin]
    congr 1
    change (∑ i : Fin L.length, L[i] * f L[i] (q :: L.eraseIdx i.val)) = _
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
      using ih (fun r S => f r (q :: S))

theorem trueCount_step (d b : ℕ) (L : List ℕ) (j : ℕ) :
    (∑ m : cleanMove b L, if moveCost m ≤ j then
      trueCount d (moveState m).1 (moveState m).2 (j - moveCost m) else 0) =
      trueCount (d+1) b L j := by
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_unique, moveCost, moveState,
    Nat.zero_le, if_true, Nat.sub_zero, trueCount]
  have hs := @Fin.sum_univ_eq_sum_range ℕ _ (fun q => trueCount d (b-(q+1)) ((q+1)::L) j) (b-1)
  rw [← hs]
  cases j with
  | zero => simp; ac_rfl
  | succ j =>
    simp only [Nat.succ_le_succ_iff, Nat.zero_le, if_true, Nat.succ_sub_one]
    have hJ := sum_chooseJoin L (fun q S => trueCount d (b+q) S j)
    rw [← hJ]
    ac_rfl

section
variable {State : Type*} {Choice : State → Type*} [∀ s, Fintype (Choice s)]
variable (next : ∀ s, Choice s → State) (cost : ∀ s, Choice s → ℕ)

def completionCount : ℕ → State → ℕ → ℕ
  | 0, _, j => if j = 0 then 1 else 0
  | d+1, s, j =>
    ∑ x : Choice s, if cost s x ≤ j then completionCount d (next s x) (j-cost s x) else 0

theorem completion_eq_trueCount (b : State → ℕ) (L : State → List ℕ)
    (choiceEquiv : ∀ s, Choice s ≃ cleanMove (b s) (L s))
    (hb : ∀ s x, b (next s x) = (moveState (choiceEquiv s x)).1)
    (hL : ∀ s x, L (next s x) = (moveState (choiceEquiv s x)).2)
    (hc : ∀ s x, cost s x = moveCost (choiceEquiv s x))
    (d : ℕ) (s : State) (j : ℕ) :
    completionCount next cost d s j = trueCount d (b s) (L s) j := by
  induction d generalizing s j with
  | zero => rfl
  | succ d ih =>
    simp only [completionCount, ih, hb, hL, hc]
    let F : cleanMove (b s) (L s) → ℕ := fun m => if moveCost m ≤ j then
      trueCount d (moveState m).1 (moveState m).2 (j-moveCost m) else 0
    change (∑ x, F (choiceEquiv s x)) = _
    exact ((choiceEquiv s).sum_comp F).trans (trueCount_step d (b s) (L s) j)
end

end A370
end

/-! ## A370History -/

section
namespace A370

noncomputable section
universe u v
variable {State : Type u} {Choice : State → Type v}
variable (next : ∀ s, Choice s → State) (cost : ∀ s, Choice s → ℕ)

/-- A finite chronological stream of actual choices, each at its current state. -/
def History : ℕ → State → Type v
  | 0, _ => PUnit
  | d+1, s => Σ x : Choice s, History d (next s x)

def historyCost : ∀ (d : ℕ) (s : State), History next d s → ℕ
  | 0, _, _ => 0
  | d+1, s, ⟨x,H⟩ => cost s x + historyCost d (next s x) H

variable [∀ s, Fintype (Choice s)]

noncomputable abbrev historyFintype : ∀ d s, Fintype (History next d s)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | d+1, s => by
    haveI := fun x : Choice s => historyFintype d (next s x)
    exact inferInstanceAs (Fintype (Σ x : Choice s, History next d (next s x)))

local instance instHistory (d : ℕ) (s : State) : Fintype (History next d s) :=
  historyFintype next d s

private def goodHistory (d : ℕ) (s : State) (j : ℕ) :=
  {H : History next d s // historyCost next cost d s H = j}

private noncomputable def hsEquiv (d : ℕ) (s : State) (j : ℕ) :
    goodHistory next cost (d+1) s j ≃
      Σ x : Choice s, {H : History next d (next s x) //
        cost s x + historyCost next cost d (next s x) H = j} where
  toFun H := ⟨H.val.1, ⟨H.val.2, H.property⟩⟩
  invFun H := ⟨⟨H.1,H.2.val⟩, H.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fiberCard (d : ℕ) (s : State) (j : ℕ) (x : Choice s) :
    Nat.card {H : History next d (next s x) //
        cost s x + historyCost next cost d (next s x) H = j} =
      if cost s x ≤ j then Nat.card (goodHistory next cost d (next s x) (j-cost s x)) else 0 := by
  classical
  by_cases h : cost s x ≤ j
  · rw [if_pos h]
    apply Nat.card_congr
    unfold goodHistory
    apply Equiv.subtypeEquivRight
    intro H
    omega
  · rw [if_neg h]
    have : IsEmpty {H : History next d (next s x) //
        cost s x + historyCost next cost d (next s x) H = j} :=
      ⟨fun H => h (by rw [← H.property]; exact Nat.le_add_right _ _)⟩
    exact Nat.card_of_isEmpty

theorem history_card (d : ℕ) (s : State) (j : ℕ) :
    Nat.card {H : History next d s // historyCost next cost d s H = j} =
      completionCount next cost d s j := by
  classical
  induction d generalizing s j with
  | zero =>
    cases j with
    | zero =>
      rw [completionCount, if_pos rfl]
      have e : {H : History next 0 s // historyCost next cost 0 s H = 0} ≃ PUnit.{v+1} :=
        ⟨fun _ => ⟨⟩, fun _ => ⟨⟨⟩,rfl⟩, fun x => by rcases x with ⟨⟨⟩,_⟩; rfl,
          fun x => Subsingleton.elim _ _⟩
      exact (Nat.card_congr e).trans (by simp)
    | succ j =>
      rw [completionCount, if_neg (Nat.succ_ne_zero _)]
      have : IsEmpty {H : History next 0 s // historyCost next cost 0 s H = j+1} :=
        ⟨fun H => Nat.noConfusion H.property⟩
      exact Nat.card_of_isEmpty
  | succ d ih =>
    rw [show Nat.card {H : History next (d+1) s // historyCost next cost (d+1) s H = j} =
        Nat.card (goodHistory next cost (d+1) s j) from rfl,
      Nat.card_congr (hsEquiv next cost d s j)]
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, completionCount]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Nat.card_eq_fintype_card, fiberCard]
    congr 1
    exact ih _ _

end

end A370
end

/-! ## A370WordHistory -/

section
namespace A370

abbrev WordState := Σ n : ℕ, Word n
abbrev WordChoice (s : WordState) := Fin ((used s.2).card+1)

def wordNext (s : WordState) (k : WordChoice s) : WordState :=
  ⟨s.1+1, appendWord s.2 k⟩

noncomputable def wordStart (n d : ℕ) :
    (Σ w : Word n, History wordNext d ⟨n,w⟩) ≃ Word (n+d) := by
  induction d generalizing n with
  | zero =>
    exact Equiv.sigmaPUnit _
  | succ d ih =>
    let F : (Σ w : Word n, WordChoice ⟨n,w⟩) → Type :=
      fun x => History wordNext d (wordNext ⟨n,x.1⟩ x.2)
    have e : (Σ x : (Σ w : Word n, WordChoice ⟨n,w⟩), F x) ≃
        (Σ w : Word (n+1), History wordNext d ⟨n+1,w⟩) :=
      Equiv.sigmaCongr (wordSnocEquiv n).symm (fun x => Equiv.refl _)
    have a : n+1+d = n+(d+1) := by omega
    exact (Equiv.sigmaAssoc (fun w k => F ⟨w,k⟩)).symm.trans (e.trans ((ih (n+1)).trans (Equiv.cast (congrArg Word a))))

def singleWord : Word 1 :=
  ⟨fun _ => 0, fun _ _ h => False.elim (Fin.not_lt_zero _ h)⟩

theorem singleWord_unique (w : Word 1) : w = singleWord := by
  apply Subtype.ext
  funext i
  exact Subsingleton.elim _ _

noncomputable def wordHistoryEquiv (d : ℕ) :
    History wordNext d ⟨1,singleWord⟩ ≃ Word (1+d) :=
  (Equiv.ofBijective (fun H => (⟨singleWord,H⟩ : Σ w : Word 1, History wordNext d ⟨1,w⟩)) ⟨by
    intro X Y h
    simpa using (Sigma.mk.inj h).2, by
    rintro ⟨w,H⟩
    have hw := singleWord_unique w
    subst w
    exact ⟨H,rfl⟩⟩).trans (wordStart 1 d)

end A370
end

/-! ## A370MarkChoice -/

section
namespace A370

abbrev InLetters {α : Type*} (A : List α) := {x // x ∈ A}

def inAppend {α : Type*} (A B : List α) :
    InLetters A ⊕ InLetters B → InLetters (A ++ B)
  | .inl a => ⟨a, List.mem_append_left B a.property⟩
  | .inr b => ⟨b, List.mem_append_right A b.property⟩

noncomputable def inAppendEquiv {α : Type*} {A B : List α} (h : A.Disjoint B) :
    InLetters A ⊕ InLetters B ≃ InLetters (A ++ B) := by
  apply Equiv.ofBijective (inAppend A B)
  constructor
  · intro x y hxy
    rcases x with a | b <;> rcases y with c | d
    · exact congrArg Sum.inl (Subtype.ext (show a.val = c.val from
        congrArg (fun z : InLetters (A ++ B) => z.val) hxy))
    · exact False.elim (h a.property ((congrArg Subtype.val hxy).symm ▸ d.property))
    · exact False.elim (h c.property (congrArg Subtype.val hxy ▸ b.property))
    · exact congrArg Sum.inr (Subtype.ext (show b.val = d.val from
        congrArg (fun z : InLetters (A ++ B) => z.val) hxy))
  · intro x
    rcases List.mem_append.mp x.property with hx | hx
    · exact ⟨.inl ⟨x,hx⟩, Subtype.ext rfl⟩
    · exact ⟨.inr ⟨x,hx⟩, Subtype.ext rfl⟩

def ringLetter {α : Type*} (L : List (List α)) :
    (Σ i : Fin L.length, Fin L[i.val].length) → InLetters L.flatten :=
  fun ⟨i,j⟩ => ⟨L[i.val][j.val],
    List.mem_flatten.mpr ⟨L[i.val], List.getElem_mem _, List.getElem_mem _⟩⟩

theorem ringLetter_bijective {α : Type*} (L : List (List α)) (h : L.flatten.Nodup) :
    Function.Bijective (ringLetter L) := by
  obtain ⟨hn, hp⟩ := List.nodup_flatten.mp h
  constructor
  · rintro ⟨i,j⟩ ⟨k,r⟩ he
    have he' : L[i.val][j.val] = L[k.val][r.val] := congrArg Subtype.val he
    have hi : i = k := by
      apply Fin.ext
      rcases lt_trichotomy i.val k.val with hik | hik | hki
      · have hd := (List.pairwise_iff_getElem.mp hp) i.val k.val i.isLt k.isLt hik
        exact False.elim (hd (List.getElem_mem j.isLt) (he'.symm ▸ List.getElem_mem r.isLt))
      · exact hik
      · have hd := (List.pairwise_iff_getElem.mp hp) k.val i.val k.isLt i.isLt hki
        exact False.elim (hd (List.getElem_mem r.isLt) (he' ▸ List.getElem_mem j.isLt))
    subst k
    have hj : j = r := (List.Nodup.get_inj_iff (hn _ (List.getElem_mem i.isLt))).mp he'
    subst r
    rfl
  · intro a
    obtain ⟨R,hR,ha⟩ := List.mem_flatten.mp a.property
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hR
    obtain ⟨r,hr,he⟩ := List.mem_iff_getElem.mp ha
    exact ⟨⟨⟨j,hj⟩,⟨r,hr⟩⟩,Subtype.ext he⟩

noncomputable def ringChoiceEquiv {α : Type*} (L : List (List α)) (h : L.flatten.Nodup) :
    (Σ i : Fin L.length, Fin L[i.val].length) ≃ InLetters L.flatten :=
  Equiv.ofBijective (ringLetter L) (ringLetter_bijective L h)

def singletonChoice {α : Type*} (a : α) : Unit ≃ InLetters [a] where
  toFun _ := ⟨a, by simp⟩
  invFun _ := ()
  left_inv x := by cases x; rfl
  right_inv x := Subtype.ext (by simpa using (List.mem_singleton.mp x.property).symm)

abbrev actualMove {α : Type*} (A : List α) (L : List (List α)) :=
  Unit ⊕ (Unit ⊕ (Fin A.length ⊕ Σ i : Fin L.length, Fin L[i.val].length))

noncomputable def actualChoiceEquiv {α : Type*} [DecidableEq α] (p q : α)
    (A : List α) (L : List (List α)) (hn : ([p] ++ ([q] ++ (A ++ L.flatten))).Nodup) :
    actualMove A L ≃ InLetters ([p] ++ ([q] ++ (A ++ L.flatten))) := by
  have hmid := hn.of_append_right
  have hbot := hmid.of_append_right
  exact (Equiv.sumCongr (singletonChoice p)
    ((Equiv.sumCongr (singletonChoice q)
      ((Equiv.sumCongr (List.Nodup.getEquiv A hbot.of_append_left)
        (ringChoiceEquiv L hbot.of_append_right)).trans (inAppendEquiv hbot.disjoint))).trans
       (inAppendEquiv hmid.disjoint))).trans (inAppendEquiv hn.disjoint)

end A370
end

/-! ## A370MarkCycle -/

section
namespace A370

open Equiv

theorem formPerm_concat_edge {α : Type*} [DecidableEq α]
    (U : List α) (a b : α) (V : List α) :
    ((U ++ [a]) ++ (b :: V)).formPerm =
      (U ++ [a]).formPerm * swap a b * (b :: V).formPerm := by
  induction U with
  | nil => simp [List.formPerm_cons_cons]
  | cons u U ih =>
    cases U with
    | nil => simpa [List.formPerm_cons_cons, List.formPerm_pair, mul_assoc] using
        congrArg (fun p : Perm α => swap u a * p) ih
    | cons z U =>
      simpa [List.formPerm_cons_cons, mul_assoc] using
        congrArg (fun p : Perm α => swap u z * p) ih

theorem formPerm_join_ends {α : Type*} [DecidableEq α]
    (U V : List α) (a b : α) (ha : a ∉ V ++ [b]) :
    ((U ++ [a]) ++ (V ++ [b])).formPerm =
      (U ++ [a]).formPerm * (V ++ [b]).formPerm * swap a b := by
  cases V with
  | nil => simpa using List.formPerm_append_pair U a b
  | cons v V =>
    have hleft : (v :: (V ++ [b])).formPerm a = a :=
      List.formPerm_apply_of_notMem (by simpa using ha)
    have hright : (v :: (V ++ [b])).formPerm b = v :=
      List.formPerm_cons_concat_apply_last v b V
    have he := Equiv.mul_swap_eq_swap_mul ((v :: (V ++ [b])).formPerm) a b
    rw [hleft, hright] at he
    simpa only [List.cons_append, formPerm_concat_edge, mul_assoc, he]

theorem formPerm_split_ends {α : Type*} [DecidableEq α]
    (U V : List α) (a b : α) (ha : a ∉ V ++ [b]) :
    ((U ++ [a]) ++ (V ++ [b])).formPerm * swap b a =
      (U ++ [a]).formPerm * (V ++ [b]).formPerm := by
  rw [formPerm_join_ends U V a b ha, Equiv.swap_comm b a, mul_assoc]
  simp

theorem split_size_at {α : Type*} (A : List α) (i : Fin A.length) :
    (A.take i.val).length + 1 = i.val + 1 ∧
      (A.drop (i.val+1)).length + 1 = A.length + 1 - (i.val+1) := by
  have hi := i.isLt
  simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), List.length_drop,
    true_and]
  omega

end A370
end

/-! ## A370MarkLocal -/

section
namespace A370

open Equiv

theorem formPerm_rotate_to_end {α : Type*} [DecidableEq α]
    (V W : List α) (a : α) (h : (V ++ a :: W).Nodup) :
    (W ++ V ++ [a]).formPerm = (V ++ a :: W).formPerm := by
  have hh : ((V ++ [a]) ++ W).Nodup := by simpa [List.append_assoc] using h
  have he := List.formPerm_eq_of_isRotated hh (List.isRotated_append (l := V ++ [a]) (l' := W))
  simpa [List.append_assoc] using he.symm

theorem formPerm_disjoint_lists {α : Type*} [DecidableEq α]
    {U V : List α} (h : U.Disjoint V) : U.formPerm.Disjoint V.formPerm := by
  intro x
  by_cases hx : x ∈ U
  · exact Or.inr (List.formPerm_apply_of_notMem fun hv => h hx hv)
  · exact Or.inl (List.formPerm_apply_of_notMem hx)

def markCycleProd {α : Type*} [DecidableEq α] : List (List α) → Perm α
  | [] => 1
  | A :: L => A.formPerm * markCycleProd L

theorem markCycleProd_fixes {α : Type*} [DecidableEq α] (L : List (List α)) (a : α)
    (h : a ∉ L.flatten) : markCycleProd L a = a := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    have ha : a ∉ A := fun ha => h (by simp [ha])
    have hl : a ∉ L.flatten := fun hl => h (by simp [hl])
    simp only [markCycleProd, Perm.mul_apply, ih hl, List.formPerm_apply_of_notMem ha]

theorem markCycleProd_commute_swap {α : Type*} [DecidableEq α] (L : List (List α)) (a b : α)
    (ha : a ∉ L.flatten) (hb : b ∉ L.flatten) :
    markCycleProd L * swap a b = swap a b * markCycleProd L := by
  simpa [markCycleProd_fixes L a ha, markCycleProd_fixes L b hb] using
    Equiv.mul_swap_eq_swap_mul (markCycleProd L) a b

theorem formPerm_split_around {α : Type*} [DecidableEq α] (U V : List α) (p a : α)
    (h : (U ++ a :: (V ++ [p])).Nodup) :
    (U ++ a :: (V ++ [p])).formPerm * swap p a =
      (V ++ [p]).formPerm * (U ++ [a]).formPerm := by
  have hh : ((U ++ [a]) ++ (V ++ [p])).Nodup := by simpa [List.append_assoc] using h
  have hd := hh.disjoint
  have ha : a ∉ V ++ [p] := fun hm => hd (by simp) hm
  have hs := formPerm_split_ends U V a p ha
  rw [(formPerm_disjoint_lists hd).commute.eq] at hs
  simpa [List.append_assoc] using hs

theorem wordPerm_head_to_last {α : Type*} [DecidableEq α] (p : α) (w : List α) :
    wordPerm (p :: w) p = (p :: w).getLast (List.cons_ne_nil p w) := by
  apply (p :: w).formPerm.injective
  change (p :: w).formPerm ((p :: w).formPerm.symm p) =
    (p :: w).formPerm ((p :: w).getLast (List.cons_ne_nil p w))
  rw [Equiv.apply_symm_apply, List.formPerm_apply_getLast]

theorem wordPerm_star_snoc {α : Type*} [DecidableEq α] (p a : α) (w : List α) :
    wordPerm ((p :: w) ++ [a]) =
      wordPerm (p :: w) * swap p ((wordPerm (p :: w)).symm a) := by
  rw [wordPerm_snoc _ (List.cons_ne_nil _ _), Equiv.mul_swap_eq_swap_mul,
    Equiv.apply_symm_apply, wordPerm_head_to_last]

theorem star_split_update {α : Type*} [DecidableEq α]
    (U V : List α) (p a : α) (R : List (List α))
    (h : (U ++ a :: (V ++ [p])).Nodup) (hp : p ∉ R.flatten) (ha : a ∉ R.flatten) :
    ((U ++ a :: (V ++ [p])).formPerm * markCycleProd R) * swap p a =
      (V ++ [p]).formPerm * markCycleProd ((U ++ [a]) :: R) := by
  rw [mul_assoc, markCycleProd_commute_swap R p a hp ha, ← mul_assoc,
    formPerm_split_around U V p a h, markCycleProd, mul_assoc]

theorem star_merge_update {α : Type*} [DecidableEq α]
    (U V : List α) (p a : α) (R : List (List α))
    (hd : (V ++ [a]).Disjoint (U ++ [p])) (hp : p ∉ R.flatten) (ha : a ∉ R.flatten) :
    ((U ++ [p]).formPerm * markCycleProd ((V ++ [a]) :: R)) * swap p a =
      (((V ++ [a]) ++ U) ++ [p]).formPerm * markCycleProd R := by
  have he : a ∉ U ++ [p] := fun hm => hd (by simp) hm
  simp only [markCycleProd, ← mul_assoc]
  rw [mul_assoc (_ * _) (markCycleProd R) (swap p a),
    markCycleProd_commute_swap R p a hp ha, ← mul_assoc]
  rw [← (formPerm_disjoint_lists hd).commute.eq,
    Equiv.swap_comm p a, ← formPerm_join_ends V U a p he, List.append_assoc]
  simp [List.append_assoc]

theorem take_elem_drop {α : Type*} (A : List α) (i : Fin A.length) :
    A.take i.val ++ A[i.val] :: A.drop (i.val+1) = A := by
  rw [List.cons_getElem_drop_succ (h := i.isLt), List.take_append_drop]

end A370
end

/-! ## A370MarkStep -/

section
namespace A370

abbrev circleMove {α : Type*} (A : List α) (L : List (List α)) :=
  Unit ⊕ (Unit ⊕ (Fin A.length ⊕ Σ i : Fin L.length, Fin L[i.val].length))

def endAt {α : Type*} (R : List α) (j : Fin R.length) : List α :=
  R.drop (j.val+1) ++ R.take j.val ++ [R[j.val]]

theorem endAt_length {α : Type*} (R : List α) (j : Fin R.length) :
    (endAt R j).length = R.length := by
  have hj := j.isLt
  simp only [endAt, List.length_append, List.length_drop, List.length_take,
    Nat.min_eq_left (Nat.le_of_lt hj), List.length_singleton]
  omega

theorem endAt_formPerm {α : Type*} [DecidableEq α] (R : List α) (j : Fin R.length)
    (h : R.Nodup) : (endAt R j).formPerm = R.formPerm := by
  have hh : (R.take j.val ++ R[j.val] :: R.drop (j.val+1)).Nodup := by
    rw [take_elem_drop]; exact h
  unfold endAt
  rw [formPerm_rotate_to_end _ _ _ hh, take_elem_drop]

def circleStep {α : Type*} {A : List α} {L : List (List α)} (q : α) :
    circleMove A L → List α × List (List α)
  | .inl () => (A,L)
  | .inr (.inl ()) => (q::A,L)
  | .inr (.inr (.inl i)) => (A.drop (i.val+1), (A.take i.val ++ [A[i.val]]) :: L)
  | .inr (.inr (.inr ⟨i,j⟩)) => (endAt L[i.val] j ++ A, L.eraseIdx i.val)

theorem circleStep_split_sizes {α : Type*} {A : List α} {L : List (List α)}
    (q : α) (i : Fin A.length) :
    let S := circleStep (L := L) q (.inr (.inr (.inl i)))
    S.1.length+1 = A.length+1-(i.val+1) ∧
      S.2.map List.length = (i.val+1)::L.map List.length := by
  dsimp [circleStep]
  exact ⟨(split_size_at A i).2, by simpa using Nat.succ_le_of_lt i.isLt⟩

theorem circleStep_join_sizes {α : Type*} {A : List α} {L : List (List α)}
    (q : α) (i : Fin L.length) (j : Fin L[i.val].length) :
    let S := circleStep (A := A) q (.inr (.inr (.inr ⟨i,j⟩)))
    S.1.length+1 = A.length+1+L[i.val].length ∧
      S.2.map List.length = (L.map List.length).eraseIdx i.val := by
  dsimp [circleStep]
  simp only [List.length_append, endAt_length, List.eraseIdx_map]
  exact ⟨by ac_rfl, trivial⟩

end A370
end

/-! ## A370MarkModel -/

section
namespace A370

def actualMoveClean {α : Type*} (A : List α) (L : List (List α)) :
    actualMove A L ≃ cleanMove (A.length+1) (L.map List.length) :=
  Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumCongr (Equiv.refl Unit)
    (Equiv.sumCongr (finCongr (Nat.add_sub_cancel A.length 1))
      (Equiv.sigmaCongr (finCongr (List.length_map _).symm) (fun i =>
        finCongr (by simp)))))

theorem circleStep_clean {α : Type*} (q : α) (A : List α) (L : List (List α))
    (m : actualMove A L) :
    let s := circleStep q m
    (s.1.length+1, s.2.map List.length) = moveState (actualMoveClean A L m) := by
  rcases m with u | u
  · cases u; rfl
  rcases u with u | u
  · cases u; rfl
  rcases u with i | ⟨i,j⟩
  · exact Prod.ext (circleStep_split_sizes q i).1 (circleStep_split_sizes q i).2
  · have h := circleStep_join_sizes (A := A) q i j
    exact Prod.ext (by simpa [actualMoveClean, moveState, Equiv.sigmaCongr, Equiv.sigmaCongrLeft, Equiv.sigmaCongrRight, finCongr, Fin.cast] using h.1) h.2

end A370
end

/-! ## A370MarkSeen -/

section
namespace A370

theorem endAt_perm {α : Type*} (R : List α) (j : Fin R.length) :
    (endAt R j).Perm R := by
  unfold endAt
  rw [List.append_assoc]
  calc
    (R.drop (j.val+1) ++ (R.take j.val ++ [R[j.val]])).Perm
        ((R.take j.val ++ [R[j.val]]) ++ R.drop (j.val+1)) := List.perm_append_comm
    List.Perm _ R := by rw [List.append_assoc, List.singleton_append, take_elem_drop]

def newLetter {α : Type*} {A : List α} {L : List (List α)} :
    circleMove A L → Bool
  | .inr (.inl _) => true
  | _ => false

theorem circleStep_seen {α : Type*} {A : List α} {L : List (List α)} (q : α)
    (m : circleMove A L) :
    let S := circleStep q m
    (S.1 ++ S.2.flatten).Perm (if newLetter m then q :: (A ++ L.flatten) else A ++ L.flatten) := by
  rcases m with u | u
  · cases u; exact List.Perm.refl _
  rcases u with u | u
  · cases u; exact List.Perm.refl _
  rcases u with i | ⟨i,j⟩
  · have hs : (A.drop (i.val+1) ++ (A.take i.val ++ [A[i.val]])).Perm
        ((A.take i.val ++ [A[i.val]]) ++ A.drop (i.val+1)) := List.perm_append_comm
    have hh := hs.append_right L.flatten
    have he : (A.take i.val ++ [A[i.val]]) ++ A.drop (i.val+1) = A := by
      simpa only [List.append_assoc, List.singleton_append] using take_elem_drop A i
    rw [he] at hh
    simpa [circleStep, newLetter, List.append_assoc] using hh
  · let R := (L.eraseIdx i.val).flatten
    have h₀ := ((endAt_perm L[i.val] j).append_right A).append_right R
    have hs : (L[i.val] ++ A).Perm (A ++ L[i.val]) := List.perm_append_comm
    have h₁ := hs.append_right R
    have h₂ : (L[i.val] ++ R).Perm L.flatten :=
      by simpa [List.flatMap, R] using (List.getElem_cons_eraseIdx_perm i.isLt).flatMap_right id
    have h₃ := (h₀.trans h₁).trans (by simpa [List.append_assoc] using h₂.append_left A)
    exact h₃

end A370
end

/-! ## A370MarkWord -/

section
namespace A370

theorem wordPerm_preserves_list {α : Type*} [DecidableEq α] (w B : List α)
    (hw : ∀ a ∈ w, a ∈ B) (a : α) :
    a ∈ B ↔ wordPerm w a ∈ B := by
  have hfix (b : α) (h : b ∉ B) : wordPerm w b = b :=
    wordPerm_fixes_absent (fun hb => h (hw b hb))
  constructor
  · intro ha
    by_contra hb
    have he : wordPerm w (wordPerm w a) = wordPerm w a := hfix _ hb
    have he' : wordPerm w a = a := (wordPerm w).injective he
    exact hb (he'.symm ▸ ha)
  · intro ha
    by_contra hb
    exact hb (hfix _ hb ▸ ha)

noncomputable def wordActualChoice {α : Type*} [DecidableEq α] (w : List α) (p q : α)
    (A : List α) (L : List (List α))
    (h : ([p] ++ ([q] ++ (A ++ L.flatten))).Nodup)
    (hw : ∀ a ∈ w, a ∈ [p] ++ ([q] ++ (A ++ L.flatten))) :
    InLetters ([p] ++ ([q] ++ (A ++ L.flatten))) ≃ actualMove A L :=
  ((Equiv.subtypeEquiv (wordPerm w) (wordPerm_preserves_list w _ hw)).symm).trans
    (actualChoiceEquiv p q A L h).symm

-- The letter represented by a standard star move, before converting to a word letter.
def actualLabel {α : Type*} (p q : α) {A : List α} {L : List (List α)} :
    actualMove A L → α
  | .inl () => p
  | .inr (.inl ()) => q
  | .inr (.inr (.inl i)) => A[i.val]
  | .inr (.inr (.inr ⟨i,j⟩)) => L[i.val][j.val]

theorem actualChoiceEquiv_apply_val {α : Type*} [DecidableEq α] (p q : α)
    (A : List α) (L : List (List α)) (h : ([p] ++ ([q] ++ (A ++ L.flatten))).Nodup)
    (m : actualMove A L) :
    ((actualChoiceEquiv p q A L h) m).val = actualLabel p q m := by
  rcases m with u | u
  · cases u; rfl
  rcases u with u | u
  · cases u; rfl
  rcases u with i | ⟨i,j⟩ <;> rfl

theorem actualLabel_wordActualChoice {α : Type*} [DecidableEq α] (w : List α) (p q : α)
    (A : List α) (L : List (List α)) (h : ([p] ++ ([q] ++ (A ++ L.flatten))).Nodup)
    (hw : ∀ a ∈ w, a ∈ [p] ++ ([q] ++ (A ++ L.flatten)))
    (d : InLetters ([p] ++ ([q] ++ (A ++ L.flatten)))) :
    actualLabel p q (wordActualChoice w p q A L h hw d) = (wordPerm w).symm d.val := by
  rw [← actualChoiceEquiv_apply_val p q A L h]
  simp only [wordActualChoice, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

end A370
end

/-! ## A370MarkOuter -/

section
namespace A370

open Equiv

theorem markCycleProd_get_erase {α : Type*} [DecidableEq α] (L : List (List α))
    (hL : L.flatten.Nodup) (i : Fin L.length) :
    markCycleProd L = L[i.val].formPerm * markCycleProd (L.eraseIdx i.val) := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons W L ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have hcat : (W ++ L.flatten).Nodup := hL
      have hdis : W.Disjoint L[j.val] := by
        intro a ahw ahj
        exact hcat.disjoint ahw (List.mem_flatten.mpr
          ⟨L[j.val], List.getElem_mem j.isLt, ahj⟩)
      simp only [Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, markCycleProd]
      rw [ih hcat.of_append_right j, ← mul_assoc,
        (formPerm_disjoint_lists hdis).commute.eq, mul_assoc]

theorem star_fresh_update {α : Type*} [DecidableEq α]
    (A : List α) (p a : α) (R : List (List α))
    (haA : a ∉ A ++ [p]) (hp : p ∉ R.flatten) (ha : a ∉ R.flatten) :
    ((A ++ [p]).formPerm * markCycleProd R) * swap p a =
      (a :: (A ++ [p])).formPerm * markCycleProd R := by
  have hd : ([a] : List α).Disjoint (A ++ [p]) := by simpa [List.disjoint_left] using haA
  simpa [markCycleProd] using star_merge_update A [] p a R hd hp ha

end A370
end

/-! ## A370MarkTransition -/

section
namespace A370

open Equiv

def representedPerm {α : Type*} [DecidableEq α] (p : α) (A : List α) (L : List (List α)) :
    Perm α := (A ++ [p]).formPerm * markCycleProd L

theorem circleStep_perm {α : Type*} [DecidableEq α] (p q : α)
    (A : List α) (L : List (List α))
    (hn : ((A ++ [p]) ++ L.flatten).Nodup) (hq : q ∉ (A ++ [p]) ++ L.flatten)
    (m : actualMove A L) :
    let S := circleStep q m
    representedPerm p S.1 S.2 = representedPerm p A L * swap p (actualLabel p q m) := by
  have hp : p ∉ L.flatten := fun hm => hn.disjoint (by simp) hm
  rcases m with u | u
  · cases u
    simp [circleStep, actualLabel]; rfl
  rcases u with u | u
  · cases u
    exact (star_fresh_update A p q L
      (fun hm => hq (List.mem_append_left _ hm)) hp
      (fun hm => hq (List.mem_append_right _ hm))).symm
  rcases u with i | ⟨i,j⟩
  · have he : A.take i.val ++ A[i.val] :: (A.drop (i.val+1) ++ [p]) = A ++ [p] := by
      calc
        A.take i.val ++ A[i.val] :: (A.drop (i.val+1) ++ [p]) =
          (A.take i.val ++ A[i.val] :: A.drop (i.val+1)) ++ [p] := by
            simp only [List.append_assoc, List.cons_append]
        _ = A ++ [p] := congrArg (· ++ [p]) (take_elem_drop A i)
    have hm : A[i.val] ∈ A ++ [p] := List.mem_append_left _ (List.getElem_mem i.isLt)
    have hsub := star_split_update (A.take i.val) (A.drop (i.val+1)) p A[i.val] L
      (by rw [he]; exact hn.of_append_left) hp (fun h => hn.disjoint hm h)
    rw [he] at hsub
    exact hsub.symm
  · let C := L[i.val]
    let R := L.eraseIdx i.val
    let a := C[j.val]
    let V := C.drop (j.val+1) ++ C.take j.val
    have hC : C.Nodup := (List.nodup_flatten.mp hn.of_append_right).1 _ (List.getElem_mem i.isLt)
    have haC : a ∈ C := List.getElem_mem j.isLt
    have hsub (x : α) (hx : x ∈ C) : x ∈ L.flatten :=
      List.mem_flatten.mpr ⟨C, List.getElem_mem i.isLt, hx⟩
    have hcperm : (C ++ R.flatten).Perm L.flatten :=
      by simpa [List.flatMap, C, R] using (List.getElem_cons_eraseIdx_perm i.isLt).flatMap_right id
    have hcr := hcperm.nodup_iff.mpr hn.of_append_right
    have hrp : p ∉ R.flatten := fun h => hp (hcperm.mem_iff.mp (List.mem_append_right _ h))
    have hra : a ∉ R.flatten := fun h => hcr.disjoint haC h
    have hd : (V ++ [a]).Disjoint (A ++ [p]) := by
      intro x hx hxA
      exact hn.disjoint hxA (hsub _ ((endAt_perm C j).mem_iff.mp hx))
    have hm := star_merge_update A V p a R hd hrp hra
    have hmL := markCycleProd_get_erase L hn.of_append_right i
    change representedPerm p (V ++ [a] ++ A) R = representedPerm p A L * swap p a
    unfold representedPerm
    rw [hmL, ← endAt_formPerm C j hC]
    exact hm.symm

end A370
end

/-! ## A370Tracked -/

section
namespace A370

structure Tracked where
  n : ℕ
  w : Word n
  A : List ℕ
  L : List (List ℕ)
  head : ∃ t, wordList w = 0 :: t
  nd : (0 :: (A ++ L.flatten)).Nodup
  seen : ∀ a, a ∈ 0 :: (A ++ L.flatten) ↔ a < (used w).card
  repr : wordPerm (wordList w) = representedPerm 0 A L

namespace Tracked
variable (s : Tracked)

abbrev q := (used s.w).card
abbrev alphabet := [0] ++ ([s.q] ++ (s.A ++ s.L.flatten))

theorem q_absent : s.q ∉ 0 :: (s.A ++ s.L.flatten) :=
  fun h => (Nat.lt_irrefl _) ((s.seen _).mp h)

theorem alph_mem (a : ℕ) : a ∈ s.alphabet ↔ a < s.q+1 := by
  have hh := s.seen a
  simp only [List.mem_cons, List.singleton_append] at hh ⊢
  constructor
  · intro h
    rcases h with h|h|h
    · exact Nat.lt_succ_of_lt (hh.mp (Or.inl h))
    · omega
    · exact Nat.lt_succ_of_lt (hh.mp (Or.inr h))
  · intro h
    by_cases he : a = s.q
    · exact Or.inr (Or.inl he)
    · rcases hh.mpr (show a < s.q by omega) with ha|ha
      · exact Or.inl ha
      · exact Or.inr (Or.inr ha)

theorem alph_nd : s.alphabet.Nodup := by
  have h := s.q_absent
  have hs := s.nd
  simp only [List.mem_cons, not_or] at h
  simpa only [List.singleton_append, List.nodup_cons, List.mem_cons, not_or] using
    And.intro (And.intro (Ne.symm h.1) hs.notMem) (And.intro h.2 hs.of_cons)

theorem word_mem_alph : ∀ a ∈ wordList s.w, a ∈ s.alphabet := by
  intro a h
  exact (s.alph_mem a).mpr (Nat.lt_succ_of_lt ((mem_wordList s.w a).mp h))

def letterEquiv : Fin (s.q+1) ≃ InLetters s.alphabet where
  toFun x := ⟨x.val,(s.alph_mem _).mpr x.isLt⟩
  invFun x := ⟨x.val,(s.alph_mem _).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def choice : Fin (s.q+1) ≃ actualMove s.A s.L :=
  s.letterEquiv.trans (wordActualChoice (wordList s.w) 0 s.q s.A s.L s.alph_nd s.word_mem_alph)

theorem local_label (k : Fin (s.q+1)) :
    actualLabel 0 s.q (s.choice k) = (wordPerm (wordList s.w)).symm k.val :=
  actualLabel_wordActualChoice _ _ _ _ _ s.alph_nd s.word_mem_alph (s.letterEquiv k)

theorem fresh_iff (k : Fin (s.q+1)) : newLetter (s.choice k) = true ↔ k.val = s.q := by
  have hfix := wordPerm_fixes_absent (l := wordList s.w) (d := s.q)
    (fun h => (Nat.lt_irrefl _) ((mem_wordList s.w _).mp h))
  have hloc := s.local_label k
  have hl : actualLabel 0 s.q (s.choice k) = s.q ↔ k.val = s.q := by
    rw [hloc]
    rw [Equiv.symm_apply_eq, hfix]
  rw [← hl]
  have ha := s.q_absent
  have h0 : (0 : ℕ) ≠ s.q := fun e => ha (by simp [← e])
  have hA : s.q ∉ s.A := fun h => ha (by simp [h])
  have hL : s.q ∉ s.L.flatten := fun h => ha (by simp [h])
  generalize hm : s.choice k = m
  rcases m with u | u
  · cases u
    simp [actualLabel, newLetter, h0]
  rcases u with u | u
  · cases u
    simp [actualLabel, newLetter]
  rcases u with i | ⟨i,j⟩
  · have hh : s.A[i.val] ≠ s.q := fun e => hA (e ▸ List.getElem_mem _)
    simp [actualLabel, newLetter, hh]
  · have hh : s.L[i.val][j.val] ≠ s.q := fun e =>
      hL (List.mem_flatten.mpr ⟨s.L[i.val], List.getElem_mem _, e ▸ List.getElem_mem _⟩)
    simp [actualLabel, newLetter, hh]

theorem rot_nd : ((s.A ++ [0]) ++ s.L.flatten).Nodup := by
  have hp : (s.A ++ [0]).Perm (0 :: s.A) := by simpa using List.perm_append_comm
  exact (hp.append_right s.L.flatten).nodup_iff.mpr s.nd

theorem rot_absent : s.q ∉ (s.A ++ [0]) ++ s.L.flatten := by
  simpa [List.mem_cons, List.mem_append, or_left_comm, or_assoc] using s.q_absent

noncomputable def step (k : Fin (s.q+1)) : Tracked := by
  let t := circleStep s.q (s.choice k)
  have hm : (t.1 ++ t.2.flatten).Perm
      (if k.val = s.q then s.q :: (s.A ++ s.L.flatten) else s.A ++ s.L.flatten) := by
    have hs := circleStep_seen s.q (s.choice k)
    change (t.1 ++ t.2.flatten).Perm (if newLetter (s.choice k) = true then _ else _) at hs
    by_cases hk : k.val = s.q
    · simpa only [if_pos hk, if_pos ((s.fresh_iff k).mpr hk)] using hs
    · simpa only [if_neg hk, if_neg (fun h => hk ((s.fresh_iff k).mp h))] using hs
  refine ⟨s.n+1, appendWord s.w k, t.1,t.2,?_,?_,?_,?_⟩
  · obtain ⟨v,hv⟩ := s.head
    exact ⟨v++[k.val], by rw [wordList_snoc,hv]; rfl⟩
  · apply (hm.cons 0).nodup_iff.mpr
    by_cases hk : k.val = s.q
    · rw [if_pos hk]
      exact s.alph_nd
    · simpa [hk] using s.nd
  · intro a
    rw [(hm.cons 0).mem_iff, used_append_card]
    by_cases hk : k.val = s.q
    · rw [if_pos hk]
      change a ∈ s.alphabet ↔ a < (if k.val = s.q then s.q+1 else s.q)
      rw [if_pos hk]
      exact s.alph_mem a
    · simp only [if_neg hk]
      exact s.seen a
  · obtain ⟨v,hv⟩ := s.head
    rw [wordList_snoc,hv,wordPerm_star_snoc,← hv,← s.local_label k,s.repr]
    exact (circleStep_perm 0 s.q s.A s.L s.rot_nd s.rot_absent (s.choice k)).symm

end Tracked
end A370

namespace A370.Tracked

noncomputable def init : Tracked where
  n := 1
  w := singleWord
  A := []
  L := []
  head := ⟨[], by simp [wordList, singleWord, List.ofFn_succ]⟩
  nd := by simp
  seen := by
    intro a
    have h : wordList singleWord = [0] := by simp [wordList, singleWord, List.ofFn_succ]
    simpa [h] using mem_wordList singleWord a
  repr := by simp [wordList, singleWord, List.ofFn_succ, representedPerm, markCycleProd, wordPerm]

noncomputable def clean (s : Tracked) : Fin (s.q+1) ≃ cleanMove (s.A.length+1) (s.L.map List.length) :=
  s.choice.trans (actualMoveClean s.A s.L)

noncomputable def cost (s : Tracked) (k : Fin (s.q+1)) : ℕ := moveCost (s.clean k)

theorem step_clean (s : Tracked) (k : Fin (s.q+1)) :
    ((s.step k).A.length+1,(s.step k).L.map List.length) = moveState (s.clean k) :=
  circleStep_clean s.q s.A s.L (s.choice k)

theorem completion_trueCount (d j : ℕ) :
    completionCount step cost d init j = trueCount d 1 [] j :=
  completion_eq_trueCount step cost (fun s => s.A.length+1) (fun s => s.L.map List.length) clean
    (fun s k => congrArg Prod.fst (step_clean s k))
    (fun s k => congrArg Prod.snd (step_clean s k))
    (fun _ _ => rfl) d init j

end A370.Tracked
end

/-! ## A370TrackHistory -/

section
namespace A370

namespace Tracked

noncomputable def run : (d : ℕ) → (s : Tracked) → History step d s → Tracked
  | 0,s,_ => s
  | d+1,s,⟨k,H⟩ => run d (s.step k) H

noncomputable def projected : (d : ℕ) → (s : Tracked) → History step d s ≃ History wordNext d ⟨s.n,s.w⟩
  | 0,_ => Equiv.refl _
  | d+1,s => Equiv.sigmaCongrRight (fun k => projected d (s.step k))

theorem project_run (d : ℕ) (s : Tracked) (h : History step d s) :
    (⟨(run d s h).n,(run d s h).w⟩ : WordState) =
      ⟨s.n+d,wordStart s.n d ⟨s.w, projected d s h⟩⟩ := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    obtain ⟨k,g⟩ := h
    have hg := ih (s.step k) g
    rw [run, hg]
    let U := wordStart (s.n+1) d ⟨appendWord s.w k, projected d (s.step k) g⟩
    have ht : s.n+1+d = s.n+(d+1) := by omega
    change (⟨s.n+1+d,U⟩ : WordState) =
      ⟨s.n+(d+1),cast (congrArg Word ht) U⟩
    exact Sigma.ext ht (cast_heq _ _).symm

noncomputable def toWord (d : ℕ) : History step d init ≃ Word (1+d) :=
  (projected d init).trans (wordHistoryEquiv d)

theorem run_toWord (d : ℕ) (h : History step d init) :
    (⟨(run d init h).n,(run d init h).w⟩ : WordState) =
      ⟨1+d,toWord d h⟩ := project_run d init h

end Tracked
end A370
end

/-! ## A370MarkBalance -/

section
namespace A370

def actualNontrivial {α : Type*} {A : List α} {L : List (List α)} :
    actualMove A L → ℕ
  | .inl _ => 0
  | _ => 1

theorem circleStep_balance {α : Type*} (q : α) (A : List α) (L : List (List α))
    (m : actualMove A L) :
    2 * moveCost (actualMoveClean A L m) + (circleStep q m).2.length +
      (if newLetter m then 1 else 0) = L.length + actualNontrivial m := by
  rcases m with u | u
  · cases u; simp [actualMoveClean, moveCost, circleStep, newLetter, actualNontrivial]
  rcases u with u | u
  · cases u; simp [actualMoveClean, moveCost, circleStep, newLetter, actualNontrivial]
  rcases u with i | ⟨i,j⟩
  · simp [actualMoveClean, moveCost, circleStep, newLetter, actualNontrivial]
  · have hi := List.length_eraseIdx_add_one i.isLt
    change 2 * 1 + (L.eraseIdx i.val).length + 0 = L.length + 1
    omega

theorem circleStep_nonempty {α : Type*} (q : α) (A : List α) (L : List (List α))
    (h : ∀ R ∈ L, R ≠ []) (m : actualMove A L) :
    ∀ R ∈ (circleStep q m).2, R ≠ [] := by
  rcases m with u | u
  · cases u; exact h
  rcases u with u | u
  · cases u; exact h
  rcases u with i | ⟨i,j⟩
  · intro R hr
    rcases List.mem_cons.mp hr with he | he
    · subst R
      intro hnil
      have hpos : 0 < (A.take i.val ++ [A[i.val]]).length := by
        rw [List.length_append, List.length_singleton]
        exact Nat.succ_pos _
      rw [hnil] at hpos
      exact Nat.not_lt_zero _ hpos
    · exact h R he
  · exact fun R hr => h R (List.eraseIdx_subset hr)

theorem actualNontrivial_eq_zero_iff {α : Type*} [DecidableEq α] (p q : α)
    (A : List α) (L : List (List α)) (h : ([p] ++ ([q] ++ (A ++ L.flatten))).Nodup)
    (m : actualMove A L) : actualNontrivial m = 0 ↔ actualLabel p q m = p := by
  have hl : actualLabel p q m = p ↔ m = .inl () := by
    constructor
    · intro hm
      apply (actualChoiceEquiv p q A L h).injective
      apply Subtype.ext
      simp only [actualChoiceEquiv_apply_val, actualLabel]
      exact hm
    · rintro rfl; rfl
  rw [hl]
  cases m <;> simp [actualNontrivial]

theorem join_genus_three_iff {n k j r s : ℕ} (hk : 1 ≤ k)
    (hb : 2*j + r + (k-1) + s + 1 = n) :
    k + (r+1+s) = n-5 ↔ j = 3 := by omega

theorem newLetter_eq_true_iff {α : Type*} [DecidableEq α] (p q : α)
    (A : List α) (L : List (List α)) (h : ([p] ++ ([q] ++ (A ++ L.flatten))).Nodup)
    (m : actualMove A L) : newLetter m = true ↔ actualLabel p q m = q := by
  have hl : actualLabel p q m = q ↔ m = .inr (.inl ()) := by
    constructor
    · intro hm
      apply (actualChoiceEquiv p q A L h).injective
      apply Subtype.ext
      simp only [actualChoiceEquiv_apply_val, actualLabel]
      exact hm
    · rintro rfl; rfl
  rw [hl]
  rcases m with u | (u | v) <;> simp [newLetter]

theorem wordActualChoice_hold {α : Type*} [DecidableEq α] (p q : α)
    (w A : List α) (L : List (List α)) (h : ([p] ++ ([q] ++ (A ++ L.flatten))).Nodup)
    (hw : ∀ a ∈ p :: w, a ∈ [p] ++ ([q] ++ (A ++ L.flatten)))
    (d : InLetters ([p] ++ ([q] ++ (A ++ L.flatten)))) :
    actualNontrivial (wordActualChoice (p::w) p q A L h hw d) = 0 ↔
      d.val = (p::w).getLast (List.cons_ne_nil _ _) := by
  rw [actualNontrivial_eq_zero_iff p q A L h, actualLabel_wordActualChoice,
    ← wordPerm_head_to_last p w]
  constructor
  · intro hd
    simpa using congrArg (wordPerm (p::w)) hd
  · intro hd
    simp [hd]

end A370
end

/-! ## A370Balance -/

section
namespace A370

theorem wordUsed_eq_used {n : ℕ} (w : Word n) :
    (wordUsed w.val).card = (used w).card := by
  rw [show used w = (wordUsed w.val).image Fin.val by simp [wordUsed,used,Finset.image_image,Function.comp_def],
    Finset.card_image_of_injective _ Fin.val_injective]

theorem eqadj_append {n : ℕ} (w : Word n) (k : Fin ((used w).card+1))
    (h : wordList w ≠ []) :
    equalAdj (n+1) (appendWord w k).val =
      equalAdj n w.val + if k.val = (wordList w).getLast h then 1 else 0 := by
  cases n with
  | zero => exact False.elim (h (by simp [wordList]))
  | succ n =>
    have ht : truncate (appendWord w k).val = Fin.castSucc ∘ w.val := by
      funext i
      exact appendWord_castSucc w k i
    have he {m M : ℕ} (f : Fin m → Fin M) : equalAdj m (Fin.castSucc ∘ f) = equalAdj m f := by
      induction m using Nat.twoStepInduction with
      | zero => rfl
      | one => rfl
      | more m hm hm1 =>
        rw [equalAdj,equalAdj]
        have htr : truncate (Fin.castSucc ∘ f) = Fin.castSucc ∘ truncate f := rfl
        rw [htr,hm1]
        simp
    rw [equalAdj, ht, he]
    rw [show (wordList w).getLast h = (w.val (Fin.last n)).val from List.getLast_ofFn_succ (fun i => (w.val i).val)]
    have hlast := appendWord_last w k
    have hend : ((Fin.castSucc ∘ w.val) (Fin.last n) = (appendWord w k).val (Fin.last (n+1))) ↔
        k.val = (w.val (Fin.last n)).val := by
      rw [Fin.ext_iff]
      change (w.val (Fin.last n)).val = ((appendWord w k).val (Fin.last (n+1))).val ↔ _
      rw [hlast,eq_comm]
    by_cases hz : k.val = (w.val (Fin.last n)).val
    · rw [if_pos hz, if_pos (hend.mpr hz)]
    · rw [if_neg hz, if_neg (fun hh => hz (hend.mp hh))]

namespace Tracked

private theorem hold_iff (s : Tracked) (k : Fin (s.q+1)) (h : wordList s.w ≠ []) :
    actualNontrivial (s.choice k) = 0 ↔ k.val = (wordList s.w).getLast h := by
  rw [actualNontrivial_eq_zero_iff 0 s.q s.A s.L s.alph_nd, s.local_label, Equiv.symm_apply_eq]
  obtain ⟨v,hv⟩ := s.head
  have hp := wordPerm_head_to_last 0 v
  have hget : (wordList s.w).getLast h = (0::v).getLast (List.cons_ne_nil _ _) := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast h, ← List.getLast?_eq_some_getLast]
    exact congrArg List.getLast? hv
  exact Iff.of_eq (congrArg (fun a => k.val = a) ((congrArg (fun l => wordPerm l 0) hv).trans (hp.trans hget.symm)))


private theorem nontrivial_le (s : Tracked) (k : Fin (s.q+1)) :
    actualNontrivial (s.choice k) ≤ 1 := by
  generalize s.choice k = m
  rcases m with _|_|_|_ <;> simp [actualNontrivial]

theorem step_balance (s : Tracked) (k : Fin (s.q+1)) :
    2 * s.cost k + (s.step k).L.length + (s.step k).q +
      equalAdj (s.step k).n (s.step k).w.val =
      s.L.length + s.q + equalAdj s.n s.w.val + 1 := by
  have hn : wordList s.w ≠ [] := by obtain ⟨v,hv⟩ := s.head; simp [hv]
  have hm := circleStep_balance s.q s.A s.L (s.choice k)
  change 2 * s.cost k + (s.step k).L.length + _ = _ at hm
  change 2 * s.cost k + (s.step k).L.length + (used (appendWord s.w k)).card +
      equalAdj (s.n+1) (appendWord s.w k).val = _
  rw [used_append_card, eqadj_append s.w k hn]
  have ha := s.fresh_iff k
  have hb := s.hold_iff k hn
  have hc := s.nontrivial_le k
  change (newLetter (s.choice k) = true ↔ k.val = (used s.w).card) at ha
  have hq : (used s.w).card = s.q := rfl
  have hx : (if newLetter (s.choice k) then 1 else 0) + s.q =
      (if k.val = (used s.w).card then (used s.w).card+1 else (used s.w).card) := by
    by_cases hk : k.val = (used s.w).card
    · rw [if_pos (ha.mpr hk), if_pos hk]
      omega
    · rw [if_neg (fun hn => hk (ha.mp hn)), if_neg hk]
      omega
  have hy : actualNontrivial (s.choice k) +
      (if k.val = (wordList s.w).getLast hn then 1 else 0) = 1 := by
    by_cases hl : k.val = (wordList s.w).getLast hn
    · rw [if_pos hl, hb.mpr hl]
    · rw [if_neg hl]
      have hz := fun hh => hl (hb.mp hh)
      omega
  omega

theorem run_nonempty (d : ℕ) (s : Tracked) (h : History step d s)
    (he : ∀ R ∈ s.L, R ≠ []) : ∀ R ∈ (run d s h).L, R ≠ [] := by
  induction d generalizing s with
  | zero => exact he
  | succ d ih =>
    obtain ⟨k,g⟩ := h
    exact ih (s.step k) g (circleStep_nonempty s.q s.A s.L he (s.choice k))

theorem run_balance (d : ℕ) (s : Tracked) (h : History step d s) :
    2 * historyCost step cost d s h + (run d s h).L.length + (run d s h).q +
      equalAdj (run d s h).n (run d s h).w.val =
      s.L.length + s.q + equalAdj s.n s.w.val + d := by
  induction d generalizing s with
  | zero =>
    simp [historyCost,run]
    rfl
  | succ d ih =>
    obtain ⟨k,g⟩ := h
    have ha := ih (s.step k) g
    have hb := s.step_balance k
    rw [historyCost,run]
    omega

end Tracked
end A370
end

/-! ## A370MarkOrbit -/

section
namespace A370

open Equiv

theorem chosenRing_apply {α : Type*} [DecidableEq α] (L : List (List α))
    (hL : L.flatten.Nodup) (i : Fin L.length) (a : α) (ha : a ∈ L[i.val]) :
    markCycleProd L a = L[i.val].formPerm a := by
  have hp : (L[i.val] ++ (L.eraseIdx i.val).flatten).Perm L.flatten := by
    simpa [List.flatMap] using (List.getElem_cons_eraseIdx_perm i.isLt).flatMap_right id
  have hcat := hp.nodup_iff.mpr hL
  have hr : a ∉ (L.eraseIdx i.val).flatten := fun h => hcat.disjoint ha h
  rw [markCycleProd_get_erase L hL i, Perm.mul_apply, markCycleProd_fixes _ _ hr]

theorem chosenRing_pow_apply {α : Type*} [DecidableEq α] (L : List (List α))
    (hL : L.flatten.Nodup) (i : Fin L.length) (a : α) (ha : a ∈ L[i.val]) (n : ℕ) :
    ((markCycleProd L)^n) a = (L[i.val].formPerm^n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
    apply chosenRing_apply L hL i
    simpa only [zpow_natCast] using List.form_perm_zpow_apply_mem_imp_mem L[i.val] a ha (n : ℤ)

theorem sameCycle_in_ring {α : Type*} [Finite α] [DecidableEq α] (L : List (List α))
    (hL : L.flatten.Nodup) (i : Fin L.length) {a b : α} (ha : a ∈ L[i.val])
    (h : (markCycleProd L).SameCycle a b) : b ∈ L[i.val] := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  rw [chosenRing_pow_apply L hL i a ha]
  simpa only [zpow_natCast] using List.form_perm_zpow_apply_mem_imp_mem L[i.val] a ha (n : ℤ)

theorem sameCycle_of_ring {α : Type*} [Finite α] [DecidableEq α] (L : List (List α))
    (hL : L.flatten.Nodup) (i : Fin L.length) {a b : α} (ha : a ∈ L[i.val])
    (hb : b ∈ L[i.val]) : (markCycleProd L).SameCycle a b := by
  let R := L[i.val]
  have hR : R.Nodup := (List.nodup_flatten.mp hL).1 _ (List.getElem_mem i.isLt)
  have h0 : 0 < R.length := List.length_pos_of_mem ha
  have hm : R[0] ∈ L[i.val] := List.getElem_mem h0
  have hfrom (x : α) (hx : x ∈ L[i.val]) :
      (markCycleProd L).SameCycle R[0] x := by
    obtain ⟨n, hn, hnx⟩ := List.mem_iff_getElem.mp hx
    refine ⟨(n : ℤ), ?_⟩
    rw [zpow_natCast, chosenRing_pow_apply L hL i _ hm]
    change (R.formPerm ^ n) R[0] = x
    have hn' : n < R.length := hn
    have hnx' : R[n] = x := hnx
    simpa only [Nat.zero_add, Nat.mod_eq_of_lt hn', hnx'] using
      List.formPerm_pow_apply_getElem R hR n 0 h0
  exact (hfrom a ha).symm.trans (hfrom b hb)

end A370
end

/-! ## A370MarkCard -/

section
namespace A370

open Equiv

def cycleRepresentative {α : Type*} [DecidableEq α] (L : List (List α))
    (he : ∀ i : Fin L.length, L[i.val] ≠ []) :
    Fin L.length ⊕ {x // x ∉ L.flatten} → Cycles (markCycleProd L)
  | .inl i => Quotient.mk _ (L[i.val].head (he i))
  | .inr x => Quotient.mk _ x.val

theorem cycleRepresentative_bijective {α : Type*} [Finite α] [DecidableEq α]
    (L : List (List α)) (h : L.flatten.Nodup)
    (he : ∀ i : Fin L.length, L[i.val] ≠ []) :
    Function.Bijective (cycleRepresentative L he) := by
  have hp := (List.nodup_flatten.mp h).2
  let rep (i : Fin L.length) := L[i.val].head (he i)
  have hm (i : Fin L.length) : rep i ∈ L[i.val] := List.head_mem (he i)
  have hmf (i : Fin L.length) : rep i ∈ L.flatten :=
    List.mem_flatten.mpr ⟨L[i.val],List.getElem_mem i.isLt,hm i⟩
  have hu (x : {x // x ∉ L.flatten}) {a : α}
      (hs : (markCycleProd L).SameCycle x.val a) : a = x.val := by
    obtain ⟨n, hq⟩ := hs.exists_nat_pow_eq
    rw [Perm.pow_apply_eq_self_of_apply_eq_self (markCycleProd_fixes L x.val x.property)] at hq
    exact hq.symm
  constructor
  · intro x y hxy
    rcases x with i | x <;> rcases y with j | y
    · have hsc : (markCycleProd L).SameCycle (rep i) (rep j) := Quotient.exact hxy
      have hmem := sameCycle_in_ring L h i (hm i) hsc
      congr 1
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with hij | hij | hji
      · exact False.elim ((List.pairwise_iff_getElem.mp hp _ _ i.isLt j.isLt hij) hmem (hm j))
      · exact hij
      · exact False.elim ((List.pairwise_iff_getElem.mp hp _ _ j.isLt i.isLt hji) (hm j) hmem)
    · have hs : (markCycleProd L).SameCycle (rep i) y.val := Quotient.exact hxy
      exact False.elim (y.property ((hu y hs.symm) ▸ hmf i))
    · have hs : (markCycleProd L).SameCycle x.val (rep j) := Quotient.exact hxy
      exact False.elim (x.property ((hu x hs) ▸ hmf j))
    · have hs : (markCycleProd L).SameCycle x.val y.val := Quotient.exact hxy
      exact congrArg Sum.inr (Subtype.ext (hu x hs).symm)
  · intro y
    refine Quotient.inductionOn y ?_
    intro a
    by_cases ha : a ∈ L.flatten
    · obtain ⟨R,hR,haR⟩ := List.mem_flatten.mp ha
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hR
      let j : Fin L.length := ⟨i,hi⟩
      refine ⟨.inl j, Quotient.sound ?_⟩
      exact sameCycle_of_ring L h j (hm j) haR
    · exact ⟨.inr ⟨a,ha⟩, rfl⟩

theorem c_markCycleProd {α : Type*} [Finite α] [DecidableEq α]
    (L : List (List α)) (h : L.flatten.Nodup)
    (he : ∀ i : Fin L.length, L[i.val] ≠ []) :
    c (markCycleProd L) = L.length + (Nat.card α - L.flatten.length) := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  let e := Equiv.ofBijective (cycleRepresentative L he) (cycleRepresentative_bijective L h he)
  have hcc := (Nat.card_congr e).symm
  have hc : Fintype.card {x // x ∈ L.flatten} = L.flatten.length := by
    simpa using (Fintype.card_congr (List.Nodup.getEquiv L.flatten h)).symm
  have hcomp : Nat.card {x : α // x ∉ L.flatten} = Nat.card α - L.flatten.length := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hc]
  rw [c, hcc, Nat.card_sum, Nat.card_fin, hcomp]

theorem c_representedPerm {α : Type*} [Finite α] [DecidableEq α]
    (p : α) (A : List α) (L : List (List α)) (h : ((A ++ [p]) ++ L.flatten).Nodup)
    (he : ∀ i : Fin L.length, L[i.val] ≠ []) :
    c (representedPerm p A L) =
      (L.length + 1) + (Nat.card α - ((A ++ [p]) ++ L.flatten).length) := by
  have hv (i : Fin ((A ++ [p]) :: L).length) : ((A ++ [p]) :: L)[i.val] ≠ [] := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · exact he j
  exact c_markCycleProd ((A ++ [p]) :: L) h hv

end A370
end

/-! ## A370TrackedCycle -/

section
namespace A370
open Equiv

private theorem swap_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (a b x : α) :
    f (swap a b x) = swap (f a) (f b) (f x) := by
  simp only [swap_apply_def, hf.eq_iff]
  by_cases ha : x = a <;> by_cases hb : x = b <;> by_cases hc : b = a <;> simp [ha, hb, hc]

private theorem formPerm_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (l : List α) (x : α) :
    f (l.formPerm x) = (l.map f).formPerm (f x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simp only [List.formPerm_cons_cons, List.map_cons, Perm.mul_apply]
      rw [swap_map_apply f hf, ih]
      rfl

private theorem wordPerm_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (l : List α) (x : α) :
    f (wordPerm l x) = wordPerm (l.map f) (f x) := by
  apply (l.map f).formPerm.injective
  rw [← formPerm_map_apply f hf]
  simp [wordPerm]

private theorem markCycleProd_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (L : List (List α)) (x : α) :
    f (markCycleProd L x) = markCycleProd (L.map (List.map f)) (f x) := by
  induction L generalizing x with
  | nil => rfl
  | cons R L ih =>
    simp only [markCycleProd, List.map_cons, Perm.mul_apply]
    rw [formPerm_map_apply f hf, ih]

private theorem repr_map_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (p : α) (A : List α) (L : List (List α)) (x : α) :
    f (representedPerm p A L x) =
      representedPerm (f p) (A.map f) (L.map (List.map f)) (f x) := by
  simp only [representedPerm, Perm.mul_apply]
  rw [formPerm_map_apply f hf, markCycleProd_map_apply f hf]
  simp

theorem Tracked.c_wordPerm (s : Tracked) (he : ∀ R ∈ s.L, R ≠ []) :
    c (wordPerm (List.ofFn s.w.val)) = s.L.length+1+(s.n - s.q) := by
  let f : Fin s.n → ℕ := Fin.val
  have hf : Function.Injective f := Fin.val_injective
  have h0 : 0 < s.q := (s.seen 0).mp (by simp)
  have hn : 0 < s.n := h0.trans_le (used_card_le s.w)
  let g (x : ℕ) : Fin s.n := ⟨x % s.n, Nat.mod_lt _ hn⟩
  have hg (x : ℕ) (hx : x ∈ 0 :: (s.A ++ s.L.flatten)) : f (g x) = x :=
    Nat.mod_eq_of_lt (((s.seen x).mp hx).trans_le (used_card_le s.w))
  have hg0 : f (g 0) = 0 := hg 0 (by simp)
  have hmapA : (s.A.map g).map f = s.A := by
    rw [List.map_map]
    simpa only [List.map_id, Function.comp_def, id_eq] using
      (List.map_congr_left (l := s.A) (g := id) (fun x hx => hg x (by simp [hx])))
  have hmapL : (s.L.map (List.map g)).map (List.map f) = s.L := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id s.L]
    apply List.map_congr_left
    intro R hR
    rw [Function.comp_apply, List.map_map]
    simpa only [List.map_id, Function.comp_def, id_eq] using
      (List.map_congr_left (l := R) (g := id)
        (fun x hx => hg x (by simp [List.mem_flatten.mpr ⟨R,hR,hx⟩])))
  have hword : (List.ofFn s.w.val).map f = wordList s.w := by
    simp [wordList, f, List.map_ofFn, Function.comp_def]
  have hp : wordPerm (List.ofFn s.w.val) =
      representedPerm (g 0) (s.A.map g) (s.L.map (List.map g)) := by
    apply Equiv.ext
    intro i
    apply hf
    rw [wordPerm_map_apply f hf (List.ofFn s.w.val) i, repr_map_apply f hf (g 0)
      (s.A.map g) (s.L.map (List.map g)) i, hword, hg0, hmapA, hmapL, s.repr]
  let all := (s.A ++ [0]) ++ s.L.flatten
  have hall : all.toFinset = Finset.range s.q := by
    ext x
    rw [List.mem_toFinset, Finset.mem_range, ← s.seen]
    simp only [all, List.mem_append,List.mem_cons]
    tauto
  have hlen : all.length = s.q := by
    rw [← List.toFinset_card_of_nodup s.rot_nd, hall, Finset.card_range]
  have hm : (((s.A.map g ++ [g 0]) ++ (s.L.map (List.map g)).flatten).map f) = all := by
    simp only [all, List.map_append, List.map_cons, List.map_nil, hg0, hmapA, List.map_flatten,
      hmapL]
  have hnd : ((s.A.map g ++ [g 0]) ++ (s.L.map (List.map g)).flatten).Nodup :=
    List.Nodup.of_map f (hm ▸ s.rot_nd)
  have hlen' : ((s.A.map g ++ [g 0]) ++ (s.L.map (List.map g)).flatten).length = s.q := by
    rw [← hlen, ← hm, List.length_map]
  rw [hp, c_representedPerm _ _ _ hnd, List.length_map, Nat.card_fin, hlen']
  intro i h
  rw [List.getElem_map] at h
  exact he _ (List.getElem_mem _) (List.map_eq_nil_iff.mp h)

end A370
end

/-! ## A370Combinatorial -/

section
namespace A370

theorem Tracked.genus_three (d : ℕ) (h : History Tracked.step d Tracked.init) :
    WordGenusThree (Tracked.toWord d h) ↔ historyCost Tracked.step Tracked.cost d Tracked.init h = 3 := by
  have hb := Tracked.run_balance d Tracked.init h
  have he := Tracked.run_nonempty d Tracked.init h (by simp [Tracked.init])
  let s := Tracked.run d Tracked.init h
  have hc := s.c_wordPerm he
  have hq : s.q ≤ s.n := used_card_le _
  have hn : s.n = 1+d := congrArg Sigma.fst (Tracked.run_toWord d h)
  have hi : Tracked.init.q = 1 := by
    change (used singleWord).card = 1
    have hl : 0 ∈ wordList singleWord := by simp [wordList,singleWord,List.ofFn_succ]
    have ha := (mem_wordList singleWord 0).mp hl
    have hb := used_card_le singleWord
    omega
  change 2 * historyCost Tracked.step Tracked.cost d Tracked.init h + s.L.length + s.q +
    equalAdj s.n s.w.val = 0 + Tracked.init.q + 0 + d at hb
  rw [hi] at hb
  have hs : WordGenusThree s.w ↔ historyCost Tracked.step Tracked.cost d Tracked.init h = 3 := by
    unfold WordGenusThree
    rw [wordUsed_eq_used, hc]
    change s.q + (s.L.length+1+(s.n-s.q)) + equalAdj s.n s.w.val + s.q + 6 =
      s.n+1+s.n ↔ _
    omega
  have heq := congrArg (fun w : WordState => WordGenusThree w.2) (Tracked.run_toWord d h)
  rw [← heq]
  exact hs

theorem frozenCard_markCount (d : ℕ) :
    frozenCard (1+d) = markCount d 1 [] 3 := by
  rw [frozenCard_word, ← trueCount_empty]
  calc
    _ = Nat.card {h : History Tracked.step d Tracked.init //
        historyCost Tracked.step Tracked.cost d Tracked.init h = 3} :=
      (Nat.card_congr ((Tracked.toWord d).subtypeEquiv
        (fun h => (Tracked.genus_three d h).symm))).symm
    _ = completionCount Tracked.step Tracked.cost d Tracked.init 3 :=
      history_card Tracked.step Tracked.cost d Tracked.init 3
    _ = _ := Tracked.completion_trueCount d 3

end A370
end

/-! ## A370Bin -/

section
namespace A370.Nw
open Finset

theorem slice (B a d : ℕ) :
    (∑ r ∈ range B, (B - (r+1)).choose a * r.choose d) = B.choose (a+d+1) := by
  induction a generalizing B with
  | zero =>
    induction B with
    | zero => simp
    | succ B ih =>
      simp only [Nat.choose_zero_right, one_mul, Nat.zero_add] at *
      rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.add_comm]
  | succ a ia =>
    induction B with
    | zero => simp
    | succ B ih =>
      rw [sum_range_succ]
      have e : (∑ r ∈ range B, (B+1-(r+1)).choose (a+1) * r.choose d) =
          (∑ r ∈ range B, (B-(r+1)).choose a * r.choose d) +
          ∑ r ∈ range B, (B-(r+1)).choose (a+1) * r.choose d := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro r hr
        rw [show B+1-(r+1) = B-(r+1)+1 by have := mem_range.mp hr; omega,
          Nat.choose_succ_succ, add_mul]
      rw [e, ia, ih, Nat.sub_self, Nat.choose_zero_succ, zero_mul, add_zero,
        Nat.choose_succ_succ B (a+1+d), show a+1+d = a+d+1 by omega]

theorem vand (B r a : ℕ) :
    (∑ i ∈ range (a+1), B.choose i * r.choose (a-i)) = (B+r).choose a := by
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem val_mul (r j : ℕ) :
    (r+1) * r.choose j = (j+1)*(r.choose j + r.choose (j+1)) := by
  rw [← Nat.choose_succ_succ, Nat.add_one_mul_choose_eq, Nat.mul_comm]

end A370.Nw
end

/-! ## A370Terms -/

section
namespace A370.Nw
open Finset
structure Term where
  a : ℕ
  d : List ℕ
  q : ℕ
  w : ℕ
deriving DecidableEq

abbrev Table := List Term

/-- All lengths here are offset by one; d records the Newton orders. -/
def weights : List ℕ → List ℕ → ℕ
  | [], [] => 1
  | x::X, i::I => x.choose i * weights X I
  | _, _ => 0

variable {R : Type} [CommRing R]

def ev (p : R) (b : ℕ) (L : List ℕ) (t : Term) : R :=
  (t.w * b.choose t.a * weights L t.d : R) * p ^ t.q

def E (p : R) (b : ℕ) (L : List ℕ) (T : Table) : R :=
  (T.map (ev p b L)).sum

@[simp] theorem e_nil (p : R) (b : ℕ) (L : List ℕ) :
    E p b L [] = 0 := rfl

@[simp] theorem e_cons (p : R) (b : ℕ) (L : List ℕ) (t : Term) (T : Table) :
    E p b L (t::T) = ev p b L t + E p b L T := by simp [E]

@[simp] theorem e_append (p : R) (b : ℕ) (L : List ℕ) (A B : Table) :
    E p b L (A++B) = E p b L A + E p b L B := by simp [E]

theorem e_flat {α : Type} (p : R) (b : ℕ) (L : List ℕ) (A : List α) (f : α → Table) :
    E p b L (A.flatMap f) = (A.map (fun i => E p b L (f i))).sum := by
  induction A <;> simp_all

def shift (T : Table) : Table :=
  T.filterMap (fun t => if t.a = 0 then none else some {t with a:=t.a-1})

theorem e_shift (p : R) (b : ℕ) (L : List ℕ) (T : Table) :
    E p b L (shift T) = E p (b+1) L T - E p b L T := by
  induction T with
  | nil => simp [shift]
  | cons t T ih =>
    unfold shift at *
    obtain ⟨_|a,d,q,w⟩ := t <;>
      simp [ev,ih,Nat.choose_succ_succ]
    ring

def low (T : Table) := T.filter (fun t => t.a == 0)

theorem e_low (p : R) (b : ℕ) (L : List ℕ) (T : Table) :
    E p b L (low T) = E p 0 L T := by
  induction T with
  | nil => simp [low]
  | cons t T ih =>
    unfold low at *
    obtain ⟨_|a,d,q,w⟩ := t <;> simp [ih,ev]

def mon (w q : ℕ) (T : Table) : Table :=
  T.map (fun t => {t with q := q+t.q, w:=w*t.w})

theorem e_mon (p : R) (b : ℕ) (L : List ℕ) (w q : ℕ) (T : Table) :
    E p b L (mon w q T) = w * p^q * E p b L T := by
  induction T with
  | nil => simp [mon]
  | cons t T ih =>
    unfold mon at *
    simp only [List.map_cons, e_cons, ih, ev, pow_add, Nat.cast_mul]
    ring

def born (T : Table) : Table :=
  T.filterMap (fun t =>
    match t.d with
    | [] => none
    | j::D => some {t with a:= t.a+j+1, d:=D})

theorem e_born (p : R) (b : ℕ) (L : List ℕ) (T : Table) :
    E p b L (born T) =
      ∑ r ∈ range b, E p (b-(r+1)) (r::L) T := by
  induction T with
  | nil => simp [born]
  | cons t T ih =>
    unfold born at *
    obtain ⟨a,d,q,w⟩ := t
    cases d with
    | nil => simp [ev,weights,ih]
    | cons j D =>
      simp only [List.filterMap_cons, e_cons, sum_add_distrib, ih, ev, weights]
      congr 1
      rw [← slice, Nat.cast_sum, mul_sum, sum_mul, sum_mul]
      apply sum_congr rfl
      intro r _
      push_cast
      ring

/-- Insert a new order into all slots, keeping repeated entries. -/
def slots (u : ℕ) : List ℕ → List (List ℕ)
  | [] => [[u]]
  | i::D => (u::i::D)::(slots u D).map (i::·)

def pick : List ℕ → (ℕ → List ℕ → R) → R
  | [], _ => 0
  | r::L, f => f r L + pick L (fun q A => f q (r::A))

theorem pick_zero (L : List ℕ) : pick L (fun _ _ => (0 : R)) = 0 := by
  induction L <;> simp [pick, *]

theorem pick_add (L : List ℕ) (f g : ℕ → List ℕ → R) :
    pick L (fun r A => f r A+g r A) = pick L f + pick L g := by
  induction L generalizing f g with
  | nil => simp [pick]
  | cons r L ih => simp only [pick, ih]; ac_rfl

theorem pick_mul (L : List ℕ) (a : R) (f : ℕ → List ℕ → R) :
    pick L (fun r A => a * f r A) = a * pick L f := by
  induction L generalizing f with
  | nil => simp [pick]
  | cons r L ih => simp only [pick, ih, mul_add]

theorem pick_sum (L : List ℕ) (n : ℕ) (f : ℕ → ℕ → List ℕ → R) :
    pick L (fun r A => ∑ i ∈ range n, f i r A) =
      ∑ i ∈ range n, pick L (f i) := by
  induction L generalizing f with
  | nil => simp [pick]
  | cons r L ih => simp only [pick, ih, sum_add_distrib]

theorem weights_slots (L I : List ℕ) (u : ℕ) :
    ((slots u I).map (fun d => (weights L d : R))).sum =
      pick L (fun r A => (r.choose u : R) * weights A I) := by
  induction L generalizing I with
  | nil =>
    cases I <;> simp [slots,weights,pick,Function.comp_def]
  | cons r L ih =>
    cases I with
    | nil =>
      simp [slots,weights,pick, pick_zero]
    | cons i I =>
      simp only [slots, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, weights,
        Nat.cast_mul, pick, add_right_inj]
      rw [List.sum_map_mul_left, ih, ← pick_mul]
      congr 1
      funext q A
      ring

end A370.Nw
end

/-! ## A370Join -/

section
namespace A370.Nw
open Finset
variable {R : Type} [CommRing R]

/-- Sum over a removed circle, including the multiplicity of its length. -/
def remove (L : List ℕ) (f : ℕ → List ℕ → R) : R :=
  pick L (fun r A => ((r+1 : ℕ) : R) * f r A)

def each (t : Term) (i u m : ℕ) : Table :=
  (slots u t.d).map (fun d => ⟨i,d,t.q,t.w*m⟩)

def pair (t : Term) (i h : ℕ) : Table :=
  each t i h (h+1) ++ each t i (h+1) (h+1)

def mergePart (t : Term) (a : ℕ) : Table :=
  (List.range (a+1)).flatMap (fun i => pair t i (a-i))

def mergeSingle (t : Term) : Table :=
  mergePart t t.a ++ (if t.a=0 then [] else mergePart t (t.a-1))

def joined (T : Table) : Table := T.flatMap mergeSingle

theorem e_each (p : R) (b : ℕ) (L : List ℕ) (t : Term) (i u m : ℕ) :
    E p b L (each t i u m) =
      pick L (fun r A =>
        (t.w : R) * m * b.choose i * (r.choose u * (weights A t.d : R)) * p^t.q) := by
  simp only [E, each, List.map_map, Function.comp_def, ev, Nat.cast_mul,
    List.sum_map_mul_right, List.sum_map_mul_left]
  rw [weights_slots, ← pick_mul]
  rw [mul_comm _ (p^t.q), ← pick_mul]
  congr 1
  funext r A
  ring

theorem e_pair (p : R) (b : ℕ) (L : List ℕ) (t : Term) (i h : ℕ) :
    E p b L (pair t i h) =
      remove L (fun r A =>
        (t.w : R) * (b.choose i * (r.choose h : R)) * weights A t.d * p^t.q) := by
  rw [pair, e_append, e_each, e_each, ← pick_add, remove]
  congr 1
  funext r A
  have hh := congrArg (fun v : ℕ => (v : R)) (val_mul r h)
  push_cast at hh ⊢
  linear_combination (t.w * b.choose i * (weights A t.d : R) * p^t.q) * (-hh)

theorem range_sum (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

theorem e_mergePart (p : R) (b : ℕ) (L : List ℕ) (t : Term) (a : ℕ) :
    E p b L (mergePart t a) =
      remove L (fun r A =>
        (t.w : R) * (b+r).choose a * weights A t.d * p^t.q) := by
  simp only [mergePart, e_flat, range_sum, e_pair, remove]
  rw [← pick_sum L (a+1) (fun i r A => ((r+1 : ℕ) : R) *
    ((t.w : R) * (b.choose i * (r.choose (a-i) : R)) * weights A t.d * p^t.q))]
  congr 1
  funext r A
  rw [← vand, Nat.cast_sum, mul_sum, sum_mul, sum_mul, mul_sum]
  simp [Nat.cast_mul]

theorem e_mergeSingle (p : R) (b : ℕ) (L : List ℕ) (t : Term) :
    E p b L (mergeSingle t) =
      remove L (fun r A => ev p (b+r+1) A t) := by
  obtain ⟨a,d,q,w⟩ := t
  cases a with
  | zero => simp [mergeSingle,e_mergePart,ev]
  | succ a =>
    simp only [mergeSingle, e_append, e_mergePart, Nat.succ_ne_zero, ↓reduceIte,
      Nat.succ_sub_one, remove, ← pick_add]
    congr 1
    funext r A
    simp only [ev, Nat.choose_succ_succ, Nat.cast_add]
    ring

theorem e_joined (p : R) (b : ℕ) (L : List ℕ) (T : Table) :
    E p b L (joined T) = remove L (fun r A => E p (b+r+1) A T) := by
  induction T with
  | nil => simp [joined,remove,pick_zero]
  | cons t T ih =>
    unfold joined at *
    simp only [List.flatMap_cons, e_append, e_mergeSingle, ih, e_cons, remove, mul_add, pick_add]

end A370.Nw
end

/-! ## A370Sort -/

section
namespace A370.Nw

/-- Sorting is only used to make equal terms adjacent.
Even if the bounded key should collide, the check is sound:
we test equality of all orders before combining coefficients. -/
def key (t : Term) : ℕ :=
  (t.d.foldl (fun x i => 16*x+i+1) t.a) * 32 + t.q

def mergeHead (t : Term) : Table → Table
  | [] => [t]
  | s::S => if t.q=s.q ∧ t.a=s.a ∧ t.d=s.d then
      {t with w:=t.w+s.w}::S else t::s::S

def radix : ℕ → ℕ → Table → Table
  | 0, _, T => T
  | _+1, _, [] => []
  | _+1, _, [t] => [t]
  | k+1, lo, t::s::S =>
    let m := lo + 2^k
    let P := fun i => decide (key i < m)
    radix k lo ((t::s::S).filter P) ++ radix k m ((t::s::S).filter (fun i => !P i))

theorem radix_perm (k lo : ℕ) (T : Table) : (radix k lo T).Perm T := by
  induction k generalizing lo T with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    match T with
    | [] => exact List.Perm.refl _
    | [t] => exact List.Perm.refl _
    | t::s::S =>
      rw [radix]
      exact ((ih _ _).append (ih _ _)).trans (List.filter_append_perm _ _)

def norm (T : Table) : Table :=
  (radix 21 0 T).foldr mergeHead []

variable {R : Type} [CommRing R]

theorem e_mergeHead (p : R) (b : ℕ) (L : List ℕ) (t : Term) (S : Table) :
    E p b L (mergeHead t S) = ev p b L t + E p b L S := by
  cases S with
  | nil => simp [mergeHead]
  | cons s S =>
    rw [mergeHead]
    split
    · rename_i h
      obtain ⟨h₁,h₂,h₃⟩ := h
      simp only [e_cons, ev, h₁,h₂,h₃,Nat.cast_add]
      ring
    · simp

theorem e_norm (p : R) (b : ℕ) (L : List ℕ) (T : Table) :
    E p b L (norm T) = E p b L T := by
  have h (U : Table) : E p b L (U.foldr mergeHead []) = E p b L U := by
    induction U <;> simp [e_mergeHead, *]
  rw [norm, h]
  exact ((radix_perm 21 0 T).map (ev p b L)).sum_eq

def origin : Table := [⟨0,[],0,1⟩]
def source (N M : Table) := norm (born N ++ joined M)

def initL (F : Table) := norm (low F ++ mon 2 1 (low F) ++ mon 1 2 (low F))
def initR (F A : Table) := norm (low A ++ mon 4 1 (low A) ++ mon 4 2 (low A)
  ++ mon 1 1 (low (shift F)) ++ mon 2 2 (low (shift F)))
def diffR (F A : Table) := norm (mon 1 1 A ++ shift A ++ mon 2 1 (shift A)
  ++ mon 1 1 (shift (shift F)))

def Checks (F A : Table) : Prop :=
  initL F = initR F A ∧ shift F = diffR F A

instance (F A : Table) : Decidable (Checks F A) := by unfold Checks; infer_instance

end A370.Nw
end

/-! ## A370Catalan -/

section
namespace A370
open PowerSeries
open scoped PowerSeries

theorem catalan_values :
  ∃ c p D : ℚ⟦X⟧, c = 1 + X*c^2 ∧ constantCoeff c = 1 ∧
    constantCoeff p = 0 ∧ D^2 = 1 - C (4 : ℚ)*X ∧ constantCoeff D = 1 ∧
    D*(1+2*p) = 1 ∧ X*(1+2*p)^2 = p*(1+p) ∧ c*(1+p) = 1+2*p := by
  let c : ℚ⟦X⟧ := map (Nat.castRingHom ℚ) catalanSeries
  have hc : c = 1 + X*c^2 := by
    have h := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
    simpa [c, mul_comm, add_comm] using h.symm
  have hc0 : constantCoeff c = 1 := by
    dsimp [c]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map]
    simp
  let t : ℚ⟦X⟧ := X*c
  have hct : c*(1-t) = 1 := by
    dsimp [t]
    linear_combination hc
  have ht : t*(1-t) = X := calc
    _ = X*(c*(1-t)) := by dsimp [t]; ring
    _ = _ := by rw [hct,mul_one]
  let D : ℚ⟦X⟧ := 1-2*t
  have hD0 : constantCoeff D = 1 := by simp [D,t]
  have hDE : D*D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (by rw [hD0]; exact one_ne_zero)
  let p := t*D⁻¹
  have hp0 : constantCoeff p = 0 := by simp [p,t]
  have hU : 1+2*p = D⁻¹ := by
    dsimp [p,D] at *
    linear_combination -hDE
  have hP : 1+p = (1-t)*D⁻¹ := by
    dsimp [p] at hU ⊢
    linear_combination hU
  refine ⟨c,p,D,hc,hc0,hp0,?_,hD0,?_,?_,?_⟩
  · dsimp [D]
    rw [show C (4 : ℚ) = (4 : ℚ⟦X⟧) from map_natCast C 4]
    linear_combination -4*ht
  · rw [hU,hDE]
  · rw [hU,hP,← ht]
    dsimp [p]
    ring
  · rw [hU,hP,← mul_assoc,hct,one_mul]

end A370
end

/-! ## A370Ord -/

section
namespace A370
open PowerSeries
open scoped PowerSeries

noncomputable def delN (f : ℕ → ℚ⟦X⟧) (B : ℕ) : ℚ⟦X⟧ :=
  f (B+1) - f B

theorem ordSolve (c p : ℚ⟦X⟧) (hpc : constantCoeff p = 0)
    (hc : c = 1 + X*c^2) (hX : X*(1+2*p)^2 = p*(1+p))
    (hcp : c*(1+p) = 1+2*p)
    (f A : ℕ → ℚ⟦X⟧)
    (hbase : (1+p)^2*f 0 = (1+2*p)^2*A 0 + p*(1+2*p)*delN f 0)
    (hdiff : ∀ B, delN f B = p*A B+(1+2*p)*delN A B+p*delN (delN f) B)
    (B : ℕ) : c^B * f B = c^B*A B + X*(∑ a ∈ Finset.range (B+2), c^a*f a) := by
  have hne1 : (1+p : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [hpc] at h'
  have hne2 : (1+2*p : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    simp [hpc] at h'
  have h₁ : (1+p)*(2-c)=1 := by linear_combination -hcp
  have h₂ : (1+p)*(c-1)=p := by linear_combination hcp
  have h₃ : (1+p)*c = 1+2*p := by rwa [mul_comm]
  have hH : X*c^2 = c-1 := by linear_combination -hc
  have hInit : f 0 = A 0+X*(f 0+c*f 1) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hne2)
    have he : (1+2*p)^2 * X*c = p*(1+2*p) := by
      linear_combination c*hX + p*hcp
    dsimp [delN] at hbase
    linear_combination hbase - f 0*hX - f 1*he
  have hLocal (B : ℕ) :
      c*f (B+1)-f B-(c*A (B+1)-A B)-(c-1)*f (B+2) = 0 := by
    have hh := hdiff B
    apply mul_left_cancel₀ hne1
    rw [mul_zero]
    dsimp [delN] at hh
    linear_combination hh + (f (B+1)-f B)*h₁ -
      (f (B+2)-f (B+1)-(f (B+1)-f B)+A B)*h₂ -
      (A (B+1)-A B)*h₃
  induction B with
  | zero =>
    simpa [Finset.sum_range_succ] using hInit
  | succ B ih =>
    rw [Finset.sum_range_succ, pow_succ c B, pow_add c B 2]
    linear_combination c^B*hLocal B + ih - c^B*f (B+2)*hH

end A370
end

/-! ## A370Sound -/

section
namespace A370.Nw
open PowerSeries
open scoped PowerSeries

theorem sound (c p : ℚ⟦X⟧) (hpc : constantCoeff p = 0)
    (hc : c = 1 + X*c^2) (hX : X*(1+2*p)^2 = p*(1+p)) (hcp : c*(1+p) = 1+2*p)
    (F A : Table) (h : Checks F A) (B : ℕ) (L : List ℕ) :
    c^B * E p B L F = c^B * E p B L A +
      X * ∑ a ∈ Finset.range (B+2), c^a * E p a L F := by
  apply ordSolve c p hpc hc hX hcp (fun b => E p b L F) (fun b => E p b L A)
  · have he := congrArg (E p 0 L) h.1
    simp only [initL, initR, e_norm, e_append, e_mon, e_low, e_shift] at he
    dsimp [delN]
    push_cast at he
    linear_combination he
  · intro b
    have he := congrArg (E p b L) h.2
    simp only [diffR, e_norm, e_append, e_mon, e_shift] at he
    dsimp [delN]
    push_cast at he
    linear_combination he

theorem pick_eq {R : Type} [CommRing R] (L : List ℕ) (f g : ℕ → List ℕ → R)
    (h : ∀ r A, L.length = A.length + 1 → f r A = g r A) :
    pick L f = pick L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons r L ih =>
    simp only [pick, h r L rfl]
    rw [ih (fun q A => f q (r::A)) (fun q A => g q (r::A)) (by
      intro q A hA
      apply h
      simp [hA])]

def nextBirth (T : ℕ → ℕ → Table) (j l : ℕ) : Table := T (j+1) (l+1)
def nextMerge (T : ℕ → ℕ → Table) (j l : ℕ) : Table :=
  match l with
  | 0 => []
  | l+1 => T j l

def body (T : ℕ → ℕ → Table) (j l : ℕ) : Table :=
  source (nextBirth T j l) (nextMerge T j l)

def value {R : Type} [CommRing R] (T : ℕ → ℕ → Table) (p : R)
    (j B : ℕ) (L : List ℕ) : R := E p B L (T j L.length)

theorem e_body {R : Type} [CommRing R] (T : ℕ → ℕ → Table)
    (p : R) (j B : ℕ) (L : List ℕ) :
    E p B L (body T j L.length) =
    (∑ r ∈ Finset.range B, value T p (j+1) (B-(r+1)) (r::L)) +
    remove L (fun r A => value T p j (B+r+1) A) := by
  rw [body,source,e_norm,e_append,e_born,e_joined]
  congr 1
  apply pick_eq
  intro r A hA
  rw [hA, nextMerge]
  rfl

theorem solved (c p : ℚ⟦X⟧) (hpc : constantCoeff p = 0)
    (hc : c = 1 + X*c^2) (hX : X*(1+2*p)^2 = p*(1+p)) (hcp : c*(1+p) = 1+2*p)
    (T : ℕ → ℕ → Table) (h : ∀ j < 3, ∀ l, Checks (T (j+1) l) (body T j l))
    (j : ℕ) (hj : j < 3) (B : ℕ) (L : List ℕ) :
    c^B * value T p (j+1) B L =
      c^B*((∑ r ∈ Finset.range B, value T p (j+1) (B-(r+1)) (r::L)) +
        remove L (fun r A => value T p j (B+r+1) A)) +
      X * ∑ a ∈ Finset.range (B+2), c^a * value T p (j+1) a L := by
  rw [← e_body]
  exact sound c p hpc hc hX hcp _ _ (h j hj L.length) B L

end A370.Nw
end

/-! ## A370Data -/

section
namespace A370.Nw

def unpack (l v : ℕ) : Term :=
  ⟨v/32%16, (([v/131072%16,v/8192%16,v/512%16] : List ℕ).drop (3-l)), v%32,v/2097152⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def t11 : Table := (List.map (unpack 1) [
2097152,4194305,2097664,4194817,2097185,2097697])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem check11 : Checks t11 (source [] origin) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def t10 : Table := (List.map (unpack 0) [
2097153,10485762,18874371,14680068,4194309,2097184,10485793,
20971554,20971555,10485796,2097189,2097216,12582977,20971586,
10485827,2097220,4194401,10485858,2097251,2097282])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem check10 : Checks t10 (source t11 []) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def t22 : Table := (List.map (unpack 2) [
4194304,20971521,29360130,8388611,4194816,25166337,37749250,
8389123,4195329,8389634,4202496,25174017,37756930,8396803,
4203008,29368833,46146050,8397315,4203521,8397826,4210689,
8404994,4211201,8405506,8388641,20971554,4194339,8389153,
25166370,4194851,4195362,8396833,25174050,4202531,8397345,
29368866,4203043,4203554,4210722,4211234,4194370,4194882,
4202562,4203074])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem check22 : Checks t22 (source [] t11) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def t21 : Table := (List.map (unpack 1) [
2097152,25165825,123731970,325058563,494927876,438304773,209715206,
41943047,10486272,92275201,346030594,715129347,876610052,635437573,
251658758,41943559,14681088,130024449,429917186,679478275,551552004,
234882053,41944070,6292992,79693313,291505666,406849027,203425284,
37750277,16779265,94373890,138414083,33556484,10488322,20974083,
8388640,69206049,243269666,471859235,543162404,369098789,136314918,
20971559,12583456,123732513,452985378,824181283,832569892,490734117,
157286950,20972071,4195360,73401377,322962466,547357731,390071332,
140510245,20972582,18875937,138413602,262145571,117442084,18875941,
25167906,77596707,16779300,10488355,6291520,71303233,257949762,
411041859,316670020,125829189,20971590,6292032,88080961,358613570,
583008835,404750916,142606917,20972102,16778305,119538754,222299203,
100664388,16778309,18875970,58721859,12584516,8390723,23068769,
134217826,224395363,109052004,18874469,23069281,155189858,278921827,
121635428,18874981,20972642,60818531,12584036,6293091,27263106,
71303299,16777348,27263618,79692419,16777860,8389763,10485923,
10486435])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem check21 : Checks t21 (source t22 t10) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def t20 : Table := (List.map (unpack 0) [
2097153,48234498,406847491,1893728260,5599395845,11129585670,15122563079,
13887340552,8250195977,2862612490,440401931,2097184,48234529,408944674,
1937768483,5918162980,12385779749,18209570854,18842910759,13461618728,6327107625,
1761607722,220201003,18874432,234881089,1365246018,4773118019,10957619268,
17123246149,18381537350,13377732679,6327107656,1761607753,220201034,33554528,
427819105,2283798626,6838812771,12784238692,15546187877,12329156710,6159335527,
1761607784,220201065,16777344,331350145,2053111938,6067060867,9873391748,
9401532549,5309988998,1656750215,220201096,92274849,950010018,3328180387,
5146411172,3737125029,1352663206,199229607,178258114,1048576195,1795162308,
903872709,157286598,146800867,396361956,102760677,44040452])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem check20 : Checks t20 (source t21 []) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def t33 : Table := (List.map (unpack 3) [
12582912,113246209,352321538,465567747,251658244,50331653,12583424,
138412545,478151170,641729027,301990404,50332165,25166849,138413058,
201327619,50332676,12584450,25167363,12591104,138420225,478158850,
641736707,301998084,50339845,12591616,163586561,620765698,851452419,
352330244,50340357,25175041,155198466,234890243,50340868,12592642,
25175555,25182209,138428418,201342979,50348036,25182721,155206146,
234897923,50348548,16794626,33571843,12607490,25190403,12608002,
25190915,12713984,138543105,478281730,641859587,302120964,50462725,
12714496,163709441,620888578,851575299,352453124,50463237,25297921,
155321346,235013123,50463748,12715522,25298435,12722176,163717121,
620896258,851582979,352460804,50470917,12722688,188883457,780280322,
1094853123,402792964,50471429,25306113,172106754,268575747,50471940,
12723714,25306627,25313281,155336706,235028483,50479108,25313793,
172114434,268583427,50479620,16925698,33702915,12738562,25321475,
12739074,25321987,25427969,138674178,201588739,50593796,25428481,
155451906,235143683,50594308,17040386,33817603,25436161,155459586,
235151363,50601988,25436673,172237314,268706307,50602500,17048578,
33825795,17055746,33832963,17056258,33833475,12976130,25559043,
12976642,25559555,12984322,25567235,12984834,25567747,37748769,
213909538,352321571,163577892,25165861,37749281,255853090,461373987,
188744228,25166373,41944098,121635875,25166884,12584483,37756961,
255860770,461381667,188751908,25174053,37757473,297804322,587211299,
213918244,25174565,41952290,138421283,25175076,12592675,41959458,
121651235,25182244,41959970,138428963,25182756,16794659,12607523,
12608035,37879841,255983650,461504547,188874788,25296933,37880353,
297927202,587334179,214041124,25297445,42075170,138544163,25297956,
12715555,37888033,297934882,587341859,214048804,25305125,37888545,
339878434,729948707,239215140,25305637,42083362,155329571,25306148,
12723747,42090530,138559523,25313316,42091042,155337251,25313828,
16925731,12738595,12739107,42205218,121896995,25428004,42205730,
138674723,25428516,17040419,42213410,138682403,25436196,42213922,
155460131,25436708,17048611,17055779,17056291,12976163,12976675,
12984355,12984867,37748802,100663363,25165892,37749314,117441091,
25166404,16778307,37756994,117448771,25174084,37757506,134226499,
25174596,16786499,16793667,16794179,37879874,117571651,25296964,
37880386,134349379,25297476,16909379,37888066,134357059,25305156,
37888578,151134787,25305668,16917571,16924739,16925251,17039427,
17039939,17047619,17048131,12583011,12583523,12591203,12591715,
12714083,12714595,12722275,12722787])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem check33 : Checks t33 (source [] t22) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def t32 : Table := (List.map (unpack 2) [
20971520,272629761,1614807042,5620367363,12519997444,18392023045,17762877446,
10863247367,3816816648,587202569,62915072,775946753,4173332994,12876513795,
25144852996,32233226757,27116175878,14428406279,4404019720,587203081,67109888,
918553601,4873782274,13446939651,21483226116,20799554565,12247368710,4068475911,
587203592,25167360,524289537,3288335874,9202304515,12817794564,9080669701,
3313501702,503318023,109053953,1119881218,3745515523,4987029508,2415921157,
419432454,146803202,796920323,1153436164,293603845,62917635,125832196,
62922752,775954433,4173340674,12876521475,25144860676,32233234437,27116183558,
14428413959,4404027400,587210761,121643520,1598038529,8610914818,25350382083,
45520790020,52433003013,39237722630,18496889351,4991230472,587211273,83895296,
1325409281,7558145026,21193827331,32606528516,29007815685,15393104902,4571800583,
587211784,25175552,612378113,4227868162,12402566659,17129547268,11198801413,
3690997254,503326215,109062145,1254107138,4479526915,6052390916,2684364805,
419440646,146811394,859843075,1279273476,293612037,62925827,125840388,
67125248,918568961,4873797634,13446955011,21483241476,20799569925,12247384070,
4068491271,587218952,83902976,1325416961,7558152706,21193835011,32606536196,
29007823365,15393112582,4571808263,587219464,16794624,494945281,3602924546,
10842293251,15288255492,10284450821,3523232774,503333895,88098305,1052788226,
3816834563,5205149188,2344633861,377505286,134236162,784353283,1166034948,
268453893,62933507,125848068,25190400,524312577,3288358914,9202327555,
12817817604,9080692741,3313524742,503341063,25190912,612393473,4227883522,
12402582019,17129562628,11198816773,3691012614,503341575,88105985,1052795906,
3816842243,5205156868,2344641541,377512966,113272322,666920451,994076164,
226518533,50358275,100689924,109084673,1119911938,3745546243,4987060228,
2415951877,419463174,109085185,1254130178,4479549955,6052413956,2684387845,
419463686,134251522,784368643,1166050308,268469253,50365955,100697604,
146841602,796958723,1153474564,293642245,146842114,859873795,1279304196,
293642757,62956547,125871108,62963715,125878276,62964227,125878788,
41943072,524288033,2789212194,8409579555,15938355236,19734200357,15959326758,
8115978279,2348810280,293601321,58720800,884998689,5087691298,15346958883,
27506246180,31083987493,22586327590,10255073831,2642412072,293601833,16778272,
473957409,3468690466,11051992099,17960010788,16018048037,8325694502,2390754343,
293602344,113247777,1413482018,5540677155,8833205796,5892998693,1908409894,
251659815,243271714,1635780643,3007318052,1371539493,209717286,209717795,
629148196,146803237,62917668,58728480,885006369,5087698978,15346966563,
27506253860,31083995173,22586335270,10255081511,2642419752,293609513,75506208,
1329603105,8308924962,25639789091,44459631140,46560977445,30807171622,12645835303,
2936021544,293610025,16786464,557851681,4580189218,15539905571,25321022500,
21177050149,10108281894,2642420775,293610536,113255969,1602233890,6857696803,
11312047652,7059023397,2097161766,251668007,243279906,1820338211,3573557284,
1505765413,209725478,209725987,692070948,146811429,62925860,16793632,
473972769,3468705826,11052007459,17960026148,16018063397,8325709862,2390769703,
293617704,16794144,557859361,4580196898,15539913251,25321030180,21177057829,
10108289574,2642428455,293618216,83903521,1300251682,5771379747,9751774244,
6304056357,1971340326,251675687,188761634,1468024355,2944419364,1279280677,
188761638,184567843,616581156,134236197,62933540,113270817,1413505058,
5540700195,8833228836,5893021733,1908432934,251682855,113271329,1602249250,
6857712163,11312063012,7059038757,2097177126,251683367,188769314,1468032035,
2944427044,1279288357,188769318,151021091,515925540,113272357,50358308,
243302434,1635811363,3007348772,1371570213,209748006,243302946,1820361251,
3573580324,1505788453,209748518,184583203,616596516,134251557,50365988,
209756195,629186596,146841637,209756707,692101668,146842149,62956580,
62963748,62964260,25165888,457179201,2734686274,7910457411,12675186756,
11949572165,6752829510,2139095111,293601352,25166400,562037313,3825205826,
11748246083,18647876164,16349397573,8388608582,2390753863,293601864,104858689,
1291846722,5033165891,8036287556,5456790597,1824523334,251659335,201328194,
1379927619,2566915652,1191183941,188745286,184551491,566233156,134219845,
62917188,25174080,562044993,3825213506,11748253763,18647883844,16349405253,
8388616262,2390761543,293609544,25174592,666903105,5083505218,16592675395,
26365403716,21655200325,10192167494,2642420295,293610056,104866881,1459627074,
6178219075,10158613572,6463431749,1992303686,251667527,201336386,1518347843,
2994742852,1291855429,188753478,184559683,616572996,134228037,62925380,
104874049,1291862082,5033181251,8036302916,5456805957,1824538694,251674695,
104874561,1459634754,6178226755,10158621252,6463439429,1992311366,251675207,
167789634,1283474499,2537571396,1107313733,167789638,138430019,465585732,
100681285,50350148,201351234,1379950659,2566938692,1191206981,188768326,
201351746,1518363203,2994758212,1291870789,188768838,138437699,465593412,
100688965,37774916,184582211,566263876,134250565,184582723,616596036,
134251077,50365508,62955588,62956100,134217825,1337983074,4596957283,
6979321956,4940890213,1740636262,251658343,134218337,1560281698,5897192035,
9189720676,6039798373,1929380454,251658855,222299234,1463813219,2650801252,
1212154981,188744806,163579491,490735204,113247845,50333796,134226017,
1560289378,5897199715,9189728356,6039806053,1929388134,251666535,134226529,
1782588002,7348429411,11802780260,7239377509,2118132326,251667047,222307426,
1614816355,3091211364,1312826469,188752998,163587683,528492132,113256037,
50341988,222314594,1463828579,2650816612,1212170341,188760166,222315106,
1614824035,3091219044,1312834149,188760678,151012451,478168164,100680805,
37766756,163602531,490758244,113270885,163603043,528507492,113271397,
37774436,50364516,50365028,255852674,1488978051,2529165444,1249902725,
209715334,255853186,1686110851,3057648260,1384120965,209715846,197133443,
578815108,134218885,50333316,255860866,1686118531,3057655940,1384128645,
209723526,255861378,1883251331,3636470404,1518346885,209724038,197141635,
629154948,134227077,50341508,197148803,578830468,134234245,197149315,
629162628,134234757,50349188,50356356,50356868,209715363,566231204,
146800805,209715875,629146276,146801317,62915748,209723555,629153956,
146808997,209724067,692069028,146809509,62923940,62931108,62931620,
62914756,62915268,62922948,62923460])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem check32 : Checks t32 (source t33 t21) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def t31 : Table := (List.map (unpack 1) [
2097152,96468993,1354760194,10238296067,49654267908,167147208709,406012821510,
724347912199,951840669704,911411773449,618720657418,282165510155,77510737932,9688842253,
44040704,893387265,8334082562,47391441411,183192519172,507850523141,1037716947462,
1580908675591,1793977221640,1496353604105,890977124874,358355042827,87199580684,9688842765,
199230464,3275752449,25023218690,116633109507,367548957700,822251357189,1336473027590,
1588923991047,1371191378952,837864653833,344262181898,85437973515,9688843276,358614528,
5985273345,43402659330,182869558787,501271758340,943257028101,1247478285830,1162413606407,
749431948808,318983112201,80813753866,9248441867,285214720,5792335873,45071992834,
187107903491,471544629252,767631034373,830029694982,596365019143,274913560584,73840723977,
8808040458,83888640,2839546369,27590134274,124587608579,307828361732,445755951621,
389380311558,205258754567,60702067208,7780436489,553651201,9124711426,51732548611,
136648330244,182699691013,124447099910,43201334279,6165629960,1247809026,12037656067,
38975573508,51086626309,24735911430,4257222151,1174409219,6268391428,9013563397,
2348814342,396366340,792728069,41943072,799014945,7071596578,38323355683,
141436125220,374561832997,731134296102,1063713243175,1152179503144,916696596521,520158707754,
199105708075,46022000684,4844421165,188744224,3139437089,24419238434,116819755555,
381664887332,896492634661,1554702664230,2013467247143,1946194805288,1385959522857,706272559658,
243586302507,50866422316,4844421677,322962464,5618271265,42261808162,185325323299,
533366572068,1068463293477,1534779720742,1598642193447,1202179802152,638333223977,227731833898,
49104815147,4844422188,243271200,5416945185,45088769570,199363659299,538882082340,
956190164517,1156419946022,966447334951,552264009256,206944863785,46022002218,4624221739,
67110944,2684356641,29003614242,143243872291,388539353124,631033038885,644029089830,
422930548775,175001045032,41764784169,4404021290,545262113,10452208162,66853014051,
198814206500,307568314917,260514515494,127076928039,33984350760,3890219561,1623198754,
18419289123,69524786212,109754453029,73878473766,23834135591,3082816552,2275413539,
15032389156,27789364773,13358861862,2128612903,1526730788,4624224293,1174409254,
396366373,157286464,2520776769,18756927554,85033222211,260057333828,562993037381,
882582224966,1008440705095,833460633672,486247759945,190297669706,44920995915,4844421196,
333447744,5788140097,43511710274,190771626563,548839359044,1098408526405,1574965346886,
1635971498567,1225653224008,647816544841,229933843018,49325015627,4844421708,251659328,
5481956417,45076186178,197392335939,528624911428,929204012101,1113564644422,923235517511,
524445287496,195920135241,43599791178,4404020299,75499072,2759853633,28944893506,
140551128643,376115824196,602782303813,606620091974,392811251271,160438421064,37874566729,
3963618890,545261633,10122954818,63745034307,187579762756,287574067269,241401071686,
116735871047,30974937160,3523217481,1499466306,16861104707,63260592708,99405007429,
66720893510,21516782151,2789214792,2013269059,13289655364,24524098629,11785997382,
1887439943,1335889476,4051701317,1027608134,352325701,201326688,3663724641,
27523022946,117104967779,319310266468,591621259365,764432875622,691372294247,430096515176,
175676325993,42498785386,4624220267,268436064,5777654369,47362081378,207701934691,
558654030436,987907490405,1191295582822,992401687143,564771422824,210468078185,46462403178,
4624220779,67109984,2667578465,28546434146,139808736355,376044520548,604923495525,
610516599910,396024087655,161759626344,38094767209,3963618410,553649761,10276046434,
64554534499,189263775332,288370984549,239555577446,114162665063,29727131240,3303016041,
1568671842,17387489379,64579700836,100464068709,66408417382,20961036391,2642413672,
2044725859,13287557732,24215816805,11450452582,1793067623,1270877284,3793751141,
943721574,308285029,83886208,2487222401,22817013890,102869500035,269370785924,
443008680069,474856030342,333952581767,149310931080,38608568457,4404019338,83886720,
3015705217,31331451522,151565369987,405857632900,653373997701,662345613958,432338371207,
177790255752,42131784329,4404019850,528483457,10030679170,63619204227,187844002948,
288631030917,242709693574,117448901767,31121736840,3523216521,1516242562,17020487299,
63688410756,99572778629,66041415302,20908607111,2642413192,2097154179,13683918980,
25019025541,11827939462,1845495943,1352665732,4039117445,1006635654,327158917,
637534369,9995026594,56346280099,156309127332,238588788901,210472272038,109439877287,
31488737448,3890217129,637534881,11525948066,71508689571,208654041764,318616109733,
267284120230,129257964199,34277950120,3890217641,1530922146,17144218787,64047023268,
100317267109,67192751270,21611152551,2789213352,1981810339,13035898532,23964157605,
11387537062,1793066663,1333790884,4020242597,1006635174,346032805,1801453762,
17632854211,60433629380,91750400197,64451772614,22187868359,3082813640,1801454274,
19730006723,72806826692,113162322629,75377935046,24075305671,3082814152,2097153219,
13625197764,24859641029,11869881542,1887438023,1252001476,3774875333,943720134,
327157957,2422210787,14239662308,24589107429,12478054630,2128609511,2422211299,
15619588836,28376564453,13505659622,2128610023,1379927268,4095739109,1027605734,
308283109,1570767108,4315939077,1174405382,1570767620,4668261125,1174405894,
352322821,396362021,396362533])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem check31 : Checks t31 (source t32 t20) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
def t30 : Table := (List.map (unpack 0) [
2097153,186646530,3957325827,42981130244,297348890629,1443807363078,5178377895943,
14118511706120,29720353701897,48612094509066,61694153850891,60186741964812,44283130281997,23767698898958,
8779059953679,1994286694416,209924915217,2097184,186646561,3959423010,43163582499,
300941312036,1479603650597,5404134211622,15110806437927,32914142134312,56343029350441,75952637870122,
80281868435499,65787031191596,40946639044653,18704309944366,5911485612079,1154587033648,104962457649,
85983296,2411724865,30215766082,230810452035,1213147906116,4663826972741,13574432882758,
30513605640263,53527936237640,73511093665865,78762261610570,65145189433419,40781928726604,18684932259917,
5911485612110,1154587033679,104962457680,545259616,11328815201,112929538146,706851373155,
3082503061604,9873609719909,23925268414566,44568187764839,64253889347688,71613613604969,61146736361578,
39251620135019,18326445097068,5872730243181,1154587033710,104962457711,1216348288,25165824129,
236560842882,1350544916611,5248701694084,14705624088709,30640988749958,48236756729991,57655691313288,
52072709881993,34984874213514,16955694121099,5603864871052,1130364928141,104962457742,1132462240,
28814868641,292875665570,1675284709539,6189026902180,15834095288485,29131286773926,39260698706087,
38926330888360,28132205658281,14440602796202,4995625779371,1045587558572,100118036653,377487552,
16492003521,213318107330,1357008339139,5113213092036,12495488024773,20794308559046,24147421823175,
19667651395784,11058932613321,4102402605258,905980149963,90429194444,3741319393,84666220770,
695876976867,2930564399332,7234088075493,11175725105382,11170463351015,7287330570472,3016811872489,
723213353194,76776734955,14151581954,205931938051,1119707201796,3028482523397,4496300179718,
3819050107143,1892832772360,515417047305,60041462026,26893877539,258648047908,881552523557,
1333725757734,927146705191,312024760616,41911583017,27525120324,162508308805,283430093126,
145804493127,24882708808,14533263717,40485519718,11418992999,3114271110])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 18000000 in
theorem check30 : Checks t30 (source t31 []) := by decide +kernel

end A370.Nw
end

/-! ## A370Recover -/

section
namespace A370
open PowerSeries
open scoped PowerSeries

private def lengths (L : List ℕ) : ℕ := (L.map Nat.succ).sum

noncomputable def markSeries (c : ℚ⟦X⟧) (U : ℕ → ℕ → List ℕ → ℚ⟦X⟧)
    (j B : ℕ) (L : List ℕ) : ℚ⟦X⟧ :=
  X^(2*j-L.length) * c^(B+2+lengths L) * U j B L

private theorem pick_congr_sizes {R : Type} [CommRing R] (L : List ℕ)
    (f g : ℕ → List ℕ → R)
    (h : ∀ r A, A.length+1=L.length → lengths A+(r+1)=lengths L → f r A=g r A) :
    Nw.pick L f = Nw.pick L g := by
  induction L generalizing f g with
  | nil => rfl
  | cons r L ih =>
    rw [Nw.pick, Nw.pick, h r L (by simp) (by simp [lengths]; omega)]
    congr 1
    apply ih
    intro q A ha hs
    apply h
    · simp at *; omega
    · simp [lengths] at *; omega

private theorem remove_mul (L : List ℕ) (a : ℚ⟦X⟧)
    (f : ℕ → List ℕ → ℚ⟦X⟧) :
    a * Nw.remove L f = Nw.remove L (fun r A => a*f r A) := by
  unfold Nw.remove
  rw [← Nw.pick_mul]
  congr 1
  funext r A
  ring

private theorem coeff_remove (L : List ℕ) (f : ℕ → List ℕ → ℚ⟦X⟧)
    (g : ℕ → List ℕ → ℕ) (d : ℕ)
    (h : ∀ r A, coeff d (f r A) = (g (r+1) (A.map Nat.succ) : ℚ)) :
    coeff d (Nw.remove L f) = (chooseJoin (L.map Nat.succ) g : ℚ) := by
  induction L generalizing f g with
  | nil => simp [Nw.remove,Nw.pick,chooseJoin]
  | cons r L ih =>
    change coeff d ((((r+1 : ℕ) : ℚ⟦X⟧)*f r L) +
       Nw.remove L (fun q A => f q (r::A))) =
      ((r+1)*g (r+1) (L.map Nat.succ) +
       chooseJoin (L.map Nat.succ) (fun q A => g q ((r+1)::A)) : ℕ)
    have hconst (k : ℕ) : (k : ℚ⟦X⟧) = C (k : ℚ) := (map_natCast C k).symm
    rw [map_add, hconst, coeff_C_mul, h]
    push_cast
    congr 1
    exact ih _ _ (fun q A => h q (r::A))

private theorem sum_reflected {R : Type} [AddCommMonoid R] (f : ℕ → R) (B : ℕ) :
    (∑ a ∈ Finset.range (B+2), f a) =
      f B + f (B+1) + ∑ r ∈ Finset.range B, f (B-(r+1)) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hh := Finset.sum_range_reflect f B
  simp only [Nat.sub_sub, Nat.add_comm 1] at hh
  rw [hh]
  ac_rfl

private theorem c_pow_sum (c : ℚ⟦X⟧) (hc : c=1+X*c^2) (n : ℕ) :
    c^n = 1 + X * ∑ a ∈ Finset.range n, c^(a+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ c n, pow_add c n 2]
    linear_combination c^n*hc + ih

variable (c : ℚ⟦X⟧) (hc : c=1+X*c^2)
variable (U : ℕ → ℕ → List ℕ → ℚ⟦X⟧)
variable (hbase : ∀ B L, U 0 B L = if L=[] then 1 else 0)
variable (hstep : ∀ j < 3, ∀ B L,
    c^B*U (j+1) B L =
      c^B*((∑ r ∈ Finset.range B, U (j+1) (B-(r+1)) (r::L)) +
        Nw.remove L (fun r A => U j (B+r+1) A)) +
      X*(∑ a ∈ Finset.range (B+2), c^a*U (j+1) a L))
variable (hzero : ∀ j ≤ 3, ∀ B L, j<L.length → U j B L=0)

include hc hbase in
private theorem mark_zero_step (B : ℕ) (L : List ℕ) :
    markSeries c U 0 B L = (if L=[] then 1 else 0) + X *
      ((∑ a ∈ Finset.range (B+2), markSeries c U 0 a L) +
       ∑ r ∈ Finset.range B, markSeries c U 0 (B-(r+1)) (r::L)) := by
  cases L with
  | nil =>
    simp only [markSeries,hbase,List.map_nil,List.sum_nil,lengths,List.length_nil,Nat.mul_zero,
      Nat.sub_zero,pow_zero,one_mul,mul_one,if_pos rfl,List.cons_ne_nil,if_false,mul_zero,
      Finset.sum_const_zero,add_zero]
    simpa using c_pow_sum c hc (B+2)
  | cons r L => simp [markSeries,hbase]

include hstep hzero in
private theorem mark_succ_step (j B : ℕ) (L : List ℕ) (hj : j<3) :
    markSeries c U (j+1) B L = X *
      ((∑ a ∈ Finset.range (B+2), markSeries c U (j+1) a L) +
       (∑ r ∈ Finset.range B, markSeries c U (j+1) (B-(r+1)) (r::L)) +
       Nw.remove L (fun r A => markSeries c U j (B+r+1) A)) := by
  by_cases hL : L.length ≤ j+1
  · let e := 2*(j+1)-L.length
    let v : ℚ⟦X⟧ := X^e*c^(2+lengths L)
    have hf (a : ℕ) : markSeries c U (j+1) a L = v*(c^a*U (j+1) a L) := by
      simp only [markSeries,v,e,← pow_add,← mul_assoc]
      rw [show a+2+lengths L = 2+lengths L+a by omega]
      ring
    have hBirth : X*(∑ r ∈ Finset.range B,
        markSeries c U (j+1) (B-(r+1)) (r::L)) =
          v*(c^B*(∑ r ∈ Finset.range B, U (j+1) (B-(r+1)) (r::L))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' := Finset.mem_range.mp hr
      unfold markSeries v e
      simp only [List.length_cons, lengths, List.map_cons, List.sum_cons, Nat.succ_eq_add_one]
      rw [show 2*(j+1)-L.length = (2*(j+1)-(L.length+1))+1 by omega,
        show B-(r+1)+2+(r+1+(L.map Nat.succ).sum) =
          2+(L.map Nat.succ).sum+B by omega, pow_add c (2+(L.map Nat.succ).sum) B,
        pow_succ]
      ring
    have hMerge : X * Nw.remove L (fun r A => markSeries c U j (B+r+1) A) =
        v*(c^B*Nw.remove L (fun r A => U j (B+r+1) A)) := by
      rw [remove_mul, ← mul_assoc,remove_mul]
      unfold Nw.remove
      apply pick_congr_sizes
      intro r A hlen hs
      dsimp [markSeries,v,e]
      rw [show 2*(j+1)-L.length = (2*j-A.length)+1 by omega,
        show B+r+1+2+lengths A = 2+lengths L+B by omega,
        pow_add c (2+lengths L) B, pow_succ]
      ring
    rw [hf, mul_add, mul_add,hBirth,hMerge]
    simp only [hf,← Finset.mul_sum]
    linear_combination v * hstep j hj B L
  · have hh : j+1<L.length := by omega
    have hmain (a : ℕ) : markSeries c U (j+1) a L = 0 := by
      simp [markSeries,hzero (j+1) (by omega) a L hh]
    have hborn (r : ℕ) : markSeries c U (j+1) (B-(r+1)) (r::L) = 0 := by
      simp [markSeries,hzero (j+1) (by omega) (B-(r+1)) (r::L) (by simp; omega)]
    have hjoin : Nw.remove L (fun r A => markSeries c U j (B+r+1) A) = 0 := by
      unfold Nw.remove
      rw [← Nw.pick_zero L]
      apply pick_congr_sizes
      intro r A hh' _
      simp [markSeries,hzero j (by omega) (B+r+1) A (by omega)]
    simp [hmain,hborn,hjoin]

include hc hbase hstep hzero in
theorem markCoeff (d B j : ℕ) (L : List ℕ) (hj : j≤3) :
    (markCount d (B+1) (L.map Nat.succ) j : ℚ) = coeff d (markSeries c U j B L) := by
  induction d generalizing B L j with
  | zero =>
    cases j with
    | zero =>
      rw [mark_zero_step c hc U hbase]
      simp [markCount]
    | succ j =>
      rw [mark_succ_step c U hstep hzero j B L (by omega)]
      simp [markCount]
  | succ d ih =>
    have hnat (r : ℕ) (hr : r ∈ Finset.range B) : B+1-(r+1) = (B-(r+1))+1 := by
      have hh := Finset.mem_range.mp hr
      omega
    have hsum₁ : (∑ r ∈ Finset.range B,
          (markCount d (B+1-(r+1)) (L.map Nat.succ) j : ℚ)) =
        ∑ r ∈ Finset.range B, coeff d (markSeries c U j (B-(r+1)) L) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hnat r hr, ih _ _ _ hj]
    have hsum₂ : (∑ r ∈ Finset.range B,
          (markCount d (B+1-(r+1)) ((r+1)::L.map Nat.succ) j : ℚ)) =
        ∑ r ∈ Finset.range B, coeff d (markSeries c U j (B-(r+1)) (r::L)) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hnat r hr]
      exact ih (B-(r+1)) j (r::L) hj
    simp only [markCount,Nat.add_sub_cancel, Nat.cast_add,Nat.cast_sum,
      Finset.sum_add_distrib,hsum₁,hsum₂,ih _ _ _ hj]
    cases j with
    | zero =>
      conv_rhs => rw [mark_zero_step c hc U hbase]
      simp only [map_add, coeff_succ_X_mul, map_sum, sum_reflected, Nat.cast_zero, add_zero]
      have h0 : coeff (d+1) (if L=[] then (1 : ℚ⟦X⟧) else 0) = 0 := by
        split_ifs <;> simp [coeff_one]
      rw [h0,zero_add]
      ac_rfl
    | succ j =>
      conv_rhs => rw [mark_succ_step c U hstep hzero j B L (by omega)]
      simp only [coeff_succ_X_mul,map_add,map_sum,sum_reflected]
      have hrem := coeff_remove L (fun r A => markSeries c U j (B+r+1) A)
        (fun q A => markCount d (B+1+q) A j) d (by
          intro r A
          rw [show B+1+(r+1) = (B+r+1)+1 by omega]
          exact (ih (B+r+1) j A (by omega)).symm)
      rw [hrem]
      ac_rfl

include hc hbase hstep hzero in
theorem markCoeff_genus3 (d : ℕ) :
    (markCount d 1 [] 3 : ℚ) = coeff d (X^6*c^2*U 3 0 []) := by
  simpa [markSeries,lengths] using markCoeff c hc U hbase hstep hzero d 0 3 [] (by omega)

end A370
end

/-! ## A370Tail -/

section
namespace A370
open PowerSeries
open scoped PowerSeries

private theorem inverse_pow_ode (D : ℚ⟦X⟧)
    (hD : D ^ 2 = 1 - C (4 : ℚ) * X) (h₀ : constantCoeff D = 1) :
    (1 - C (4 : ℚ) * X) * d⁄dX ℚ (D⁻¹ ^ 17) = C (34 : ℚ) * D⁻¹ ^ 17 := by
  have hI : D * D⁻¹ = 1 := PowerSeries.mul_inv_cancel D (by rw [h₀]; exact one_ne_zero)
  have hdiff := congrArg (d⁄dX ℚ) hD
  rw [derivative_pow, map_sub, derivative_one, Derivation.leibniz, derivative_X,
    derivative_C] at hdiff
  have hder : D * d⁄dX ℚ D = -C (2 : ℚ) := by
    simp [pow_one, smul_eq_mul] at hdiff
    have h2 : (2 : ℚ⟦X⟧) * C 2 = C (4 : ℚ) := by
      rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) by exact (map_natCast C 2).symm, ← map_mul]
      norm_num
    have hm : (2 : ℚ⟦X⟧) * (D * d⁄dX ℚ D) = 2 * (-C (2 : ℚ)) := by
      rw [mul_neg, h2]
      linear_combination hdiff
    have hne : (2 : ℚ⟦X⟧) ≠ 0 := by
      intro hh
      have hc := congrArg (constantCoeff (R := ℚ)) hh
      rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) by exact (map_natCast C 2).symm, constantCoeff_C] at hc
      norm_num at hc
    exact mul_left_cancel₀ hne hm
  rw [← hD, derivative_pow, derivative_inv']
  calc
    _ = -((17 : ℕ) : ℚ⟦X⟧) * (D * D⁻¹) * (D * d⁄dX ℚ D) * D⁻¹ ^ 17 := by ring
    _ = _ := by
      rw [hI, hder]
      have : C (34 : ℚ) = (17 : ℚ⟦X⟧) * C (2 : ℚ) := by
        rw [show (17 : ℚ⟦X⟧) = C (17 : ℚ) by exact (map_natCast C 17).symm, ← map_mul]
        norm_num
      rw [this]
      push_cast
      ring

theorem inversePow_rec (D : ℚ⟦X⟧) (hD : D ^ 2 = 1 - C (4 : ℚ) * X)
    (h₀ : constantCoeff D = 1) (k : ℕ) :
    (k + 1 : ℚ) * coeff (k+1) (D⁻¹ ^ 17) =
      (4 * k + 34 : ℚ) * coeff k (D⁻¹ ^ 17) := by
  have h := congrArg (coeff k) (inverse_pow_ode D hD h₀)
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_C_mul, coeff_derivative,
    ← pow_one (X : ℚ⟦X⟧), coeff_X_pow_mul'] at h
  cases k with
  | zero => norm_num at h ⊢; linarith
  | succ k =>
    rw [if_pos (by omega), Nat.succ_sub_one, coeff_derivative] at h
    push_cast at h ⊢
    linarith

end A370
end

/-! ## A370TailArithmetic -/

section
namespace A370

def baseCoeff (k : ℕ) : ℚ :=
  ((8 : ℕ).factorial : ℚ) / ((16 : ℕ).factorial : ℚ) *
    ((2*k+16).factorial : ℚ) / (((k+8).factorial : ℚ) * (k.factorial : ℚ))

theorem baseCoeff_zero : baseCoeff 0 = 1 := by norm_num [baseCoeff, Nat.factorial]

theorem baseCoeff_rec (k : ℕ) :
    (k + 1 : ℚ) * baseCoeff (k+1) = (4*k+34) * baseCoeff k := by
  unfold baseCoeff
  rw [show 2*(k+1)+16 = (2*k+16+1)+1 by omega,
      show k+1+8 = k+8+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hi (i : ℕ) : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hk : (k : ℚ)+1 ≠ 0 := by positivity
  have hk' : (k : ℚ)+8+1 ≠ 0 := by positivity
  field_simp [hi, hk, hk']
  <;> ring

def shiftCoeff (k j : ℕ) : ℚ := if j ≤ k then baseCoeff (k-j) else 0

theorem shiftCoeff_rec (k j : ℕ) (hj : j ≤ 5) :
    (4 * ((k : ℚ) - j) + 30) * shiftCoeff k (j+1) =
      ((k : ℚ) - j) * shiftCoeff k j := by
  by_cases h : j+1 ≤ k
  · rw [shiftCoeff, if_pos h, shiftCoeff, if_pos (by omega : j ≤ k)]
    have he := baseCoeff_rec (k-(j+1))
    have hi : (k - (j+1) : ℕ) + 1 = k-j := by omega
    rw [show k-j = k-(j+1)+1 by omega]
    push_cast [Nat.cast_sub h] at he
    linear_combination -he
  · rw [shiftCoeff, if_neg h, shiftCoeff]
    split_ifs with h'
    · have he : k=j := by omega
      simp [he]
    · ring

def weights (k : ℕ) : ℚ := shiftCoeff k 0 + 60 * shiftCoeff k 1 -
  66 * shiftCoeff k 2 - 130 * shiftCoeff k 3 + 1065 * shiftCoeff k 4 -
  2262 * shiftCoeff k 5 + 1738 * shiftCoeff k 6

def genusThreeFormula (n : ℕ) : ℚ :=
  (1 / (2 ^ 13 * 3 ^ 4 * 5 * 7)) *
    ((35 * (n : ℚ) ^ 6 - 819 * n ^ 5 + 7589 * n ^ 4 - 36009 * n ^ 3 +
      93464 * n ^ 2 - 129060 * n + 95040) /
      ((2 * n - 11) * (2 * n - 9) * (2 * n - 7) * (2 * n - 5) * (2 * n - 3) * (2 * n - 1))) *
    (1 / ((n - 8).factorial : ℚ)) * (((2 * n).factorial : ℚ) / (n.factorial : ℚ))

theorem weights_formula (k : ℕ) : weights k = genusThreeFormula (k+8) := by
  have h0 := shiftCoeff_rec k 0 (by omega)
  have h1 := shiftCoeff_rec k 1 (by omega)
  have h2 := shiftCoeff_rec k 2 (by omega)
  have h3 := shiftCoeff_rec k 3 (by omega)
  have h4 := shiftCoeff_rec k 4 (by omega)
  have h5 := shiftCoeff_rec k 5 (by omega)
  norm_num at h0 h1 h2 h3 h4 h5
  have hpos : (0 : ℚ) ≤ k := by positivity
  replace h0 : shiftCoeff k 1 = ((k : ℚ) - 0) * shiftCoeff k 0 / (4 * (k - 0) + 30) := by
    apply (eq_div_iff (by positivity)).2
    linear_combination h0
  replace h1 : shiftCoeff k 2 = ((k : ℚ) - 1) * shiftCoeff k 1 / (4 * (k - 1) + 30) := by
    apply (eq_div_iff (by linarith)).2
    linear_combination h1
  replace h2 : shiftCoeff k 3 = ((k : ℚ) - 2) * shiftCoeff k 2 / (4 * (k - 2) + 30) := by
    apply (eq_div_iff (by linarith)).2
    linear_combination h2
  replace h3 : shiftCoeff k 4 = ((k : ℚ) - 3) * shiftCoeff k 3 / (4 * (k - 3) + 30) := by
    apply (eq_div_iff (by linarith)).2
    linear_combination h3
  replace h4 : shiftCoeff k 5 = ((k : ℚ) - 4) * shiftCoeff k 4 / (4 * (k - 4) + 30) := by
    apply (eq_div_iff (by linarith)).2
    linear_combination h4
  replace h5 : shiftCoeff k 6 = ((k : ℚ) - 5) * shiftCoeff k 5 / (4 * (k - 5) + 30) := by
    apply (eq_div_iff (by linarith)).2
    linear_combination h5
  rw [weights, h5,h4,h3,h2,h1,h0]
  simp only [shiftCoeff, Nat.zero_le, if_true, Nat.sub_zero]
  rw [genusThreeFormula, show k+8-8 = k by omega, show 2*(k+8)=2*k+16 by omega]
  unfold baseCoeff
  push_cast
  have hi (i : ℕ) : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  rw [show (8 : ℕ).factorial = 40320 by decide,
      show (16 : ℕ).factorial = 20922789888000 by decide]
  field_simp (disch := first | positivity | linarith) <;> ring

end A370
end

/-! ## A370TailFinal -/

section
namespace A370
open PowerSeries
open scoped PowerSeries

theorem inversePow_coeff (D : ℚ⟦X⟧) (hD : D ^ 2 = 1 - C (4 : ℚ) * X)
    (h₀ : constantCoeff D = 1) (k : ℕ) :
    coeff k (D⁻¹ ^ 17) = baseCoeff k := by
  induction k with
  | zero =>
    rw [baseCoeff_zero, coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_inv, h₀]
    norm_num
  | succ k ih =>
    have hh := inversePow_rec D hD h₀ k
    rw [ih] at hh
    have hh' := baseCoeff_rec k
    apply mul_left_cancel₀ (show (k + 1 : ℚ) ≠ 0 by positivity)
    exact hh.trans hh'.symm

noncomputable def tailPolynomial : ℚ⟦X⟧ :=
   1 + C (60 : ℚ) * X ^ 1 - C (66 : ℚ) * X ^ 2 - C (130 : ℚ) * X ^ 3 +
   C (1065 : ℚ) * X ^ 4 - C (2262 : ℚ) * X ^ 5 + C (1738 : ℚ) * X ^ 6

theorem genusThree_coeff (F D : ℚ⟦X⟧) (hD : D ^ 2 = 1 - C (4 : ℚ) * X)
    (h₀ : constantCoeff D = 1) (hF : F * D ^ 17 = X ^ 8 * tailPolynomial)
    (n : ℕ) (hn : 8 ≤ n) : coeff n F = genusThreeFormula n := by
  have hInv : D * D⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel D (by rw [h₀]; exact one_ne_zero)
  have hEq : F = X ^ 8 * (tailPolynomial * D⁻¹ ^ 17) := calc
    F = (F * D ^ 17) * D⁻¹ ^ 17 := by
      rw [mul_assoc, ← mul_pow, hInv, one_pow, mul_one]
    _ = _ := by rw [hF, mul_assoc]
  have ht : n - 8 + 8 = n := by omega
  rw [← ht, hEq, coeff_X_pow_mul, ← weights_formula]
  simp only [tailPolynomial, add_mul, sub_mul, one_mul, map_add, map_sub, mul_assoc,
    coeff_C_mul, coeff_X_pow_mul', inversePow_coeff D hD h₀, weights, shiftCoeff,
    Nat.zero_le, if_true, Nat.sub_zero]
end A370
end

/-! ## A370ToTail -/

section
namespace A370
open PowerSeries
open scoped PowerSeries

private def U3 {R : Type*} [CommRing R] (p : R) : R :=
  p + 89*p^2 + 1887*p^3 + 20495*p^4 + 141787*p^5 +
    688461*p^6 + 2469243*p^7 + 6732231*p^8 + 14171769*p^9 +
    23180053*p^10 + 29418065*p^11 + 28699275*p^12 +
    21115842*p^13 + 11333322*p^14 + 4186182*p^15 + 950950*p^16 + 100100*p^17

noncomputable def threeU (p : ℚ⟦X⟧) : ℚ⟦X⟧ := U3 p

private theorem scaled_poly {R : Type*} [CommRing R] (x p : R)
    (hx : x*(1+2*p)^2 = p*(1+p)) :
    U3 p = p*(1+p)^3*((1+2*p)^13*
      (1+60*x-66*x^2-130*x^3+1065*x^4-2262*x^5+1738*x^6)) := by
  let s := 1+2*p
  have h (j : ℕ) (hj : 2*j ≤ 13) :
      s^13*x^j = (p*(1+p))^j*s^(13-2*j) := calc
    _ = (x*s^2)^j*s^(13-2*j) := by
      rw [mul_pow,← pow_mul, mul_assoc,← pow_add, Nat.add_sub_of_le hj, mul_comm]
    _ = _ := by rw [hx]
  change U3 p = p*(1+p)^3*(s^13*
      (1+60*x-66*x^2-130*x^3+1065*x^4-2262*x^5+1738*x^6))
  have H1 := h 1 (by decide)
  simp only [pow_one] at H1
  simp only [mul_add,mul_sub,mul_one]
  simp_rw [show ∀ (k y : R), s^13*(k*y)=k*(s^13*y) by intro k y; ring]
  rw [H1, h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide)]
  dsimp [U3,s]
  ring

theorem toTail (c p D : ℚ⟦X⟧)
    (hcp : c*(1+p)=1+2*p)
    (hX : X*(1+2*p)^2=p*(1+p))
    (hDinv : D*(1+2*p)=1) :
    (X*(X^6*c^2*threeU p))*D^17 = X^8*tailPolynomial := by
  have hsc : ∀ k : ℕ, C (k : ℚ) = (k : ℚ⟦X⟧) := map_natCast C
  have hs : (1+2*p)^17 * D^17 = 1 := by
    rw [mul_comm,← mul_pow,hDinv,one_pow]
  have hcv : c^2*(1+p)^2 = (1+2*p)^2 := by rw [← mul_pow,hcp]
  have hmult : c^2*(p*(1+p)^3) = X*(1+2*p)^4 := calc
    _ = (c^2*(1+p)^2)*(p*(1+p)) := by ring
    _ = _ := by rw [hcv,← hX]; ring
  have hh : threeU p = p*(1+p)^3*((1+2*p)^13*tailPolynomial) := by
    unfold threeU tailPolynomial
    simp only [show C (60:ℚ) = (60:ℚ⟦X⟧) from hsc 60,
      show C (66:ℚ) = (66:ℚ⟦X⟧) from hsc 66,
      show C (130:ℚ) = (130:ℚ⟦X⟧) from hsc 130,
      show C (1065:ℚ) = (1065:ℚ⟦X⟧) from hsc 1065,
      show C (2262:ℚ) = (2262:ℚ⟦X⟧) from hsc 2262,
      show C (1738:ℚ) = (1738:ℚ⟦X⟧) from hsc 1738,pow_one]
    exact scaled_poly X p hX
  rw [hh]
  calc
    _ = X^7*(c^2*(p*(1+p)^3))*((1+2*p)^13*tailPolynomial)*D^17 := by ring
    _ = X^8*tailPolynomial*((1+2*p)^17*D^17) := by rw [hmult]; ring
    _ = _ := by rw [hs,mul_one]

theorem close_genus_three (c p D : ℚ⟦X⟧)
    (hcp : c*(1+p)=1+2*p)
    (hX : X*(1+2*p)^2=p*(1+p))
    (hDinv : D*(1+2*p)=1)
    (hDsq : D^2=1-C (4:ℚ)*X) (hD0 : constantCoeff D = 1)
    (he : ∀ d, (markCount d 1 [] 3 : ℚ) = coeff d (X^6*c^2*threeU p))
    (n : ℕ) (hn : 8 ≤ n) :
    (markCount (n-1) 1 [] 3 : ℚ) = genusThreeFormula n := by
  rw [he]
  have hh := genusThree_coeff (X*(X^6*c^2*threeU p)) D hDsq hD0
    (toTail c p D hcp hX hDinv) n hn
  rwa [← show n-1+1=n by omega, coeff_succ_X_mul, show n-1+1=n by omega] at hh

end A370
end

/-! ## A370NwFinal -/

section
namespace A370.Nw
open PowerSeries
open scoped PowerSeries

def tables : ℕ → ℕ → Table
  | 0,0 => origin
  | 1,0 => t10
  | 1,1 => t11
  | 2,0 => t20
  | 2,1 => t21
  | 2,2 => t22
  | 3,0 => t30
  | 3,1 => t31
  | 3,2 => t32
  | 3,3 => t33
  | _,_ => []

theorem emptyCheck : Checks [] (source [] []) := by decide +kernel

theorem allChecked (j : ℕ) (hj : j < 3) (l : ℕ) :
    Checks (tables (j+1) l) (body tables j l) := by
  match j,l with
  | 0,0 => exact check10
  | 0,1 => exact check11
  | 0,l+2 => exact emptyCheck
  | 1,0 => exact check20
  | 1,1 => exact check21
  | 1,2 => exact check22
  | 1,l+3 => exact emptyCheck
  | 2,0 => exact check30
  | 2,1 => exact check31
  | 2,2 => exact check32
  | 2,3 => exact check33
  | 2,l+4 => exact emptyCheck
  | j+3,_ => omega

theorem value_zero (p : ℚ⟦X⟧) (j : ℕ) (_ : j ≤ 3) (b : ℕ) (L : List ℕ)
    (h : j < L.length) : value tables p j b L = 0 := by
  have he : tables j L.length = [] := by
    unfold tables
    split <;> first | rfl | omega
  simp [value,he]

theorem value_base (p : ℚ⟦X⟧) (b : ℕ) (L : List ℕ) :
    value tables p 0 b L = if L=[] then 1 else 0 := by
  cases L with
  | nil => simp [value,tables,origin,ev,weights]
  | cons r L => rw [value_zero p 0 (by decide) b (r::L) (by simp)]; simp

set_option maxHeartbeats 500000 in
theorem terminal_table : low t30 = [⟨0,[],1,1⟩, ⟨0,[],2,89⟩, ⟨0,[],3,1887⟩, ⟨0,[],4,20495⟩, ⟨0,[],5,141787⟩, ⟨0,[],6,688461⟩, ⟨0,[],7,2469243⟩, ⟨0,[],8,6732231⟩, ⟨0,[],9,14171769⟩, ⟨0,[],10,23180053⟩, ⟨0,[],11,29418065⟩, ⟨0,[],12,28699275⟩, ⟨0,[],13,21115842⟩, ⟨0,[],14,11333322⟩, ⟨0,[],15,4186182⟩, ⟨0,[],16,950950⟩, ⟨0,[],17,100100⟩] := by decide +kernel

set_option maxHeartbeats 700000 in
theorem value_terminal (p : ℚ⟦X⟧) : value tables p 3 0 [] = threeU p := by
  change E p 0 [] t30 = p + 89*p^2 + 1887*p^3 + 20495*p^4 + 141787*p^5 + 688461*p^6 + 2469243*p^7 + 6732231*p^8 + 14171769*p^9 + 23180053*p^10 + 29418065*p^11 + 28699275*p^12 + 21115842*p^13 + 11333322*p^14 + 4186182*p^15 + 950950*p^16 + 100100*p^17
  rw [← e_low p 0 [] t30, terminal_table]
  simp only [e_cons,e_nil,ev,weights,Nat.choose_zero_right,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem marked_result (n : ℕ) (hn : 8 ≤ n) :
    (markCount (n-1) 1 [] 3 : ℚ) = genusThreeFormula n := by
  obtain ⟨c,p,D,hc,_,hpc,hDsq,hD0,hDinv,hX,hcp⟩ := catalan_values
  apply close_genus_three c p D hcp hX hDinv hDsq hD0 _ n hn
  intro d
  rw [← value_terminal]
  exact markCoeff_genus3 c hc (value tables p) (value_base p)
    (solved c p hpc hc hX hcp tables allChecked) (value_zero p) d

end A370.Nw
end

theorem OMA.solution : type_of% @OMA.S_oeis_a370237.main := by
  intro n hn
  change (A370.frozenCard n : ℚ) = A370.genusThreeFormula n
  have h := A370.frozenCard_markCount (n-1)
  rw [show 1+(n-1)=n by omega] at h
  rw [h]
  exact A370.Nw.marked_result n hn
