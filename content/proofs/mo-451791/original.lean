import OMAStatements.S_mo_451791

open OMA.S_mo_451791

namespace OMA.P_mo_451791

def encode {α : Type} {n : ℕ} (s : Short α n) : Fin n → Option α :=
  fun i => s.val[i.val]?

theorem encode_inj {α : Type} {n : ℕ} : Function.Injective (@encode α n) := by
  intro a b h
  apply Subtype.ext
  apply List.ext_getElem?'
  intro i hi
  exact congrFun h ⟨i, lt_of_lt_of_le hi (max_le a.prop b.prop)⟩

instance {α : Type} [Finite α] {n : ℕ} : Finite (Short α n) :=
  Finite.of_injective encode encode_inj

instance (n h : ℕ) : Finite (Form n h) := by
  induction h with
  | zero => change Finite Empty; infer_instance
  | succ h ih => change Finite (Prefix n × Head n (Form n h)); infer_instance

instance {n : ℕ} (w : Fin n → ℕ) (b : Bool) : Finite (Side w b) := by
  unfold Side
  infer_instance

def flipQ {n : ℕ} (q : Bool × Fin n) := (!q.1, q.2)

def flipHead {n : ℕ} {X : Type} : Head n X → Head n X
  | .inl a => .inl (!a.1, a.2)
  | .inr ⟨k,b,v⟩ => .inr ⟨k, fun x => !b x, v⟩

def flip {n : ℕ} {h : ℕ} : Form n h → Form n h :=
  match h with
  | 0 => id
  | _+1 => fun f => (⟨f.1.val.map flipQ, by simpa using f.1.prop⟩, flipHead f.2)

theorem flip_twice {n h : ℕ} (f : Form n h) : flip (flip f) = f := by
  cases h with
  | zero => rfl
  | succ h =>
    rcases f with ⟨q,a | ⟨k,b,v⟩⟩ <;>
      simp [flip, flipHead, List.map_map, Function.comp_def, flipQ] <;> rfl

def metaEq {n : ℕ} (a b : Info n) :=
  a.size = b.size ∧ a.free = b.free ∧ (a.well ↔ b.well)

theorem fold_props {n : ℕ} (w : Fin n → ℕ) (qs : List (Bool × Fin n))
    (a b : Info n) (hm : metaEq a b)
    (hd : ∀ ρ, a.holds ρ → ¬ b.holds ρ)
    (hc : (∀ ρ, b.holds ρ ↔ ¬ a.holds ρ) ∨ True) :
    metaEq (qs.foldr (quantify w) a) ((qs.map flipQ).foldr (quantify w) b) ∧
      (∀ ρ, (qs.foldr (quantify w) a).holds ρ →
        ¬ ((qs.map flipQ).foldr (quantify w) b).holds ρ) ∧
      ((∀ ρ, b.holds ρ ↔ ¬ a.holds ρ) →
        ∀ ρ, ((qs.map flipQ).foldr (quantify w) b).holds ρ ↔
          ¬ (qs.foldr (quantify w) a).holds ρ) := by
  induction qs with
  | nil => exact ⟨hm, hd, id⟩
  | cons q qs ih =>
    rcases ih with ⟨⟨hs,hf,hw⟩,hi,hj⟩
    constructor
    · simp [metaEq, quantify, flipQ, hs, hf, hw]
    rcases q with ⟨q,i⟩
    cases q <;> simp only [List.foldr_cons, List.map_cons, quantify, flipQ,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Prod.fst, Prod.snd] <;>
      constructor
    · intro ρ h t
      obtain ⟨k,hk⟩ := h
      exact hi _ hk (t k)
    · intro h ρ
      simp [hj h]
    · intro ρ h t
      obtain ⟨k,hk⟩ := t
      exact hi _ (h k) hk
    · intro h ρ
      simp [hj h]

def isBool {n h : ℕ} (f : Form n h) : Prop :=
  match h with
  | 0 => False
  | _+1 => match f.2 with
    | .inl _ => False
    | .inr _ => True

theorem flip_props {n h : ℕ} (w : Fin n → ℕ) (f : Form n h) :
    metaEq (info w h f) (info w h (flip f)) ∧
    (∀ ρ, (info w h f).holds ρ → ¬ (info w h (flip f)).holds ρ) ∧
    (isBool f → ∀ ρ, (info w h (flip f)).holds ρ ↔ ¬ (info w h f).holds ρ) := by
  cases h with
  | zero => exact f.elim
  | succ h =>
    rcases f with ⟨qs,a | ⟨k,b,v⟩⟩
    · have ht : ∀ ρ, (atomInfo w a).holds ρ → ¬ (atomInfo w (!a.1,a.2)).holds ρ := by
        rcases a with ⟨a,s,t⟩
        cases a <;> simp [atomInfo] <;> omega
      have hh := fold_props w qs.val (atomInfo w a) (atomInfo w (!a.1,a.2))
        ⟨rfl,rfl,Iff.rfl⟩ ht (.inr trivial)
      exact ⟨hh.1, hh.2.1, fun h => False.elim h⟩
    · have ht : ∀ ρ, (boolInfo b (fun i => info w h (v i))).holds ρ →
          ¬ (boolInfo (fun x => !b x) (fun i => info w h (v i))).holds ρ := by
        classical
        simp [boolInfo]
      have hc : ∀ ρ, (boolInfo (fun x => !b x) (fun i => info w h (v i))).holds ρ ↔
          ¬ (boolInfo b (fun i => info w h (v i))).holds ρ := by
        classical
        simp [boolInfo]
      have hh := fold_props w qs.val (boolInfo b (fun i => info w h (v i)))
        (boolInfo (fun x => !b x) (fun i => info w h (v i))) ⟨rfl,rfl,Iff.rfl⟩ ht (.inl hc)
      exact ⟨hh.1, hh.2.1, fun _ => hh.2.2 hc⟩

theorem flip_bound {n : ℕ} (w : Fin n → ℕ) (f : Form n n) :
    Bounded w (flip f) ↔ Bounded w f := by
  obtain ⟨hs,hf,hw⟩ := (flip_props w f).1
  simp [Bounded, ← hs, ← hf, ← hw]

def toFalse {n : ℕ} {w : Fin n → ℕ} (f : Side w true) : Side w false :=
  ⟨flip f.val, (flip_bound w _).2 f.prop.1,
    by simpa using (flip_props w f.val).2.1 (fun _ => 0) (by simpa using f.prop.2)⟩

theorem toFalse_inj {n : ℕ} {w : Fin n → ℕ} : Function.Injective (@toFalse n w) := by
  intro a b h
  apply Subtype.ext
  have hh := congrArg (fun f : Side w false => flip f.val) h
  simpa only [toFalse, flip_twice] using hh

def oneTerm (n : ℕ) (hn : 1 ≤ n) (i : Fin 4) : Term n :=
  ⟨[Sum.inr i], by simpa⟩

def badForm (h : ℕ) : Form (h+3) (h+3) :=
  (⟨[], by simp⟩, .inl (false, oneTerm (h+3) (by omega) 1, oneTerm (h+3) (by omega) 0))

theorem bad_props (h : ℕ) (w : Fin (h+3) → ℕ) :
    Bounded w (badForm h) ∧ ¬ (info w (h+3) (badForm h)).holds (fun _ => 0) ∧
       ¬ (info w (h+3) (flip (badForm h))).holds (fun _ => 0) := by
  simp [Bounded, badForm, info, flip, flipHead, oneTerm, atomInfo, termCost, termFree,
    termOK, termValue, termRun]

def atomType (n : ℕ) := Prefix n × Atom n

instance (n : ℕ) : Finite (atomType n) := by
  unfold atomType
  infer_instance

def atomData {n h : ℕ} (f : Form n h) (hf : ¬ isBool f) : atomType n :=
  match h with
  | 0 => f.elim
  | _+1 => match f.2 with
    | .inl a => (f.1,a)
    | .inr _ => (f.1, false, ⟨[], by simp⟩, ⟨[], by simp⟩)

theorem atomData_inj {n h : ℕ} (a b : Form n h) (ha : ¬ isBool a) (hb : ¬ isBool b)
    (he : atomData a ha = atomData b hb) : a = b := by
  cases h with
  | zero => exact a.elim
  | succ h =>
    rcases a with ⟨qa,aa | aa⟩ <;> rcases b with ⟨qb,ab | ab⟩
    · change (qa, aa) = (qb, ab) at he
      injection he with hq ha
      subst qb
      subst ab
      rfl
    all_goals first | exact (ha trivial).elim | exact (hb trivial).elim

noncomputable def splitFalse {n : ℕ} {w : Fin n → ℕ} (f : Side w false) :
    Side w true ⊕ atomType n := by
  classical
  exact if hb : isBool f.val then .inl ⟨flip f.val, (flip_bound w _).2 f.prop.1,
    by simpa using ((flip_props w f.val).2.2 hb _).2 (by simpa using f.prop.2)⟩
    else .inr (atomData f.val hb)

theorem splitFalse_inj {n : ℕ} {w : Fin n → ℕ} : Function.Injective (@splitFalse n w) := by
  classical
  intro a b h
  unfold splitFalse at h
  split at h <;> split at h
  · apply Subtype.ext
    have hh := congrArg (fun f : Side w true => flip f.val) (Sum.inl.inj h)
    simpa only [flip_twice] using hh
  · contradiction
  · contradiction
  · exact Subtype.ext (atomData_inj _ _ _ _ (Sum.inr.inj h))

theorem short_card {α : Type} [Finite α] (n : ℕ) :
    Nat.card (Short α n) ≤ (Nat.card α + 1)^n := by
  letI := Fintype.ofFinite α
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective (@encode α n) encode_inj

theorem atom_card (n : ℕ) (hn : 16 ≤ n) : Nat.card (atomType n) ≤ 2^(3*n*n+1) := by
  have h1 : n+5 ≤ 2^n ∧ 2*n+1 ≤ 2^n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hh : 16 ≤ n
      · specialize ih hh
        rw [pow_succ]
        omega
      · have : n = 15 := by omega
        subst n
        decide
  have hp := short_card (α := Bool × Fin n) n
  have ht := short_card (α := Token n) n
  simp [Nat.card_prod, Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card] at hp ht
  have hp' : Nat.card (Prefix n) ≤ 2^(n*n) := by
    exact hp.trans (by rw [pow_mul]; exact pow_le_pow_left' (by omega : 2*n+1 ≤ 2^n) n)
  have ht' : Nat.card (Term n) ≤ 2^(n*n) := by
    exact ht.trans (by rw [pow_mul]; exact pow_le_pow_left' (by omega : n+4+1 ≤ 2^n) n)
  simp only [atomType, Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
  calc
    _ ≤ 2^(n*n) * (2 * (2^(n*n) * 2^(n*n))) := by gcongr
    _ = 2^(3*n*n+1) := by rw [← pow_add, mul_comm 2, ← pow_succ, ← pow_add]; congr 1; ring

def leaf (n h : ℕ) : Form n (h+1) :=
  (⟨[], by simp⟩, .inr ⟨0, fun _ => false, fun i => Fin.elim0 i⟩)

def bigForm (h : ℕ) (b : Table (h+1)) : Form (h+2) (h+2) :=
  (⟨[], by simp⟩, .inr ⟨⟨h+1, by omega⟩, b, fun _ => leaf _ _⟩)

theorem bigBound (h : ℕ) (w : Fin (h+2) → ℕ) (b : Table (h+1)) :
    Bounded w (bigForm h b) := by
  classical
  simp [Bounded, bigForm, leaf, info, boolInfo]
  rw [Finset.sum_eq_zero (fun i _ => Fin.elim0 i)]
  omega

noncomputable def allSide {n : ℕ} (w : Fin n → ℕ) (f : {f : Form n n // Bounded w f}) :
    Side w true ⊕ Side w false := by
  classical
  exact if hh : (info w n f.val).holds (fun _ => 0) then .inl ⟨f.val,f.prop, by simp [hh]⟩
    else .inr ⟨f.val,f.prop, by simp [hh]⟩

theorem lower (h : ℕ) (w : Fin (h+2) → ℕ) :
    2^(2^(h+1)) ≤ count w true + count w false := by
  classical
  let f := fun b : Table (h+1) => allSide w ⟨bigForm h b, bigBound h w b⟩
  have hi : Function.Injective f := by
    intro a b he
    have he' := congrArg (Sum.elim (fun x : Side w true => x.val) (fun x : Side w false => x.val)) he
    have proj (x : {f : Form (h+2) (h+2) // Bounded w f}) :
        Sum.elim (fun x : Side w true => x.val) (fun x : Side w false => x.val) (allSide w x) = x.val := by
      unfold allSide
      split <;> rfl
    dsimp only [f] at he'
    rw [proj, proj] at he'
    change @Eq (Prefix (h+2) × Head (h+2) (Form (h+2) (h+1))) (bigForm h a) (bigForm h b) at he'
    dsimp only [bigForm] at he'
    simpa only [Prod.mk.injEq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq,
      true_and, and_true, eq_self] using he'
  simpa [count, Nat.card_sum, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card] using
    Nat.card_le_card_of_injective f hi

theorem poly_bound (n : ℕ) (hn : 16 ≤ n) : n + (3*n*n+1) ≤ 2^(n-1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hh : 16 ≤ n
    · specialize ih hh
      have he : n+1-1 = (n-1)+1 := by omega
      rw [he, pow_succ]
      nlinarith
    · have : n = 15 := by omega
      subst n
      decide

end OMA.P_mo_451791

open OMA.P_mo_451791

theorem OMA.solution : type_of% @OMA.S_mo_451791.main := by
  intro n w hw
  refine ⟨Nat.card_le_card_of_injective toFalse toFalse_inj, ?_, ?_⟩
  · intro hn
    obtain ⟨h,rfl⟩ : ∃ h, n = h+3 := ⟨n-3, by omega⟩
    obtain ⟨hb,hf,hg⟩ := bad_props h w
    let b : Side w false := ⟨badForm h,hb, by simpa using hf⟩
    have hmiss : b ∉ Set.range (@toFalse (h+3) w) := by
      rintro ⟨a,ha⟩
      have he := congrArg (fun f : Side w false => flip f.val) ha
      simp only [toFalse, flip_twice, b] at he
      apply hg
      rw [← he]
      exact (a.prop.2).2 rfl
    letI := Fintype.ofFinite (Side w true)
    letI := Fintype.ofFinite (Side w false)
    simpa [count, Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_of_notMem toFalse toFalse_inj hmiss
  · intro hn
    have hh := Nat.card_le_card_of_injective splitFalse (@splitFalse_inj n w)
    rw [Nat.card_sum] at hh
    change count w false ≤ count w true + Nat.card (atomType n) at hh
    have hd : count w false - count w true ≤ 2^(3*n*n+1) := by
      have := atom_card n hn
      omega
    obtain ⟨h,rfl⟩ : ∃ h, n = h+2 := ⟨n-2, by omega⟩
    calc
      _ ≤ 2^(h+2) * 2^(3*(h+2)*(h+2)+1) := Nat.mul_le_mul_left _ hd
      _ ≤ 2^(2^(h+1)) := by
        rw [← pow_add]
        exact pow_le_pow_right' (by decide) (by simpa using poly_bound (h+2) hn)
      _ ≤ _ := lower h w
