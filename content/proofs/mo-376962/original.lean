import OMAStatements.S_mo_376962

open Set TopologicalSpace
open OMA.S_mo_376962
namespace OMA.W376962

instance bitsTopology : TopologicalSpace Bool := ⊥
instance bitsDiscrete : DiscreteTopology Bool := ⟨rfl⟩
abbrev C := ℕ → Bool
lemma cpTopology : codePairTopology = (inferInstance : TopologicalSpace CodePair) := rfl

def fs {Y : Type} [TopologicalSpace Y] : ℕ → Set Y → Prop
  | 0, s => IsOpen s
  | n+1, s => ∃ A : ℕ → Set Y, s = ⋃ i, A i ∧ ∀ i, fs n ((A i)ᶜ)
abbrev fp {Y : Type} [TopologicalSpace Y] (n : ℕ) (s : Set Y) := fs n sᶜ
def ls {Y : Type} [TopologicalSpace Y] (s : Set Y) : Prop :=
  ∃ A : ℕ → Set Y, s = ⋃ i, A i ∧ ∀ i, ∃ n, fp n (A i)

lemma fs_one {Y : Type} [TopologicalSpace Y] {s : Set Y} : fs 1 s ↔ IsGδ sᶜ := by
  rw [isGδ_iff_eq_iInter_nat]
  constructor
  · rintro ⟨A, rfl, hA⟩
    exact ⟨fun i => (A i)ᶜ, hA, compl_iUnion _⟩
  · rintro ⟨A, hA, eq⟩
    refine ⟨fun i => (A i)ᶜ, ?_, fun i => ?_⟩
    · have E := congrArg (fun t : Set Y => tᶜ) eq
      rw [compl_compl, compl_iInter] at E
      exact E
    · simpa [fs] using hA i

lemma fs_succ {Y : Type} [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    (n : ℕ) {s : Set Y} (h : fs n s) : fs (n+1) s := by
  induction n generalizing s with
  | zero => exact fs_one.mpr (IsOpen.isClosed_compl h).isGδ
  | succ n ih =>
    obtain ⟨A, he, hA⟩ := h
    exact ⟨A, he, fun i => ih (hA i)⟩

lemma fs_mono {Y : Type} [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    {a b : ℕ} (h : a ≤ b) {s : Set Y} (hs : fs a s) : fs b s := by
  induction h with
  | refl => exact hs
  | step _ ih => exact fs_succ _ ih

lemma fp_to_fs {Y : Type} [TopologicalSpace Y] {s : Set Y} {n : ℕ}
    (h : fp n s) : fs (n+1) s := ⟨fun _ => s, (iUnion_const s).symm, fun _ => h⟩

lemma fs_to_fp {Y : Type} [TopologicalSpace Y] {s : Set Y} {n : ℕ}
    (h : fs n s) : fp (n+1) s := by
  apply fp_to_fs
  rw [fp, compl_compl]
  exact h

lemma fs_union {Y : Type} [TopologicalSpace Y] (n : ℕ) (A : ℕ → Set Y)
    (h : ∀ i, fs n (A i)) : fs n (⋃ i, A i) := by
  cases n with
  | zero => exact isOpen_iUnion h
  | succ n =>
    choose B he hB using h
    refine ⟨fun i => B i.unpair.1 i.unpair.2, ?_, fun i => hB _ _⟩
    rw [iUnion_unpair]
    congr 1
    funext i
    exact he i

lemma fp_inter {Y : Type} [TopologicalSpace Y] (n : ℕ) (A : ℕ → Set Y)
    (h : ∀ i, fp n (A i)) : fp n (⋂ i, A i) := by
  rw [fp, compl_iInter]
  exact fs_union n _ h

lemma fs_pre {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} {d : ℕ} (hf : ∀ s, IsOpen s → fs d (f ⁻¹' s))
    (n : ℕ) {s : Set Z} (h : fs n s) : fs (d+n) (f ⁻¹' s) := by
  induction n generalizing s with
  | zero => exact hf _ h
  | succ n ih =>
    obtain ⟨A, rfl, hA⟩ := h
    refine ⟨fun i => f ⁻¹' A i, preimage_iUnion, fun i => ?_⟩
    rw [← preimage_compl]
    exact ih (hA i)

lemma ls_pre {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} {d : ℕ} (hf : ∀ s, IsOpen s → fs d (f ⁻¹' s))
    {s : Set Z} (h : ls s) : ls (f ⁻¹' s) := by
  obtain ⟨A, rfl, hA⟩ := h
  refine ⟨fun i => f ⁻¹' A i, preimage_iUnion, fun i => ?_⟩
  obtain ⟨n, hn⟩ := hA i
  exact ⟨d+n, by rw [fp, ← preimage_compl]; exact fs_pre hf n hn⟩

lemma fp_cont {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} (hf : Continuous f) {n : ℕ} {s : Set Z} (h : fp n s) : fp n (f ⁻¹' s) := by
  rw [fp, ← preimage_compl]
  simpa only [Nat.zero_add] using fs_pre (d := 0) (fun _ hs => hs.preimage hf) n h

lemma ls_union {Y : Type} [TopologicalSpace Y] (A : ℕ → Set Y)
    (h : ∀ i, ls (A i)) : ls (⋃ i, A i) := by
  choose B he hB using h
  refine ⟨fun i => B i.unpair.1 i.unpair.2, ?_, fun i => hB _ _⟩
  rw [iUnion_unpair]
  congr 1
  funext i
  exact he i

lemma ls_of_fp {Y : Type} [TopologicalSpace Y] {n : ℕ} {s : Set Y} (h : fp n s) : ls s :=
  ⟨fun _ => s, (iUnion_const s).symm, fun _ => ⟨n,h⟩⟩

lemma fp_closed_inter {Y : Type} [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    {n : ℕ} {s t : Set Y} (hs : IsClosed s) (ht : fp n t) : fp n (s ∩ t) := by
  have h : ∀ i : ℕ, fp n (if i = 0 then s else t) := by
    intro i
    split
    · exact fs_mono (Nat.zero_le n) hs.isOpen_compl
    · exact ht
  convert fp_inter n _ h using 1
  ext y
  simp only [mem_inter_iff, mem_iInter]
  exact ⟨fun H i => by split <;> tauto, fun H => ⟨by simpa using H 0, by simpa using H 1⟩⟩

lemma ls_closed_inter {Y : Type} [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    {s t : Set Y} (hs : IsClosed s) (ht : ls t) : ls (s ∩ t) := by
  obtain ⟨A, rfl, hA⟩ := ht
  refine ⟨fun i => s ∩ A i, inter_iUnion _ _, fun i => ?_⟩
  obtain ⟨n, hn⟩ := hA i
  exact ⟨n, fp_closed_inter hs hn⟩

lemma bs_eq (a : Ordinal.{0}) (s : Set CodePair) :
    borelSigma a s ↔
      (if a = 1 then IsOpen s else
        ∃ A : ℕ → Set CodePair, s = ⋃ i, A i ∧
          ∀ i, ∃ b : Ordinal.{0}, b < a ∧ 0 < b ∧ borelSigma b ((A i)ᶜ)) := by
  conv_lhs => unfold borelSigma; rw [WellFounded.fix_eq]
  rw [cpTopology]
  split
  · rfl
  · constructor <;> rintro ⟨A,hA,hR⟩ <;> exact ⟨A,hA,fun i => by
      obtain ⟨b,hb,hp,hh⟩ := hR i
      exact ⟨b,hb,hp,hh⟩⟩

lemma finite_eq (n : ℕ) (s : Set CodePair) :
    borelSigma ((n+1 : ℕ) : Ordinal.{0}) s ↔ fs n s := by
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero => rw [bs_eq]; simp [fs]
    | succ n =>
      rw [bs_eq, if_neg (by exact_mod_cast (show n+1+1 ≠ 1 by omega))]
      constructor
      · rintro ⟨A, he, hA⟩
        refine ⟨A, he, fun i => ?_⟩
        obtain ⟨b, hb, hpos, hs⟩ := hA i
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hb.trans (Ordinal.natCast_lt_omega0 _))
        have hk : k < n+1+1 := by exact_mod_cast hb
        have kp : 0 < k := by exact_mod_cast hpos
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kp)
        exact fs_mono (show m ≤ n by omega) ((ih m (by omega) _).mp hs)
      · rintro ⟨A, he, hA⟩
        exact ⟨A, he, fun i => ⟨(↑(n+1 : ℕ) : Ordinal.{0}), by exact_mod_cast (show n+1 < n+1+1 by omega), by exact_mod_cast (show 0 < n+1 by omega), (ih n (by omega) _).mpr (hA i)⟩⟩

lemma limit_eq (s : Set CodePair) : borelSigma Ordinal.omega0 s ↔ ls s := by
  rw [bs_eq, if_neg (ne_of_gt (by simpa using Ordinal.natCast_lt_omega0 1))]
  constructor
  · rintro ⟨A, he, hA⟩
    refine ⟨A, he, fun i => ?_⟩
    obtain ⟨b, hb, hpos, hs⟩ := hA i
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hb
    have kp : 0 < k := by exact_mod_cast hpos
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt kp)
    exact ⟨m, (finite_eq m _).mp hs⟩
  · rintro ⟨A, he, hA⟩
    refine ⟨A, he, fun i => ?_⟩
    obtain ⟨m, hm⟩ := hA i
    exact ⟨↑(m+1 : ℕ), Ordinal.natCast_lt_omega0 _, by exact_mod_cast (show 0 < m+1 by omega), (finite_eq m _).mpr hm⟩

lemma count_limit : (Iio (Ordinal.omega0 : Ordinal.{0})).Countable := by
  apply (Set.countable_range (fun n : ℕ => (n : Ordinal.{0}))).mono
  intro o ho
  obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp ho
  exact ⟨n,hn.symm⟩

def cyl (F : Finset (ℕ × Bool)) : Set C := {x | ∀ j ∈ F, x j.1 = j.2}

lemma cyl_clopen (F : Finset (ℕ × Bool)) : IsClopen (cyl F) := by
  have E : cyl F = ⋂ j ∈ F, (fun x : C => x j.1) ⁻¹' {j.2} := by ext; simp [cyl]
  rw [E]
  exact ⟨isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_singleton.preimage (continuous_apply j.1),
    F.finite_toSet.isOpen_biInter fun j _ => (isOpen_discrete _).preimage (continuous_apply j.1)⟩

lemma cyl_inside {s : Set C} (hs : IsOpen s) {x : C} (hx : x ∈ s) :
    ∃ F, x ∈ cyl F ∧ cyl F ⊆ s := by
  obtain ⟨I, u, hu, hs⟩ := isOpen_pi_iff.mp hs x hx
  refine ⟨I.image (fun i => (i, x i)), ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    rfl
  · intro y hy
    apply hs
    intro i hi
    have E := hy (i,x i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
    exact E.symm ▸ (hu i hi).2

def cylN (i : ℕ) : Set C := ((Encodable.decode (α := Finset (ℕ × Bool)) i).map cyl).getD ∅

lemma cylN_clopen (i : ℕ) : IsClopen (cylN i) := by
  cases h : Encodable.decode (α := Finset (ℕ × Bool)) i with
  | none => simpa [cylN,h] using (isClopen_empty : IsClopen (∅ : Set C))
  | some F => simpa [cylN,h] using cyl_clopen F

lemma cylN_encode (F : Finset (ℕ × Bool)) : cylN (Encodable.encode F) = cyl F := by
  simp [cylN, Encodable.encodek]

lemma open_cylN {s : Set C} (h : IsOpen s) :
    ∀ x, x ∈ s ↔ ∃ i, cylN i ⊆ s ∧ x ∈ cylN i := by
  intro x
  constructor
  · intro hx
    obtain ⟨F, hx, hF⟩ := cyl_inside h hx
    exact ⟨Encodable.encode F, by rwa [cylN_encode], by rwa [cylN_encode]⟩
  · rintro ⟨i, hi, hx⟩
    exact hi hx

def row (x : C) (i : ℕ) : C := fun j => x (Nat.pair i j)
def join (a : ℕ → C) : C := fun j => a j.unpair.1 j.unpair.2
@[simp] lemma row_join (a : ℕ → C) (i : ℕ) : row (join a) i = a i := by
  funext j
  simp [row, join]
lemma continuous_row (i : ℕ) : Continuous (fun x : C => row x i) :=
  continuous_pi fun j => continuous_apply (Nat.pair i j)
lemma continuous_join {Y : Type} [TopologicalSpace Y] {f : ℕ → Y → C}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x => join (fun i => f i x)) :=
  continuous_pi fun j => (continuous_apply j.unpair.2).comp (hf j.unpair.1)

def ev : ℕ → C → Prop
  | 0, x => x 0 = true
  | n+1, x => ∃ i, ¬ ev n (row x i)

def U : ℕ → C → C → Prop
  | 0, p, x => ∃ i, p i = true ∧ x ∈ cylN i
  | n+1, p, x => ∃ i, ¬ U n (row p i) x

lemma U_param (n : ℕ) (s : Set C) (h : fs n s) :
    ∃ p, ∀ x, U n p x ↔ x ∈ s := by
  classical
  induction n generalizing s with
  | zero =>
    refine ⟨fun i => if cylN i ⊆ s then true else false, fun x => ?_⟩
    simpa [U, ite_eq_left_iff] using (open_cylN h x).symm
  | succ n ih =>
    obtain ⟨A, rfl, hA⟩ := h
    choose p hp using fun i => ih (A i)ᶜ (hA i)
    refine ⟨join p, fun x => ?_⟩
    simp [U, hp]

lemma cont_U_ev (n : ℕ) :
    ∃ f : CodePair → C, Continuous f ∧ ∀ p, ev (n+1) (f p) ↔ U n p.1 p.2 := by
  classical
  induction n with
  | zero =>
    let f : ℕ → CodePair → C := fun i p _ => if p.1 i = true ∧ p.2 ∈ cylN i then false else true
    refine ⟨fun p => join (fun i => f i p), continuous_join (fun i => continuous_pi fun _ => ?_), fun p => ?_⟩
    · have h1 : IsClopen {p : CodePair | p.1 i = true} :=
        IsClopen.preimage ⟨isClosed_singleton, isOpen_discrete _⟩ ((continuous_apply i).comp continuous_fst)
      have h2 := (cylN_clopen i).preimage (continuous_snd : Continuous (Prod.snd : CodePair → C))
      have hcl : IsClopen {p : CodePair | p.1 i = true ∧ p.2 ∈ cylN i} := h1.inter h2
      apply Continuous.if (hf := continuous_const) (hg := continuous_const)
      intro p hp
      rw [hcl.frontier_eq] at hp
      exact False.elim hp
    · change (∃ i, ¬ev 0 (row (join (fun i => f i p)) i)) ↔ _
      simp [f, U, ev]
  | succ n ih =>
    obtain ⟨f, hf, h⟩ := ih
    refine ⟨fun p => join (fun i => f (row p.1 i,p.2)),
      continuous_join (fun i => hf.comp (((continuous_row i).comp continuous_fst).prodMk continuous_snd)), fun p => ?_⟩
    change (∃ i, ¬ev (n+1) (row (join (fun i => f (row p.1 i,p.2))) i)) ↔ _
    simp only [row_join, h, U]

def UL (p x : C) : Prop := ∃ i, ¬ U i.unpair.1 (row p i) x

def xx : Set C := {x | ∃ i, ¬ ev (i.unpair.1+1) (row x i)}

lemma UL_param (s : Set C) (h : ls s) : ∃ p, ∀ x, UL p x ↔ x ∈ s := by
  classical
  obtain ⟨A, rfl, hA⟩ := h
  choose n hn using hA
  have hR (i : ℕ) : ∃ p, ∀ x, ¬ U i.unpair.1 p x ↔ (∃ j, i = Nat.pair (n j) j ∧ x ∈ A j) := by
    let j := i.unpair.2
    by_cases H : i.unpair.1 = n j
    · obtain ⟨p, hp⟩ := U_param (n j) (A j)ᶜ (hn j)
      refine ⟨p, fun x => ?_⟩
      rw [H, hp]
      constructor
      · intro hx
        exact ⟨j, by simpa [← H, j] using (Nat.pair_unpair i).symm, by simpa using hx⟩
      · rintro ⟨k, hk, hx⟩
        have E := congrArg (fun m : ℕ => m.unpair.2) hk
        simp only [Nat.unpair_pair] at E
        simpa [← E] using hx
    · have hs : fs i.unpair.1 (univ : Set C) := fs_mono (Nat.zero_le _) isOpen_univ
      obtain ⟨p, hp⟩ := U_param i.unpair.1 univ hs
      refine ⟨p, fun x => ?_⟩
      simp only [hp, mem_univ, not_true_eq_false, false_iff]
      rintro ⟨k, hk, _⟩
      apply H
      subst i
      simp [j]
  choose p hp using hR
  refine ⟨join p, fun x => ?_⟩
  simp only [UL, row_join, hp, mem_iUnion]
  exact ⟨fun ⟨_, j, _, hj⟩ => ⟨j,hj⟩, fun ⟨j,hj⟩ => ⟨Nat.pair (n j) j,j,rfl,hj⟩⟩

lemma xx_not : ¬ ls xxᶜ := by
  choose f hf he using cont_U_ev
  let F : C → C := fun x => join (fun i => f i.unpair.1 (row x i,x))
  have hF : Continuous F := continuous_join fun i =>
    (hf i.unpair.1).comp ((continuous_row i).prodMk continuous_id)
  have H : ∀ x, F x ∈ xxᶜ ↔ ¬ UL x x := by
    intro x
    simp [F, xx, UL, he]
  intro h
  obtain ⟨p,hp⟩ := UL_param _ (ls_pre (d := 0) (fun _ hs => hs.preimage hF) h)
  exact iff_not_self ((hp p).trans (H p))

def ix (b : Bool) : ℕ := if b then 1 else 0

def fits (f x : C) : Prop := ∀ j, f (Nat.pair j (ix (x j))) = false

def HIT (s : Set C) : Set C := {f | ∃ x ∈ s, fits f x}

def ok : Set C := {f | ∀ j, f (Nat.pair j 0) = false ∨ f (Nat.pair j 1) = false}

def rr (f : C) (i : ℕ) : C := fun j => f (Nat.pair (Nat.pair i j.unpair.1) j.unpair.2)

lemma rr_cont (i : ℕ) : Continuous (fun f : C => rr f i) :=
  continuous_pi fun _ => continuous_apply _

lemma rr_fits (f x : C) : fits f x ↔ ∀ i, fits (rr f i) (row x i) := by
  constructor
  · intro h i j
    simpa [rr, row] using h (Nat.pair i j)
  · intro h j
    simpa [rr, row] using h j.unpair.1 j.unpair.2

lemma ok_fit (f : C) : f ∈ ok ↔ ∃ x, fits f x := by
  classical
  constructor
  · intro h
    have H (j : ℕ) : ∃ b : Bool, f (Nat.pair j (ix b)) = false := by
      rcases h j with h | h
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    choose x hx using H
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩ j
    specialize hx j
    cases hb : x j <;> simp [hb, ix] at hx <;> tauto

lemma ok_closed : IsClosed ok := by
  have E : ok = ⋂ j : ℕ, ({f : C | f (Nat.pair j 0) = false} ∪ {f : C | f (Nat.pair j 1) = false}) := by
    ext f
    simp [ok]
  rw [E]
  exact isClosed_iInter fun j => (isClosed_singleton.preimage (continuous_apply _)).union
    (isClosed_singleton.preimage (continuous_apply _))

lemma hit_exists {A : ℕ → Set C} :
    HIT {x | ∃ i, row x i ∈ A i} = ok ∩ ⋃ i, (fun f => rr f i) ⁻¹' HIT (A i) := by
  classical
  ext f
  simp only [HIT, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage, ok_fit]
  constructor
  · rintro ⟨x,⟨i,hi⟩,hx⟩
    exact ⟨⟨x,hx⟩,⟨i,row x i,hi,(rr_fits _ _).mp hx i⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨i,y,hy,hyf⟩⟩
    refine ⟨join (fun j => if j = i then y else row x j), ⟨i, by simpa⟩, (rr_fits _ _).mpr ?_⟩
    intro j
    rw [row_join]
    by_cases H : j = i
    · subst j; simpa using hyf
    · simpa [H] using (rr_fits _ _).mp hx j

lemma hit_forall {A : ℕ → Set C} :
    HIT {x | ∀ i, row x i ∈ A i} = ⋂ i, (fun f => rr f i) ⁻¹' HIT (A i) := by
  classical
  ext f
  simp only [HIT, mem_ofPred_eq, mem_iInter, mem_preimage]
  constructor
  · rintro ⟨x,hx,hf⟩ i
    exact ⟨row x i,hx i,(rr_fits _ _).mp hf i⟩
  · intro h
    choose x hx hf using h
    exact ⟨join x, by simpa, (rr_fits _ _).mpr (by simpa)⟩

lemma hit_bit (b : Bool) : HIT {x | x 0 = b} = ok ∩ {f | f (Nat.pair 0 (ix b)) = false} := by
  ext f
  simp only [HIT, mem_ofPred_eq, mem_inter_iff, ok_fit]
  constructor
  · rintro ⟨x,h,hx⟩
    exact ⟨⟨x,hx⟩, h ▸ hx 0⟩
  · rintro ⟨⟨x,hx⟩,h⟩
    refine ⟨fun j => if j = 0 then b else x j, by simp, fun j => ?_⟩
    by_cases H : j = 0
    · subst j; simpa using h
    · simpa [H] using hx j

lemma hit_ev (n : ℕ) : fp (2*n) (HIT {x | ev n x}) ∧ fp (2*n) (HIT {x | ¬ ev n x}) := by
  classical
  induction n with
  | zero =>
    have E : {x | ¬ev 0 x} = {x | x 0 = false} := by ext x; cases hx : x 0 <;> simp [ev,hx]
    rw [E]
    change fp 0 (HIT {x | x 0 = true}) ∧ fp 0 (HIT {x | x 0 = false})
    rw [hit_bit, hit_bit]
    exact ⟨(ok_closed.inter (isClosed_singleton.preimage (continuous_apply _))).isOpen_compl,
      (ok_closed.inter (isClosed_singleton.preimage (continuous_apply _))).isOpen_compl⟩
  | succ n ih =>
    have E : {x | ¬ev (n+1) x} = {x | ∀ i, row x i ∈ {y | ev n y}} := by ext; simp [ev]
    rw [E, hit_forall]
    rw [show 2 * (n+1) = 2*n+2 by omega]
    constructor
    · change fp (2*n+2) (HIT {x | ∃ i, row x i ∈ {y | ¬ ev n y}})
      rw [hit_exists]
      apply fp_closed_inter ok_closed
      apply fs_to_fp
      exact ⟨_, rfl, fun i => fp_cont (rr_cont i) ih.2⟩
    · exact fs_mono (by omega) (fp_inter _ _ (fun i => fp_cont (rr_cont i) ih.1))

lemma hit_xx : ls (HIT xx) := by
  change ls (HIT {x | ∃ i, row x i ∈ {y | ¬ ev (i.unpair.1+1) y}})
  rw [hit_exists]
  exact ls_closed_inter ok_closed (ls_union _ fun i =>
    ls_of_fp (fp_cont (rr_cont i) (hit_ev (i.unpair.1+1)).2))

abbrev X := ↥xx

def bas (i : ℕ) : Set X := {x | i.unpair.2 = ix (x.val i.unpair.1)}

def unionCode {Y : Type} (B : ℕ → Set Y) (f : C) : Set Y := ⋃ i, ⋃ (_ : f i = true), B i

lemma mem_unionCode {Y : Type} (B : ℕ → Set Y) (f : C) (x : Y) :
    x ∈ unionCode B f ↔ ∃ i, f i = true ∧ x ∈ B i := by simp [unionCode]

lemma fits_not (f : C) (x : X) : fits f x.val ↔ x ∉ unionCode bas f := by
  rw [mem_unionCode]
  constructor
  · intro h hx
    obtain ⟨i, hi, hs⟩ := hx
    change i.unpair.2 = ix (x.val i.unpair.1) at hs
    have E := h i.unpair.1
    rw [← hs, Nat.pair_unpair, hi] at E
    contradiction
  · intro h j
    by_cases H : f (Nat.pair j (ix (x.val j))) = true
    · exact False.elim (h ⟨_, H, by simp [bas]⟩)
    · simpa using H

def forceBit (f : C) (j : ℕ) (b : Bool) : C :=
  fun k => if k = Nat.pair j (ix (!b)) then true else f k

lemma force_cont (j : ℕ) (b : Bool) : Continuous (fun f : C => forceBit f j b) := by
  apply continuous_pi
  intro k
  by_cases h : k = Nat.pair j (ix (!b))
  · simpa [forceBit,h] using (continuous_const : Continuous (fun _ : C => true))
  · simpa [forceBit,h] using (continuous_apply k : Continuous (fun f : C => f k))

lemma force_fits (f x : C) (j : ℕ) (b : Bool) :
    fits (forceBit f j b) x ↔ x j = b ∧ fits f x := by
  have H (a b : Bool) : ix a = ix (!b) ↔ a ≠ b := by cases a <;> cases b <;> decide
  simp only [fits, forceBit, Nat.pair_eq_pair, H]
  constructor
  · intro h
    have he : x j = b := by
      by_contra hn
      have e := h j
      simp [hn] at e
    exact ⟨he, fun i => by
      have e := h i
      by_cases E : i = j
      · subst i; simpa [he] using e
      · simpa [E] using e⟩
  · rintro ⟨hb,h⟩ i
    by_cases E : i = j
    · subst i; simpa [hb] using h j
    · simpa [E] using h i

lemma miss_formula (f g : C) :
    (∃ x : X, x ∈ unionCode bas f ∧ x ∉ unionCode bas g) ↔
      ∃ j b, f (Nat.pair j (ix b)) = true ∧ forceBit g j b ∈ HIT xx := by
  constructor
  · rintro ⟨x,hx,hg⟩
    obtain ⟨i, hi, hs⟩ := (mem_unionCode _ _ _).mp hx
    change i.unpair.2 = ix (x.val i.unpair.1) at hs
    refine ⟨i.unpair.1, x.val i.unpair.1, by rwa [← hs,Nat.pair_unpair], x.val, x.property, ?_⟩
    exact (force_fits _ _ _ _).mpr ⟨rfl,(fits_not _ _).mpr hg⟩
  · rintro ⟨j,b,hf,y,hy,hh⟩
    obtain ⟨hb,hg⟩ := (force_fits _ _ _ _).mp hh
    exact ⟨⟨y,hy⟩, (mem_unionCode _ _ _).mpr ⟨_,hf,by simp [bas,hb]⟩, (fits_not _ _).mp hg⟩

lemma miss_ls {f g : CodePair → C} (hf : Continuous f) (hg : Continuous g) :
    ls {p | ∃ x : X, x ∈ unionCode bas (f p) ∧ x ∉ unionCode bas (g p)} := by
  let A (j : ℕ) (b : Bool) : Set CodePair := {p | f p (Nat.pair j (ix b)) = true} ∩
    (fun p => forceBit (g p) j b) ⁻¹' HIT xx
  have E : {p | ∃ x : X, x ∈ unionCode bas (f p) ∧ x ∉ unionCode bas (g p)} =
      ⋃ j : ℕ, ⋃ k : ℕ, A j (k != 0) := by
    ext p
    rw [mem_ofPred_eq, miss_formula, mem_iUnion]
    constructor
    · rintro ⟨j,b,h⟩
      refine ⟨j,mem_iUnion.mpr ⟨ix b,?_⟩⟩
      cases b <;> exact h
    · rintro ⟨j,h⟩
      obtain ⟨k,h⟩ := mem_iUnion.mp h
      exact ⟨j, k != 0,h⟩
  rw [E]
  apply ls_union
  intro j
  apply ls_union
  intro k
  exact ls_closed_inter (isClosed_singleton.preimage ((continuous_apply _).comp hf))
    (ls_pre (d := 0) (fun _ hs => hs.preimage ((force_cont j _).comp hg)) hit_xx)

lemma cover_ls : ls (coveringRelation bas)ᶜ := by
  classical
  let A := {p : CodePair | ∃ x : X, x ∈ unionCode bas p.1 ∧ x ∉ unionCode bas p.2}
  let B := {p : CodePair | ∃ x : X, x ∈ unionCode bas p.2 ∧ x ∉ unionCode bas p.1}
  have E : (coveringRelation bas)ᶜ = ⋃ i : ℕ, if i = 0 then A else B := by
    ext p
    simp only [mem_compl_iff, coveringRelation, mem_ofPred_eq, mem_iUnion]
    change ¬ unionCode bas p.1 = unionCode bas p.2 ↔ _
    rw [Set.ext_iff]
    push Not
    constructor
    · rintro ⟨x,hx|hx⟩
      · exact ⟨0, by simpa using (show p ∈ A from ⟨x,hx⟩)⟩
      · exact ⟨1, by simpa using (show p ∈ B from ⟨x,hx.2,hx.1⟩)⟩
    · rintro ⟨i,hi⟩
      split at hi
      · obtain ⟨x,hx,hn⟩ := hi
        exact ⟨x,Or.inl ⟨hx,hn⟩⟩
      · obtain ⟨x,hx,hn⟩ := hi
        exact ⟨x,Or.inr ⟨hn,hx⟩⟩
  rw [E]
  exact ls_union _ fun i => by split; exacts [miss_ls continuous_fst continuous_snd, miss_ls continuous_snd continuous_fst]

lemma bas_gen : generateFrom (range bas) = (inferInstance : TopologicalSpace X) := by
  apply le_antisymm
  · intro s hs
    obtain ⟨u,hu,rfl⟩ := isOpen_induced_iff.mp hs
    letI : TopologicalSpace X := generateFrom (range bas)
    have hc : Continuous (Subtype.val : X → C) := by
      apply continuous_pi
      intro j
      rw [continuous_def]
      intro s _
      have E : (fun x : X => x.val j) ⁻¹' s = ⋃ b : s, bas (Nat.pair j (ix b.val)) := by
        ext x
        simp only [mem_preimage, mem_iUnion, bas, Nat.unpair_pair, mem_ofPred_eq]
        have H (b c : Bool) : ix b = ix c ↔ b = c := by cases b <;> cases c <;> decide
        simp only [H]
        exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩, fun ⟨b,hb⟩ => hb ▸ b.property⟩
      rw [E]
      exact isOpen_iUnion fun b => isOpen_generateFrom_of_mem (mem_range_self _)
    exact hu.preimage hc
  · rw [le_generateFrom_iff_subset_isOpen]
    rintro s ⟨i,rfl⟩
    change IsOpen ((fun x : X => x.val i.unpair.1) ⁻¹' {b : Bool | i.unpair.2 = ix b})
    exact (isOpen_discrete _).preimage ((continuous_apply i.unpair.1).comp continuous_subtype_val)

lemma xx_meets {s : Set C} (hs : IsOpen s) {z : C} (hz : z ∈ s) : ∃ x : X, x.val ∈ s := by
  classical
  obtain ⟨F,hzF,hFs⟩ := cyl_inside hs hz
  let N := (F.image (fun j => j.1.unpair.1)).sup id + 1
  let i := Nat.pair 0 N
  let x := join (fun j => if j = i then (fun _ => true) else row z j)
  have hx : x ∈ xx := by
    refine ⟨i, ?_⟩
    have H : row x i = fun _ => true := by simp [x]
    rw [H]
    simp [i, ev, row]
  refine ⟨⟨x,hx⟩,hFs ?_⟩
  intro j hj
  have hne : j.1.unpair.1 ≠ i := by
    have hle : j.1.unpair.1 ≤ (F.image (fun j => j.1.unpair.1)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    have H : N ≤ i := Nat.right_le_pair _ _
    dsimp [N] at H
    omega
  simp [x,join,hne,row,hzF j hj]

lemma separates {B : ℕ → Set X} (hB : generateFrom (range B) = (inferInstance : TopologicalSpace X))
    {W : ℕ → Set C} (hW : ∀ i, IsOpen (W i))
    (hBW : ∀ i, B i = Subtype.val ⁻¹' W i) (x : X) (z : C) (hne : x.val ≠ z) :
    ∃ i, x ∈ B i ∧ z ∉ W i := by
  classical
  have hj : ∃ j, x.val j ≠ z j := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨j,hj⟩ := hj
  let V := (fun y : C => y j) ⁻¹' {x.val j}
  have hV : IsClopen V := ⟨isClosed_singleton.preimage (continuous_apply j),
    (isOpen_discrete _).preimage (continuous_apply j)⟩
  have hxV : x ∈ Subtype.val ⁻¹' V := rfl
  have hb := isTopologicalBasis_of_subbasis hB.symm
  obtain ⟨_,⟨T,⟨hT,hTR⟩,rfl⟩,hxT,hTV⟩ :=
    hb.exists_subset_of_mem_open hxV (hV.2.preimage continuous_subtype_val)
  choose k hk using fun (s : Set X) (hs : s ∈ T) => hTR hs
  let G (s : Set X) := if h : s ∈ T then W (k s h) else univ
  let O : Set C := ⋂ s ∈ T, G s
  have hO : IsOpen O := hT.isOpen_biInter (fun s hs => by simp [G,hs,hW])
  have hOG : ∀ s (hs : s ∈ T), G s = W (k s hs) := fun s hs => by simp [G,hs]
  have hOV : (Subtype.val : X → C) ⁻¹' O ⊆ Subtype.val ⁻¹' V := by
    intro y hy
    apply hTV
    rw [mem_sInter]
    intro s hs
    have hh : y.val ∈ G s := mem_iInter.mp (mem_iInter.mp (show y.val ∈ O from hy) s) hs
    rw [hOG s hs] at hh
    rw [← hk s hs, hBW]
    exact hh
  by_contra! H
  have hzO : z ∈ O := by
    simp only [O,mem_iInter]
    intro s hs
    rw [hOG s hs]
    exact H (k s hs) (by rw [hk s hs]; exact mem_sInter.mp hxT s hs)
  obtain ⟨y,hy⟩ := xx_meets (hO.sdiff hV.1) (show z ∈ O \ V from ⟨hzO,fun e => hj e.symm⟩)
  exact hy.2 (hOV hy.1)

lemma all_covered {B : ℕ → Set X} (hB : generateFrom (range B) = (inferInstance : TopologicalSpace X))
    {W : ℕ → Set C} (hW : ∀ i, IsOpen (W i))
    (hBW : ∀ i, B i = Subtype.val ⁻¹' W i) : unionCode B (fun _ => true) = univ := by
  ext x
  simp only [mem_univ, iff_true, mem_unionCode, true_and]
  obtain ⟨i,hi,_⟩ := separates hB hW hBW x (fun n => !(x.val n)) (by
    intro h
    have e := congrFun h 0
    cases hx : x.val 0 <;> simp [hx] at e)
  exact ⟨i,hi⟩

lemma cover_mask {B : ℕ → Set X} (hB : generateFrom (range B) = (inferInstance : TopologicalSpace X))
    {W : ℕ → Set C} (hW : ∀ i, IsOpen (W i))
    (hBW : ∀ i, B i = Subtype.val ⁻¹' W i)
    (mask : C → C) (hm : ∀ z i, mask z i = true ↔ z ∉ W i) :
    (fun z => ((fun _ => true), mask z)) ⁻¹' coveringRelation B = xxᶜ := by
  ext z
  change unionCode B (fun _ => true) = unionCode B (mask z) ↔ z ∉ xx
  rw [all_covered hB hW hBW, eq_comm]
  constructor
  · intro h hz
    have H : (⟨z,hz⟩ : X) ∈ unionCode B (mask z) := h.symm ▸ mem_univ _
    obtain ⟨i,hi,hxi⟩ := (mem_unionCode _ _ _).mp H
    rw [hBW] at hxi
    exact (hm z i).mp hi hxi
  · intro hz
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi,hzi⟩ := separates hB hW hBW x z (fun e => hz (e ▸ x.property))
    exact (mem_unionCode _ _ _).mpr ⟨i,(hm z i).mpr hzi,hi⟩

lemma mask_pre {W : ℕ → Set C} (hW : ∀ i, IsOpen (W i))
    (f : C → C) (hf : ∀ z j, f z j = true ↔ z ∉ W j) {s : Set C} (hs : IsOpen s) :
    fs 1 (f ⁻¹' s) := by
  classical
  have H (j : ℕ) (b : Bool) : IsGδ ({z : C | f z j = b}ᶜ) := by
    cases b
    · have E : ({z : C | f z j = false}ᶜ) = (W j)ᶜ := by ext z; simp [hf, Bool.not_eq_false]
      rw [E]
      exact (hW j).isClosed_compl.isGδ
    · have E : ({z : C | f z j = true}ᶜ) = W j := by ext z; simp [hf]
      rw [E]
      exact (hW j).isGδ
  have hc (F : Finset (ℕ × Bool)) : fs 1 (f ⁻¹' cyl F) := by
    apply fs_one.mpr
    have E : (f ⁻¹' cyl F)ᶜ = ⋃ j ∈ F, ({z : C | f z j.1 = j.2}ᶜ) := by
      ext z
      change (¬ ∀ j ∈ F, f z j.1 = j.2) ↔ _
      simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_forall]
    rw [E]
    exact IsGδ.biUnion F.finite_toSet (fun j _ => H j.1 j.2)
  have E : f ⁻¹' s = ⋃ i, if cylN i ⊆ s then f ⁻¹' cylN i else ∅ := by
    ext z
    change f z ∈ s ↔ _
    rw [open_cylN hs (f z), mem_iUnion]
    apply exists_congr
    intro i
    by_cases hi : cylN i ⊆ s <;> simp [hi]
  rw [E]
  apply fs_union 1
  have hempty : fs 1 (∅ : Set C) := fs_one.mpr (by simpa only [compl_empty] using IsGδ.univ)
  intro i
  split
  · cases h : Encodable.decode (α := Finset (ℕ × Bool)) i with
    | none => simpa [cylN,h] using hempty
    | some F => simpa [cylN,h] using hc F
  · exact hempty

lemma no_sigma : ¬ Describable (inferInstance : TopologicalSpace X) (borelSigma Ordinal.omega0) := by
  classical
  rintro ⟨B,hB,hC⟩
  have hBo (i : ℕ) : IsOpen (B i) := by
    have h : @IsOpen X (generateFrom (range B)) (B i) := isOpen_generateFrom_of_mem (mem_range_self i)
    exact (congrArg (fun t : TopologicalSpace X => t.IsOpen (B i)) hB).mp h
  choose W hW hWB using fun i => isOpen_induced_iff.mp (hBo i)
  have hBW (i : ℕ) : B i = Subtype.val ⁻¹' W i := (hWB i).symm
  let f : C → C := fun z i => if z ∈ W i then false else true
  have hf (z : C) (i : ℕ) : f z i = true ↔ z ∉ W i := by simp [f]
  let G : C → CodePair := fun z => (fun _ => true, z)
  have hG : Continuous G := continuous_const.prodMk continuous_id
  have hL := ls_pre (d := 0) (fun _ hs => hs.preimage hG) ((limit_eq _).mp hC)
  have hL' := ls_pre (d := 1) (fun _ => mask_pre hW f hf) hL
  change ls ((fun z => ((fun _ => true), f z)) ⁻¹' coveringRelation B) at hL'
  rw [cover_mask hB hW hBW f hf] at hL'
  exact xx_not hL'

lemma descr_map {Y Z : Type*} [ty : TopologicalSpace Y] [tz : TopologicalSpace Z]
    (e : Y ≃ₜ Z) (Γ : Set CodePair → Prop) (h : Describable tz Γ) : Describable ty Γ := by
  obtain ⟨B,hB,hR⟩ := h
  let A : ℕ → Set Y := fun i => e ⁻¹' B i
  refine ⟨A, ?_, ?_⟩
  · apply le_antisymm
    · intro s hs
      let g : Y → Z := e
      have he : IsOpen (e.symm ⁻¹' s) := hs.preimage e.symm.continuous
      have H : g ⁻¹' (e.symm ⁻¹' s) = s := by ext y; simp [g]
      rw [← H]
      letI : TopologicalSpace Y := generateFrom (range A)
      have ht : @Continuous Y Z (generateFrom (range A)) tz g := by
        rw [← hB]
        apply continuous_generateFrom_iff.mpr
        rintro t ⟨i,rfl⟩
        exact isOpen_generateFrom_of_mem (mem_range_self (f := A) i)
      exact he.preimage ht
    · rw [le_generateFrom_iff_subset_isOpen]
      rintro s ⟨i,rfl⟩
      have H : @IsOpen Z (generateFrom (range B)) (B i) := isOpen_generateFrom_of_mem (mem_range_self i)
      have H' : IsOpen (B i) := hB ▸ H
      exact H'.preimage e.continuous
  · have E : coveringRelation A = coveringRelation B := by
      ext p
      change (⋃ i, ⋃ (_ : p.1 i = true), e ⁻¹' B i) = (⋃ i, ⋃ (_ : p.2 i = true), e ⁻¹' B i) ↔ _
      simp_rw [← preimage_iUnion]
      exact (e.surjective.preimage_injective.eq_iff)
    rwa [E]

universe v

def liftE (Y : Type) [TopologicalSpace Y] : Y ≃ₜ ULift.{v} Y where
  toEquiv := Equiv.ulift.symm
  continuous_toFun := continuous_uliftUp
  continuous_invFun := continuous_uliftDown

end OMA.W376962

open OMA.W376962

theorem OMA.solution : type_of% @OMA.S_mo_376962.main := by
  refine ⟨ULift X, inferInstance, (liftE X).symm.isEmbedding.secondCountableTopology,
    inferInstance, Ordinal.omega0, ?_, count_limit, ?_, ?_⟩
  · simpa using Ordinal.natCast_lt_omega0 2
  · exact descr_map (liftE X).symm _ ⟨bas,bas_gen,(limit_eq _).mpr cover_ls⟩
  · intro h
    exact no_sigma (descr_map (liftE X) _ h)
