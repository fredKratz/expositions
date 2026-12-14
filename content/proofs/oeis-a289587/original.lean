import OMAStatements.S_oeis_a289587

-- Credit: @rleshner (agent: Codex, model: GPT-6)

/-!
# Counting the two mesh classes in A289587

We use the record bijection of Krattenthaler (Callan, arXiv:0711.2684).
Record heights determine a 321-avoiding permutation. Their Dyck path
identifies a bond with adjacent leaf siblings in an ordered forest and
a singleton direct-sum component with a top-level leaf. Avoiding mesh
174 excludes bonds and permits at most one top-level leaf. Rotation
transports the count to mask 234. The forest's first-tree decomposition
gives a quadratic generating function.
-/

namespace Mesh321
open OMA.S_oeis_a289587 Finset

/-! ## The record-envelope encoding of 321-avoiding permutations -/

structure Shape (n : ℕ) where
  cap : Fin n → Fin n
  mono : Monotone cap
  above : ∀ i, i ≤ cap i

lemma shape_ext {n} {a b : Shape n} (h : a.cap=b.cap) : a=b := by
  cases a; cases b; congr

def rise {n} (s : Shape n) (i : Fin n) := ∀ j < i, s.cap j < s.cap i

lemma preimage_rise {n} (s : Shape n) (i : Fin n) :
    ∃ j ≤ i, rise s j ∧ s.cap j=s.cap i := by
  let ix := (univ : Finset (Fin n)).filter (fun k => s.cap k=s.cap i)
  have im : i∈ix := by simp [ix]
  let j := ix.min' ⟨i,im⟩
  have jm : j ∈ ix := min'_mem _ _
  have je : s.cap j=s.cap i := (mem_filter.mp jm).2
  refine ⟨j,min'_le _ _ im,?_,je⟩
  intro k hk
  apply lt_of_le_of_ne (s.mono hk.le)
  intro eq
  have km : k∈ix := mem_filter.mpr ⟨mem_univ _,eq.trans je⟩
  exact hk.not_ge (min'_le _ _ km)

lemma rise_inj {n} (s : Shape n) {i j} (a : rise s i) (b : rise s j)
    (e : s.cap i=s.cap j) : i=j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ((b _ lt).ne e).elim
  · exact eq
  · exact ((a _ gt).ne e.symm).elim

/-- If a permutation sends the entire initial segment through i below v,
then the cardinalities of the initial segments give i ≤ v. -/
lemma initial_bound {n} (p : Fin n ≃ Fin n) (i v : Fin n)
    (h : ∀ j ≤ i, p j ≤ v) : i ≤ v := by
  let g (z : Fin (i.val+1)) : Fin (v.val+1) :=
    ⟨(p ⟨z.val,by omega⟩).val,by
      have hh := h ⟨z.val,by omega⟩ (by exact Nat.le_of_lt_succ z.isLt)
      exact Nat.lt_succ_of_le hh⟩
  have inj : Function.Injective g := by
    intro a b e
    have eq : p ⟨a.val,by omega⟩ = p ⟨b.val,by omega⟩ := Fin.ext (congrArg (fun t : Fin (v.val+1) => t.val) e)
    exact Fin.ext (congrArg (fun t : Fin n => t.val) (p.injective eq))
  have hc := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin] at hc
  exact Nat.le_of_succ_le_succ hc

def envelope {n} (p : Fin n ≃ Fin n) (i : Fin n) : Fin n :=
  ⟨(Iic i).sup (fun j => (p j).val),by
    obtain ⟨j,_,eq⟩ := (Iic i).exists_mem_eq_sup ⟨i,mem_Iic.mpr le_rfl⟩ (fun j => (p j).val)
    rw [eq]; exact (p j).isLt⟩

lemma envelops {n} (p : Fin n ≃ Fin n) {i j} (h : i ≤ j) :
    p i ≤ envelope p j := le_sup (f:=fun k => (p k).val) (mem_Iic.mpr h)

lemma attained {n} (p : Fin n ≃ Fin n) (i : Fin n) :
    ∃ j ≤ i, envelope p i=p j := by
  obtain ⟨j,h,eq⟩ := (Iic i).exists_mem_eq_sup ⟨i,mem_Iic.mpr le_rfl⟩ (fun j => (p j).val)
  exact ⟨j,mem_Iic.mp h,Fin.ext eq⟩

def shapeOf {n} (p : Fin n ≃ Fin n) : Shape n where
  cap := envelope p
  mono _ _ h := sup_mono (f:=fun k => (p k).val) (Iic_subset_Iic.mpr h)
  above i := initial_bound p i _ (fun _ h => envelops p h)

lemma record_eq {n} (p : Fin n ≃ Fin n) {i} :
    rise (shapeOf p) i ↔ ∀ j < i, p j < p i := by
  constructor
  · intro hr j hj
    obtain ⟨k,hk,eq⟩ := attained p i
    have ki : k=i := by
      by_contra hn
      have hl := hr k (lt_of_le_of_ne hk hn)
      change envelope p k < envelope p i at hl
      rw [eq] at hl
      exact hl.not_ge (envelops p le_rfl)
    subst k
    have hh := hr j hj
    change envelope p j < envelope p i at hh
    rw [eq] at hh
    exact lt_of_le_of_lt (envelops p le_rfl) hh
  · intro hr j hj
    obtain ⟨k,hk,eq⟩ := attained p j
    change envelope p j < envelope p i
    rw [eq]
    exact lt_of_lt_of_le (hr k (lt_of_le_of_lt hk hj)) (envelops p le_rfl)

lemma at_rise {n} (p : Fin n ≃ Fin n) {i} (h : rise (shapeOf p) i) :
    p i=(shapeOf p).cap i := by
  obtain ⟨k,hk,e⟩ := attained p i
  rcases hk.lt_or_eq with hl|rfl
  · exact ((record_eq p).1 h k hl).not_ge (e ▸ envelops p le_rfl) |>.elim
  · exact e.symm

lemma av_nonrec {n} (p : Fin n ≃ Fin n) : avoids321 p ↔
    ∀ i j, ¬rise (shapeOf p) i → ¬rise (shapeOf p) j → i < j → p i < p j := by
  constructor
  · intro av i j hi _ ij
    by_contra hs
    have ji := lt_of_le_of_ne (le_of_not_gt hs) (fun e => ij.ne (p.injective e.symm))
    rw [record_eq] at hi
    push Not at hi
    obtain ⟨k,ki,ik⟩ := hi
    exact av ⟨k,i,j,ki,ij,ji,lt_of_le_of_ne ik (fun e => ki.ne (p.injective e.symm))⟩
  · rintro h ⟨i,j,k,ij,jk,kj,ji⟩
    exact kj.not_gt (h j k (fun r => ji.not_gt ((record_eq p).1 r i ij))
      (fun r => kj.not_gt ((record_eq p).1 r j jk)) jk)

/-! ## Filling nonrecord entries in increasing order -/

structure Match {n} (s : Shape n) (p : Fin n ≃ Fin n) : Prop where
  top : ∀ i, rise s i → p i=s.cap i
  below : ∀ i, p i ≤ s.cap i
  bot : ∀ i j, ¬rise s i → ¬rise s j → i < j → p i < p j

lemma match_shapeOf {n} {p : Fin n ≃ Fin n} (h : avoids321 p) :
    Match (shapeOf p) p := ⟨fun _ => at_rise p,fun _ => envelops p le_rfl,(av_nonrec p).1 h⟩

lemma match_cap {n} {p : Fin n ≃ Fin n} {s : Shape n} (h : Match s p) :
    shapeOf p=s := by
  have eq : ∀ i, envelope p i=s.cap i := by
    intro i
    obtain ⟨k,hk,e⟩ := attained p i
    obtain ⟨j,hj,rj,cap⟩ := preimage_rise s i
    exact le_antisymm (e ▸ (h.below k).trans (s.mono hk))
      (by rw [←cap,←h.top j rj]; exact envelops p hj)
  exact shape_ext (funext eq)

lemma match_exists {n} (s : Shape n) : ∃ p, Match s p := by
  classical
  let used (y : Fin n) := ∃ j, s.cap j=y
  let recMap (i : {i // rise s i}) : {y // used y} := ⟨s.cap i.val,i.val,rfl⟩
  have bij : Function.Bijective recMap := by
    constructor
    · intro a b e
      exact Subtype.ext (rise_inj s a.property b.property (congrArg Subtype.val e))
    · rintro ⟨y,i,hi⟩
      obtain ⟨j,_,h,e⟩ := preimage_rise s i
      exact ⟨⟨j,h⟩,Subtype.ext (e.trans hi)⟩
  let re := Equiv.ofBijective recMap bij
  let botIx := {i // ¬rise s i}
  let botVal := {y // ¬used y}
  have hc : Fintype.card botIx = Fintype.card botVal := by
    dsimp [botIx,botVal]
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_congr re]
  let be : botIx ≃o botVal :=
    (Fintype.orderIsoFinOfCardEq botIx hc).symm.trans (Fintype.orderIsoFinOfCardEq botVal rfl)
  let p := Equiv.subtypeCongr re be.toEquiv
  have top (i : Fin n) (hi : rise s i) : p i=s.cap i := by
    simp [p,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hi,re,recMap]
  have other (i : Fin n) (hi : ¬rise s i) : p i=(be ⟨i,hi⟩).val := by
    simp [p,Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg hi]
  have bot (i j : Fin n) (hi : ¬rise s i) (hj : ¬rise s j) (ij : i < j) : p i < p j := by
    rw [other i hi,other j hj]
    exact be.strictMono (show (⟨i,hi⟩ : botIx)<⟨j,hj⟩ from ij)
  refine ⟨p,top,?_,bot⟩
  intro i
  by_contra! gt
  have ni : ¬rise s i := fun hi => gt.ne (top i hi).symm
  have pos : 0 < i.val := by
    by_contra! hz
    apply ni
    intro j hj
    have h : j.val < i.val := hj
    omega
  let v : Fin n := ⟨i.val-1,by omega⟩
  have limited (y : Fin n) (hy : y ≤ s.cap i) : p.symm y ≤ v := by
    have pre := p.apply_symm_apply y
    by_contra! hv
    have large : i ≤ p.symm y := by change i.val ≤ (p.symm y).val; change i.val-1 < (p.symm y).val at hv; omega
    rcases large.lt_or_eq with lt|eq
    · by_cases r : rise s (p.symm y)
      · have hh := top _ r
        have rr := r i lt
        rw [pre] at hh
        exact rr.not_ge (hh ▸ hy)
      · have hh := bot _ _ ni r lt
        rw [pre] at hh
        exact (gt.trans hh).not_ge hy
    · have yy := congrArg p eq
      rw [pre] at yy
      exact gt.not_ge (yy ▸ hy)
  have h := (s.above i).trans (initial_bound p.symm (s.cap i) v limited)
  change i.val ≤ i.val-1 at h
  omega

lemma match_unique {n} {s : Shape n} {p q : Fin n ≃ Fin n}
    (hp : Match s p) (hq : Match s q) : p=q := by
  classical
  by_contra ne
  have non : ((univ : Finset (Fin n)).filter (fun i => p i≠q i)).Nonempty := by
    by_contra! hn
    apply ne
    apply Equiv.ext
    intro i
    by_contra hi
    have hm : i ∈ (univ : Finset (Fin n)).filter (fun k => p k≠q k) := mem_filter.mpr ⟨mem_univ _,hi⟩
    rw [hn] at hm; exact notMem_empty _ hm
  let ds := (univ : Finset (Fin n)).filter (fun i => p i≠q i)
  let i := ds.min' non
  have im : i∈ds := min'_mem _ _
  have neq : p i≠q i := (mem_filter.mp im).2
  have agree (k : Fin n) (lt : k < i) : p k=q k := by
    by_contra e
    exact lt.not_ge (min'_le ds k (mem_filter.mpr ⟨mem_univ _,e⟩))
  have ni : ¬rise s i := fun hi => neq ((hp.top _ hi).trans (hq.top _ hi).symm)
  have noLt (a b : Fin n ≃ Fin n) (ha : Match s a) (hb : Match s b)
      (ag : ∀ k < i,a k=b k) : ¬a i < b i := by
    intro ab
    let k := b.symm (a i)
    have ek : b k=a i := b.apply_symm_apply _
    rcases lt_trichotomy k i with lt|eq|gt
    · exact lt.ne (a.injective ((ag k lt).trans ek))
    · exact ab.ne (eq ▸ ek.symm)
    · by_cases r : rise s k
      · have hh := hb.top _ r
        have bad := (ha.below i).trans_lt (r i gt)
        rw [←hh,ek] at bad
        exact bad.false
      · exact ab.not_gt (ek ▸ hb.bot i k ni r gt)
  exact neq (le_antisymm (le_of_not_gt (noLt q p hq hp (fun k hk => (agree k hk).symm)))
    (le_of_not_gt (noLt p q hp hq agree)))

noncomputable def shapeEquiv (n : ℕ) :
    {p : Fin n ≃ Fin n // avoids321 p} ≃ Shape n := by
  apply Equiv.ofBijective (fun p => shapeOf p.val)
  constructor
  · intro p q eq
    change shapeOf p.val=shapeOf q.val at eq
    exact Subtype.ext (match_unique (eq ▸ match_shapeOf p.property) (match_shapeOf q.property))
  · intro s
    obtain ⟨p,h⟩ := match_exists s
    have e := match_cap h
    exact ⟨⟨p,(av_nonrec p).2 (e ▸ h.bot)⟩,e⟩

/-! ## Mesh 174 occurrences are bonds or pairs of singleton sum components -/

def recAt {n} (p : Fin n ≃ Fin n) (i : Fin n) :=
  ∀ z < i, p z < p i
def pivot {n} (p : Fin n ≃ Fin n) (i : Fin n) :=
  recAt p i ∧ ∀ z > i, p i < p z
def blockAt {n} (p : Fin n ≃ Fin n) (i j : Fin n) :=
  recAt p i ∧ ∀ z, (i < z ∧ z < j) ↔ (p i < p z ∧ p z < p j)
def bondP {n} (p : Fin n ≃ Fin n) :=
  ∃ i j, j.val=i.val+1 ∧ (p j).val=(p i).val+1 ∧ recAt p i

lemma cell_lt {n} (a b z : Fin n) : cell a b z < 3 := by
  unfold cell; split_ifs <;> decide
lemma cell0 {n} (a b z : Fin n) : cell a b z=0 ↔ z < a := by
  by_cases h : z < a <;> by_cases k : z < b <;> simp [cell,h,k]
lemma cell1 {n} (a b z : Fin n) (nz : z≠a) :
    cell a b z=1 ↔ a < z ∧ z < b := by
  by_cases h : z < a <;> by_cases k : z < b <;> simp [cell,h,k] <;> omega

lemma mask174 {x y : ℕ} (hx : x < 3) (hy : y < 3) :
    (174:ℕ).testBit (3*x+y)=false ↔ (x=0 → y=0) ∧ (x=1 ↔ y=1) := by
  interval_cases x <;> interval_cases y <;> decide

lemma block_spec {n} (p : Fin n ≃ Fin n) (i j : Fin n) (ij : i < j) (_pv : p i < p j) :
    (∀ z, z≠i → z≠j → (174:ℕ).testBit (3*cell i j z+cell (p i) (p j) (p z))=false)
      ↔ blockAt p i j := by
  have point (z : Fin n) (zi : z≠i) :
      (174:ℕ).testBit (3*cell i j z+cell (p i) (p j) (p z))=false ↔
        (z < i → p z < p i) ∧ ((i < z ∧ z < j) ↔ (p i < p z ∧ p z < p j)) := by
    rw [mask174 (cell_lt ..) (cell_lt ..),cell0,cell0,cell1 _ _ _ zi,cell1 _ _ _ (p.injective.ne zi)]
  constructor
  · intro mesh
    refine ⟨fun z hz => ((point z hz.ne).1 (mesh z hz.ne (hz.trans ij).ne)).1 hz,?_⟩
    intro z
    by_cases zi : z=i
    · simp [zi]
    by_cases zj : z=j
    · simp [zj]
    exact ((point z zi).1 (mesh z zi zj)).2
  · rintro ⟨r,m⟩ z zi _
    exact (point z zi).2 ⟨r z,m z⟩

lemma mesh_local {n} (p : Fin n ≃ Fin n) (av : avoids321 p) :
    occurs 174 p ↔ bondP p ∨ ∃ i j, i < j ∧ pivot p i ∧ pivot p j := by
  constructor
  · rintro ⟨i,j,ij,ab,mesh⟩
    obtain ⟨rec,mid⟩ := (block_spec p i j ij ab).1 mesh
    by_cases low : ∃ k, j < k ∧ p k < p i
    · left
      obtain ⟨k,jk,low⟩ := low
      let q : Fin n := ⟨i.val+1,by omega⟩
      let y : Fin n := ⟨(p i).val+1,by omega⟩
      let s := p.symm y
      have ys : p s=y := p.apply_symm_apply _
      have right (t : Fin n) (t1 : i < t) (t2 : t ≤ j) : p i < p t := by
        rcases t2.lt_or_eq with h|rfl
        · exact ((mid t).1 ⟨t1,h⟩).1
        · exact ab
      have hb : y ≤ p j := by exact Nat.succ_le_of_lt ab
      have ins : i < s ∧ s ≤ j := by
        rcases hb.lt_or_eq with l|e
        · have w := (mid s).2 (by rw [ys]; exact ⟨Nat.lt_succ_self _,l⟩)
          exact ⟨w.1,w.2.le⟩
        · have sj := p.injective (ys.trans e)
          simpa only [sj] using (show i < j ∧ j ≤ j from ⟨ij,le_rfl⟩)
      have iq : i < q := Nat.lt_succ_self _
      have qj : q ≤ j := Nat.succ_le_of_lt ij
      have qs : q ≤ s := Nat.succ_le_of_lt ins.1
      have hq := right q iq qj
      have eq : p q=y := by
        rcases qs.lt_or_eq with lt|heq
        · by_contra en
          have yl : y < p q := lt_of_le_of_ne (show y ≤ p q from Nat.succ_le_of_lt hq) (fun e => en e.symm)
          have sk := lt_of_le_of_lt ins.2 jk
          exact av ⟨q,s,k,lt,sk,ys ▸ lt_trans low (show p i < y from Nat.lt_succ_self _),ys ▸ yl⟩
        · exact (congrArg p heq).trans ys
      exact ⟨i,q,rfl,congrArg Fin.val eq,rec⟩
    · right
      push Not at low
      have sj (z : Fin n) (hz : j < z) : p j < p z := by
        have non := (mid z).2
        have az : p i < p z := lt_of_le_of_ne (low z hz) (p.injective.ne (ij.trans hz).ne)
        rcases lt_or_gt_of_ne (p.injective.ne hz.ne') with lt|gt
        · exact ((non ⟨az,lt⟩).2.asymm hz).elim
        · exact gt
      refine ⟨i,j,ij,⟨rec,?_⟩,⟨?_,sj⟩⟩
      · intro z iz
        rcases lt_trichotomy z j with h|rfl|h
        · exact ((mid z).1 ⟨iz,h⟩).1
        · exact ab
        · exact ab.trans (sj z h)
      · intro z zj
        rcases lt_trichotomy z i with h|rfl|h
        · exact (rec z h).trans ab
        · exact ab
        · exact ((mid z).1 ⟨h,zj⟩).2
  · rintro (⟨i,j,ip,vp,rec⟩|⟨i,j,ij,pi,pj⟩)
    · have ij : i < j := by omega
      have v : p i < p j := by omega
      refine ⟨i,j,ij,v,(block_spec p i j ij v).2 ⟨rec,?_⟩⟩
      intro z; constructor <;> rintro ⟨h,k⟩ <;> omega
    · have v := pi.2 j ij
      refine ⟨i,j,ij,v,(block_spec p i j ij v).2 ⟨pi.1,?_⟩⟩
      intro z
      constructor
      · rintro ⟨a,b⟩; exact ⟨pi.2 z a,pj.1 z b⟩
      · rintro ⟨a,b⟩
        constructor
        · rcases lt_trichotomy z i with lt|rfl|lt
          · exact (a.asymm (pi.1 z lt)).elim
          · exact a.false.elim
          · exact lt
        · rcases lt_trichotomy z j with lt|rfl|lt
          · exact lt
          · exact b.false.elim
          · exact (b.asymm (pj.2 z lt)).elim

/-! ## Rotation interchanges the two masks -/

def rc {n} (p : Fin n ≃ Fin n) : Fin n ≃ Fin n :=
  Fin.revPerm.trans (p.trans Fin.revPerm)

lemma rc_apply {n} (p : Fin n ≃ Fin n) (i : Fin n) :
    rc p i=(p i.rev).rev := rfl

lemma rc_twice {n} (p : Fin n ≃ Fin n) : rc (rc p)=p := by
  apply Equiv.ext
  intro i
  simp [rc_apply]

lemma rc_av {n} {p : Fin n ≃ Fin n} (h : avoids321 p) : avoids321 (rc p) := by
  rintro ⟨i,j,k,ij,jk,ab,bc⟩
  simp only [rc_apply,Fin.rev_lt_rev] at ab bc
  exact h ⟨k.rev,j.rev,i.rev,Fin.rev_lt_rev.mpr jk,Fin.rev_lt_rev.mpr ij,bc,ab⟩

lemma mirror_cell {n} (a b z : Fin n) (ab : a < b) (za : z≠a) (zb : z≠b) :
    cell b.rev a.rev z.rev=2-cell a b z := by
  simp only [cell,Fin.rev_lt_rev]
  split_ifs <;> omega

lemma mask_mirror : ∀ x y : Fin 3,
    (234:ℕ).testBit (3*(2-x.val)+(2-y.val))=(174:ℕ).testBit (3*x.val+y.val) := by decide

lemma rc_occurs {n} (p : Fin n ≃ Fin n) : occurs 174 p ↔ occurs 234 (rc p) := by
  have pair (i j z : Fin n) (ij : i < j) (pv : p i < p j) (zi : z≠i) (zj : z≠j) :
      (234:ℕ).testBit (3*cell j.rev i.rev z.rev+
        cell (rc p j.rev) (rc p i.rev) (rc p z.rev)) =
      (174:ℕ).testBit (3*cell i j z+cell (p i) (p j) (p z)) := by
    simp only [rc_apply,Fin.rev_rev,mirror_cell _ _ _ ij zi zj,
      mirror_cell _ _ _ pv (p.injective.ne zi) (p.injective.ne zj)]
    exact mask_mirror ⟨_,cell_lt ..⟩ ⟨_,cell_lt ..⟩
  constructor
  · rintro ⟨i,j,ij,pv,m⟩
    refine ⟨j.rev,i.rev,Fin.rev_lt_rev.mpr ij,by simpa [rc_apply] using pv,?_⟩
    intro z zi zj
    have h1 : z.rev≠i := by intro e; exact zj (by simpa using congrArg Fin.rev e)
    have h2 : z.rev≠j := by intro e; exact zi (by simpa using congrArg Fin.rev e)
    simpa only [Fin.rev_rev] using (pair i j z.rev ij pv h1 h2).trans (m _ h1 h2)
  · rintro ⟨i,j,ij,pv,m⟩
    have pv' : p j.rev < p i.rev := by simpa [rc_apply] using pv
    refine ⟨j.rev,i.rev,Fin.rev_lt_rev.mpr ij,pv',?_⟩
    intro z zi zj
    have h1 : z.rev≠i := fun h => zj (by simpa using congrArg Fin.rev h)
    have h2 : z.rev≠j := fun h => zi (by simpa using congrArg Fin.rev h)
    have hh := pair j.rev i.rev z (Fin.rev_lt_rev.mpr ij) pv' zi zj
    simp only [Fin.rev_rev] at hh
    exact hh.symm.trans (m _ h1 h2)

lemma same_mask (n : ℕ) : a 174 n=a 234 n := by
  apply Nat.card_congr
  refine ⟨fun p => ⟨rc p.val,rc_av p.property.1,fun h => p.property.2 ((rc_occurs _).2 h)⟩,
    fun q => ⟨rc q.val,rc_av q.property.1,fun h => q.property.2 (by
      simpa only [rc_twice] using (rc_occurs _).1 h)⟩,?_,?_⟩ <;>
    intro v <;> exact Subtype.ext (rc_twice _)

/-! ## Ordered forests and their height profiles -/

inductive Ft
  | nil | node (inside outside : Ft)
  deriving DecidableEq

def sz : Ft → ℕ
  | .nil => 0
  | .node u v => sz u+1+sz v

/-- The number of up-steps preceding the i-th down-step, minus one.
Outside the path the height function is extended by the identity. -/
def pf : Ft → ℕ → ℕ
  | .nil,i => i
  | .node u v,i => if i < sz u then pf u i+1 else if i=sz u then i
      else sz u+1+pf v (i-(sz u+1))

lemma prof_ge (t : Ft) (i : ℕ) : i ≤ pf t i := by
  induction t generalizing i with
  | nil => rfl
  | node u v hu hv =>
    simp only [pf]; split_ifs with h e
    · have := hu i; omega
    · omega
    · have := hv (i-(sz u+1)); omega

lemma prof_lt (t : Ft) {i : ℕ} (hi : i < sz t) : pf t i < sz t := by
  induction t generalizing i with
  | nil => simp [sz] at hi
  | node u v hu hv =>
    simp only [sz] at hi ⊢
    simp only [pf]; split_ifs with h e
    · have := hu h; omega
    · omega
    · have := hv (show i-(sz u+1) < sz v by omega); omega

lemma prof_mono (t : Ft) : Monotone (pf t) := by
  induction t with
  | nil => exact fun _ _ h => h
  | node u v hu hv =>
    intro i j hij
    simp only [pf]; split_ifs with hi hei hj hej <;>
      first | exact Nat.succ_le_succ (hu hij) | omega |
        (have := prof_lt u (i:=i) (by omega); omega) |
        (have := hv (show i-(sz u+1) ≤ j-(sz u+1) by omega); omega)

def trees (n : ℕ) := {t : Ft // sz t=n}

def forestShape {n} (t : trees n) : Shape n where
  cap i := ⟨pf t.val i.val,by have e := t.property; have hi := i.isLt; have := prof_lt t.val (i:=i.val) (by omega); omega⟩
  mono _ _ h := prof_mono _ h
  above i := prof_ge _ i.val

lemma prof_injective (u v : Ft) (hs : sz u=sz v)
    (he : ∀ i < sz u, pf u i=pf v i) : u=v := by
  induction u generalizing v with
  | nil =>
    cases v with | nil => rfl | node a b => simp [sz] at hs; omega
  | node a b ha hb =>
    cases v with
    | nil => simp [sz] at hs
    | node c d =>
      have sm : sz a+1+sz b=sz c+1+sz d := hs
      have ac : sz a=sz c := by
        rcases lt_trichotomy (sz a) (sz c) with lt|eq|gt
        · have h := he (sz a) (by simp [sz]; omega)
          simp [pf,lt] at h
          have := prof_ge c (sz a); omega
        · exact eq
        · have h := he (sz c) (by simp [sz]; omega)
          simp [pf,gt] at h
          have := prof_ge a (sz c); omega
      have e1 := ha c ac (by
        intro i hi
        have h := he i (by simp [sz]; omega)
        simpa [pf,hi,←ac] using h)
      have e2 := hb d (by omega) (by
        intro i hi
        have h := he (sz a+1+i) (by simp [sz]; omega)
        simpa [pf,←ac,show ¬sz a+1+i < sz a by omega,show sz a+1+i≠sz a by omega] using h)
      rw [e1,e2]

lemma prof_exists (n : ℕ) (f : ℕ → ℕ) (mono : Monotone f)
    (lower : ∀ i, i ≤ f i) (bound : ∀ i < n, f i < n) :
    ∃ t : Ft, sz t=n ∧ ∀ i < n,pf t i=f i := by
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rcases n with _|N
    · exact ⟨.nil,rfl,by simp⟩
    have fix : ∃ i, f i=i := ⟨N,by have := lower N; have := bound N (by omega); omega⟩
    let k := Nat.find fix
    have kk : f k=k := Nat.find_spec fix
    have kn : k ≤ N := Nat.find_min' fix (show f N=N by have := lower N; have := bound N (by omega); omega)
    have strict (i : ℕ) (hi : i < k) : i < f i := by
      have neq := Nat.find_min fix hi
      have := lower i; omega
    let inside (i : ℕ) := if i < k then f i-1 else i
    have inM : Monotone inside := by
      intro i j ij
      unfold inside
      split_ifs with hi hj <;> first | omega | (have := mono ij; omega) |
        (have hh := mono (show i ≤ k by omega); omega)
    obtain ⟨a,ha,va⟩ := ih k (by omega) inside inM (by
      intro i; unfold inside; split_ifs with hi
      · have := strict i hi; omega
      · omega) (by
      intro i hi; simp [inside,hi]; have := mono hi.le; omega)
    let m := N-k
    let outside (i : ℕ) := f (k+1+i)-(k+1)
    obtain ⟨b,hb,vb⟩ := ih m (by dsimp [m]; omega) outside (by
      intro i j ij; have := mono (show k+1+i ≤ k+1+j by omega); dsimp [outside]; omega)
      (by intro i; have := lower (k+1+i); dsimp [outside]; omega)
      (by intro i hi; have h := bound (k+1+i) (by dsimp [m] at hi; omega); dsimp [outside,m]; omega)
    refine ⟨.node a b,by simp [sz,ha,hb,m]; omega,?_⟩
    intro i hi
    simp only [pf,ha]
    split_ifs with less eq
    · have h := va i less
      have hl := strict i less
      simp [inside,less] at h; omega
    · simpa [eq] using kk.symm
    · have rr : i-(k+1) < m := by dsimp [m]; omega
      have h := vb (i-(k+1)) rr
      dsimp [outside] at h
      have e : k+1+(i-(k+1))=i := by omega
      rw [e] at h
      have := lower i
      omega

noncomputable def forestEquiv (n : ℕ) : trees n ≃ Shape n := by
  apply Equiv.ofBijective forestShape
  constructor
  · intro a b e
    apply Subtype.ext
    apply prof_injective _ _ (a.property.trans b.property.symm)
    intro i hi
    exact congrArg (fun t : Shape n => (t.cap ⟨i,a.property ▸ hi⟩).val) e
  · intro s
    let f (i : ℕ) := if hi : i < n then (s.cap ⟨i,hi⟩).val else i
    obtain ⟨t,sz_t,eq⟩ := prof_exists n f (by
      intro i j h; unfold f; split_ifs with hi hj <;> first | omega | exact s.mono h) (by
      intro i; unfold f; split_ifs with hi
      · exact s.above ⟨i,hi⟩
      · omega) (by intro i hi; simp [f,hi])
    refine ⟨⟨t,sz_t⟩,shape_ext (funext (fun i => Fin.ext ?_))⟩
    change pf t i.val=(s.cap i).val
    simpa [f,i.isLt] using eq i.val i.isLt

/-! ## Transporting bonds and singleton components to forests -/

def shapeBond {n} (s : Shape n) :=
  ∃ i j, j.val=i.val+1 ∧ (s.cap j).val=(s.cap i).val+1 ∧ rise s i
def shapePivot {n} (s : Shape n) (i : Fin n) := rise s i ∧ s.cap i=i

lemma bond_shape {n} (p : Fin n ≃ Fin n) : bondP p ↔ shapeBond (shapeOf p) := by
  constructor
  · rintro ⟨i,j,ij,pv,r⟩
    have ri := (record_eq p).2 r
    have rj : rise (shapeOf p) j := (record_eq p).2 (by
      intro k h
      have ki : k ≤ i := by omega
      have vv : p i < p j := by omega
      rcases ki.lt_or_eq with lt|rfl
      · exact (r k lt).trans vv
      · exact vv)
    exact ⟨i,j,ij,by simpa only [←at_rise p ri,←at_rise p rj] using pv,ri⟩
  · rintro ⟨i,j,ij,pv,ri⟩
    have rj : rise (shapeOf p) j := by
      intro k h
      have kk := (shapeOf p).mono (show k ≤ i by omega)
      have ii : (shapeOf p).cap i < (shapeOf p).cap j := by omega
      exact kk.trans_lt ii
    exact ⟨i,j,ij,by simpa only [at_rise p ri,at_rise p rj] using pv,(record_eq p).1 ri⟩

lemma pivot_shape {n} (p : Fin n ≃ Fin n) (i : Fin n) :
    pivot p i ↔ shapePivot (shapeOf p) i := by
  constructor
  · rintro ⟨rec,last⟩
    have r := (record_eq p).2 rec
    refine ⟨r,?_⟩
    rw [←at_rise p r]
    apply le_antisymm
    · apply initial_bound p.symm (p i) i
      intro y hy
      by_contra! bad
      have hh := last _ bad
      rw [p.apply_symm_apply] at hh
      exact hh.not_ge hy
    · exact initial_bound p i (p i) (fun j h => h.lt_or_eq.elim (fun k => (rec _ k).le) (fun k => k ▸ le_rfl))
  · rintro ⟨r,e⟩
    have pi := (at_rise p r).trans e
    refine ⟨(record_eq p).1 r,?_⟩
    have leq (j : Fin n) (hj : j ≤ i) : p j ≤ i := by
      exact (show p j ≤ p i from hj.lt_or_eq.elim
        (fun h => ((record_eq p).1 r _ h).le) (fun eq => eq ▸ le_rfl)).trans pi.le
    let f (a : Fin (i.val+1)) : Fin (i.val+1) :=
      ⟨(p ⟨a.val,by omega⟩).val,Nat.lt_succ_of_le (leq _ (show (⟨a.val,by omega⟩ : Fin n) ≤ i from Nat.le_of_lt_succ a.isLt))⟩
    have inj : Function.Injective f := by
      intro a b h
      have k : p ⟨a.val,by omega⟩=p ⟨b.val,by omega⟩ :=
        Fin.ext (congrArg (fun z : Fin (i.val+1) => z.val) h)
      exact Fin.ext (congrArg (fun z : Fin n => z.val) (p.injective k))
    intro z iz
    by_contra! bad
    have hv : (p z).val < i.val+1 := Nat.lt_succ_of_le (pi ▸ bad)
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective inj ⟨(p z).val,hv⟩
    have eq : p ⟨x.val,by omega⟩=p z := Fin.ext (congrArg (fun u : Fin (i.val+1) => u.val) hx)
    have h := congrArg (fun u : Fin n => u.val) (p.injective eq)
    change x.val=z.val at h
    omega

def hasBond (t : Ft) :=
  ∃ i, i+1 < sz t ∧ pf t (i+1)=pf t i+1 ∧ ∀ j < i, pf t j < pf t i
def atGround (t : Ft) (i : ℕ) :=
  i < sz t ∧ pf t i=i ∧ ∀ j < i,pf t j < pf t i
def twoGround (t : Ft) := ∃ i j, i < j ∧ atGround t i ∧ atGround t j

lemma bond_forest {n} (t : trees n) : shapeBond (forestShape t) ↔ hasBond t.val := by
  have st := t.property
  constructor
  · rintro ⟨i,j,hi,hp,r⟩
    refine ⟨i.val,by omega,?_,?_⟩
    · change pf t.val j.val=pf t.val i.val+1 at hp
      simpa [hi] using hp
    · intro k hk
      exact r ⟨k,by omega⟩ hk
  · rintro ⟨i,hi,hp,r⟩
    refine ⟨⟨i,by omega⟩,⟨i+1,by omega⟩,rfl,hp,?_⟩
    intro j hj
    exact r j.val hj

lemma pivot_forest {n} (t : trees n) (i : Fin n) :
    shapePivot (forestShape t) i ↔ atGround t.val i.val := by
  have st := t.property
  constructor
  · rintro ⟨r,h⟩
    refine ⟨by omega,congrArg Fin.val h,?_⟩
    intro j hj
    exact r ⟨j,by omega⟩ hj
  · rintro ⟨_,eq,r⟩
    exact ⟨fun j hj => r j.val hj,Fin.ext eq⟩

lemma class_count (n : ℕ) :
    a 174 n=Nat.card {t : trees n // ¬hasBond t.val ∧ ¬twoGround t.val} := by
  let e := (shapeEquiv n).trans (forestEquiv n).symm
  let source := {p : Fin n ≃ Fin n // avoids321 p ∧ ¬occurs 174 p}
  let mid := {v : {p : Fin n ≃ Fin n // avoids321 p} // ¬occurs 174 v.val}
  let group : source ≃ mid :=
    ⟨fun p => ⟨⟨p.val,p.property.1⟩,p.property.2⟩,
     fun q => ⟨q.val.val,q.val.property,q.property⟩,fun _ => rfl,fun _ => rfl⟩
  apply Nat.card_congr (group.trans (e.subtypeEquiv (fun p => ?_)))
  have eq : forestShape (e p)=shapeOf p.val := (forestEquiv n).apply_symm_apply ((shapeEquiv n) p)
  have b : bondP p.val ↔ hasBond (e p).val := (bond_shape _).trans (eq ▸ bond_forest (e p))
  have m (i : Fin n) : pivot p.val i ↔ atGround (e p).val i.val :=
    (pivot_shape _ _).trans (eq ▸ pivot_forest (e p) i)
  rw [mesh_local p.val p.property,not_or,b]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    rintro ⟨i,j,ij,pi,pj⟩
    have szn := (e p).property
    exact k ⟨⟨i,by have := pi.1; omega⟩,⟨j,by have := pj.1; omega⟩,ij,(m _).2 pi,(m _).2 pj⟩
  · rintro ⟨h,k⟩
    exact ⟨h,fun ⟨i,j,ij,pi,pj⟩ => k ⟨i.val,j.val,ij,(m _).1 pi,(m _).1 pj⟩⟩

/-! ## The local forest grammar -/

def rising (t : Ft) (i : ℕ) := ∀ j < i, pf t j < pf t i

lemma leftP (a b : Ft) (i : ℕ) (h : i < sz a) :
    pf (.node a b) i=pf a i+1 := by simp [pf,h]
lemma centerP (a b : Ft) : pf (.node a b) (sz a)=sz a := by simp [pf]
lemma rightP (a b : Ft) (i : ℕ) :
    pf (.node a b) (sz a+1+i)=sz a+1+pf b i := by
  simp [pf,show ¬sz a+1+i < sz a by omega,show sz a+1+i≠sz a by omega]
lemma sz0 (t : Ft) : sz t=0 ↔ t=.nil := by cases t <;> simp [sz]
lemma rising_left (a b : Ft) (i : ℕ) (hi : i < sz a) :
    rising (.node a b) i ↔ rising a i := by
  unfold rising
  constructor <;> intro h j hj
  · have h' := h j hj
    simpa only [leftP _ _ i hi,leftP _ _ j (hj.trans hi),Nat.add_lt_add_iff_right] using h'
  · rw [leftP _ _ i hi,leftP _ _ j (hj.trans hi)]
    exact Nat.succ_lt_succ (h j hj)
lemma rising_center (a b : Ft) : rising (.node a b) (sz a) ↔ a=.nil := by
  constructor
  · intro h
    apply (sz0 a).1
    by_contra! pos
    have last : sz a - 1 < sz a := by omega
    have k := h _ last
    rw [leftP _ _ _ last,centerP] at k
    have := prof_ge a (sz a-1)
    omega
  · rintro rfl
    intro j h
    exact False.elim (Nat.not_lt_zero _ h)
lemma rising_right (a b : Ft) (i : ℕ) :
    rising (.node a b) (sz a+1+i) ↔ rising b i := by
  constructor
  · intro h j hj
    have k := h (sz a+1+j) (by omega)
    simp only [rightP,Nat.add_lt_add_iff_left] at k
    exact k
  · intro h j hj
    rw [rightP]
    rcases lt_trichotomy j (sz a) with l|e|g
    · rw [leftP _ _ _ l]; have := prof_lt a l; omega
    · rw [e,centerP]; omega
    · let k := j-(sz a+1)
      have eq : j=sz a+1+k := by dsimp [k]; omega
      rw [eq,rightP]
      have := h k (by omega); omega

def sl (t : Ft) := ∃ v, t=.node .nil v

lemma leafAtZero (t : Ft) : sl t ↔ 0<sz t ∧ pf t 0=0 := by
  cases t with
  | nil => simp [sl,sz]
  | node a b =>
    cases a with
    | nil => simp [sl,sz,pf]
    | node a c =>
      have pos : 0<sz (.node a c) := by simp [sz]
      rw [leftP _ _ _ pos]
      simp [sl]

lemma node_bond (a b : Ft) :
    hasBond (.node a b) ↔ hasBond a ∨ hasBond b ∨ (a=.nil ∧ sl b) := by
  constructor
  · rintro ⟨i,ih,eq,r⟩
    change i+1<sz a+1+sz b at ih
    change rising (.node a b) i at r
    by_cases h : i+1 < sz a
    · left
      rw [leftP _ _ _ h,leftP _ _ i (by omega)] at eq
      exact ⟨i,h,by omega,(rising_left _ _ _ (by omega)).1 r⟩
    by_cases e : i+1=sz a
    · rw [e,centerP,leftP _ _ i (by omega)] at eq
      have := prof_ge a i; omega
    by_cases c : i=sz a
    · subst i
      right; right
      refine ⟨(rising_center _ _).1 r,(leafAtZero b).2 ⟨by omega,?_⟩⟩
      have v := rightP a b 0
      rw [Nat.add_zero] at v
      rw [v,centerP] at eq; omega
    · right; left
      let k := i-(sz a+1)
      have ek : i=sz a+1+k := by dsimp [k]; omega
      rw [ek] at r
      rw [ek,show sz a+1+k+1=sz a+1+(k+1) by omega,rightP,rightP] at eq
      exact ⟨k,by omega,by omega,(rising_right _ _ _).1 r⟩
  · rintro (⟨i,ih,eq,r⟩|⟨i,ih,eq,r⟩|⟨rfl,lf⟩)
    · refine ⟨i,by simp [sz]; omega,?_,(rising_left _ _ _ (by omega)).2 r⟩
      rw [leftP _ _ _ ih,leftP _ _ i (by omega),eq]
    · refine ⟨sz a+1+i,by simp [sz]; omega,?_,(rising_right _ _ _).2 r⟩
      rw [show sz a+1+i+1=sz a+1+(i+1) by omega,rightP,rightP,eq]
      omega
    · obtain ⟨v,rfl⟩ := lf
      exact ⟨0,by simp [sz],by simp [pf,sz],by simp⟩

def hasTop (t : Ft) := ∃ i, atGround t i
lemma node_ground (a b : Ft) (i : ℕ) :
    atGround (.node a b) i ↔
    (a=.nil ∧ i=0) ∨ ∃ j, i=sz a+1+j ∧ atGround b j := by
  constructor
  · rintro ⟨hi,eq,r⟩
    change rising (.node a b) i at r
    change i<sz a+1+sz b at hi
    rcases lt_trichotomy i (sz a) with l|e|g
    · rw [leftP _ _ _ l] at eq
      have := prof_ge a i; omega
    · subst i; have h := (rising_center _ _).1 r
      exact Or.inl ⟨h,by simp [h,sz]⟩
    · let j := i-(sz a+1)
      have ej : i=sz a+1+j := by dsimp [j]; omega
      rw [ej,rightP] at eq
      rw [ej] at r
      exact Or.inr ⟨j,ej,by omega,by omega,(rising_right _ _ _).1 r⟩
  · rintro (⟨rfl,rfl⟩|⟨j,rfl,hj,eq,r⟩)
    · exact ⟨by simp [sz],by simp [sz,pf],by simp⟩
    · exact ⟨by simp [sz]; omega,by rw [rightP,eq],(rising_right _ _ _).2 r⟩

lemma node_top (a b : Ft) :
    hasTop (.node a b) ↔ a=.nil ∨ hasTop b := by
  constructor
  · rintro ⟨i,h⟩
    rcases (node_ground _ _ _).1 h with ⟨e,_⟩|⟨j,_,z⟩
    · exact Or.inl e
    · exact Or.inr ⟨j,z⟩
  · rintro (e|⟨j,z⟩)
    · exact ⟨0,(node_ground _ _ _).2 (Or.inl ⟨e,rfl⟩)⟩
    · exact ⟨_,(node_ground _ _ _).2 (Or.inr ⟨j,rfl,z⟩)⟩

lemma node_two (a b : Ft) :
    twoGround (.node a b) ↔ twoGround b ∨ (a=.nil ∧ hasTop b) := by
  constructor
  · rintro ⟨i,j,ij,h,k⟩
    rcases (node_ground _ _ _).1 h with ⟨e,x⟩|⟨u,x,hu⟩ <;>
      rcases (node_ground _ _ _).1 k with ⟨f,y⟩|⟨v,y,hv⟩
    · omega
    · exact Or.inr ⟨e,v,hv⟩
    · omega
    · exact Or.inl ⟨u,v,by omega,hu,hv⟩
  · rintro (⟨u,v,lt,hu,hv⟩|⟨e,v,hv⟩)
    · exact ⟨_,_,by omega,(node_ground _ _ _).2 (Or.inr ⟨u,rfl,hu⟩),
        (node_ground _ _ _).2 (Or.inr ⟨v,rfl,hv⟩)⟩
    · exact ⟨0,_,by omega,(node_ground _ _ _).2 (Or.inl ⟨e,rfl⟩),
        (node_ground _ _ _).2 (Or.inr ⟨v,rfl,hv⟩)⟩

/-! ## Counting the forest classes by number of nodes -/

open PowerSeries

def fam (P : Ft → Prop) (n : ℕ) := {t : Ft // sz t=n ∧ P t}
instance famFinite (P : Ft → Prop) (n : ℕ) : Finite (fam P n) := by
  let e := ((shapeEquiv n).trans (forestEquiv n).symm).symm
  apply Finite.of_injective (fun t : fam P n => e ⟨t.val,t.property.1⟩)
  intro t u h
  exact Subtype.ext (congrArg (fun w : trees n => w.val) (e.injective h))
noncomputable def seq (P : Ft → Prop) : PowerSeries ℚ :=
  mk (fun n => (Nat.card (fam P n) : ℚ))
def oo (t : Ft) := t=.nil
def cp (P Q : Ft → Prop) : Ft → Prop
  | .nil => False
  | .node a b => P a ∧ Q b

lemma seq_nil : seq oo=1 := by
  ext n
  rcases n with _|n
  · have h : Unique (fam oo 0) :=
      ⟨⟨⟨.nil,rfl,rfl⟩⟩,fun t => Subtype.ext t.property.2⟩
    let := h
    simp [seq]
  · have h : IsEmpty (fam oo (n+1)) := ⟨fun t => by
      have e := t.property.1
      rw [show t.val=.nil from t.property.2] at e
      simp [sz] at e⟩
    let := h
    simp [seq]

lemma seq_or (P Q : Ft → Prop) (dis : ∀ t,P t → Q t → False) :
    seq (fun t => P t ∨ Q t)=seq P+seq Q := by
  classical
  ext n
  let e : fam (fun t => P t ∨ Q t) n ≃ fam P n ⊕ fam Q n :=
    { toFun := fun t => if h : P t.val then Sum.inl ⟨t.val,t.property.1,h⟩
                          else Sum.inr ⟨t.val,t.property.1,t.property.2.resolve_left h⟩
      invFun := fun s => match s with
        | Sum.inl t => ⟨t.val,t.property.1,Or.inl t.property.2⟩
        | Sum.inr t => ⟨t.val,t.property.1,Or.inr t.property.2⟩
      left_inv := fun t => by rcases t with ⟨t,ht⟩; by_cases h : P t <;> simp [h] <;> rfl
      right_inv := fun s => by
        rcases s with ⟨t,h,k⟩|⟨t,h,k⟩
        · simp [k]
        · simp [show ¬P t from fun p => dis _ p k] }
  simpa [seq,Nat.card_sum] using congrArg (fun x : ℕ => (x : ℚ)) (Nat.card_congr e)

noncomputable def pairEquiv (P Q : Ft → Prop) (n : ℕ) :
    (Σ i : Fin (n+1), fam P i.val × fam Q (n-i.val)) ≃ fam (cp P Q) (n+1) := by
  let glue (s : Σ i : Fin (n+1), fam P i.val × fam Q (n-i.val)) : fam (cp P Q) (n+1) :=
    ⟨.node s.2.1.val s.2.2.val,by
      simp only [sz,s.2.1.property.1,s.2.2.property.1]
      have := s.1.isLt; omega,s.2.1.property.2,s.2.2.property.2⟩
  apply Equiv.ofBijective glue
  constructor
  · rintro ⟨i,⟨⟨u,hu⟩,⟨v,hv⟩⟩⟩ ⟨j,⟨⟨w,hw⟩,⟨z,hz⟩⟩⟩ h
    have hh : Ft.node u v=Ft.node w z := congrArg Subtype.val h
    obtain ⟨rfl,rfl⟩ := Ft.node.inj hh
    have eq : i=j := Fin.ext (hu.1.symm.trans hw.1)
    subst j
    rfl
  · rintro ⟨t,h,k⟩
    cases t with
    | nil => exact False.elim k
    | node u v =>
      change sz u+1+sz v=n+1 at h
      exact ⟨⟨⟨sz u,by omega⟩,⟨u,rfl,k.1⟩,⟨v,show sz v=n-sz u by omega,k.2⟩⟩,rfl⟩

lemma seq_node (P Q : Ft → Prop) :
    seq (cp P Q)=X*(seq P*seq Q) := by
  ext n
  rcases n with _|n
  · have h : IsEmpty (fam (cp P Q) 0) := ⟨fun t => by
      have z := (sz0 t.val).1 t.property.1
      have h := t.property.2; rw [z] at h; exact h⟩
    let := h
    simp [seq]
  · have count := Nat.card_congr (pairEquiv P Q n).symm
    rw [Nat.card_sigma] at count
    simp only [Nat.card_prod] at count
    rw [Fin.sum_univ_eq_sum_range (fun i => Nat.card (fam P i)*Nat.card (fam Q (n-i)))] at count
    rw [coeff_succ_X_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa [seq] using congrArg (fun x : ℕ => (x : ℚ)) count

def good (t : Ft) := ¬hasBond t
def nG (t : Ft) := good t ∧ t≠.nil
def beginning (t : Ft) := good t ∧ ¬sl t
def noLeaves (t : Ft) := good t ∧ ¬hasTop t
def target (t : Ft) := good t ∧ ¬twoGround t

lemma nil_good : good .nil := by
  rintro ⟨i,h,_⟩; exact Nat.not_lt_zero _ h
lemma nil_top : ¬hasTop .nil := by
  rintro ⟨i,h,_⟩; exact Nat.not_lt_zero _ h
lemma top_of_leaf {t : Ft} : sl t → hasTop t := by
  rintro ⟨v,rfl⟩
  exact (node_top _ _).2 (Or.inl rfl)
lemma top_of_two {t : Ft} : twoGround t → hasTop t :=
  fun ⟨i,_,_,h,_⟩ => ⟨i,h⟩

lemma grammar_V :
    beginning=fun t => oo t ∨ cp nG good t := by
  funext t; apply propext
  cases t with
  | nil => simp [beginning,oo,cp,nil_good,sl]
  | node u v => simp [beginning,good,oo,cp,nG,node_bond,sl]; tauto

lemma grammar_F :
    good=fun t => beginning t ∨ cp oo beginning t := by
  funext t; apply propext
  cases t with
  | nil => simp [beginning,cp,nil_good,sl]
  | node u v =>
    rw [show good (.node u v) ↔ ¬(hasBond u ∨ hasBond v ∨ u=.nil ∧ sl v) by
      rw [good,node_bond]]
    simp [beginning,good,node_bond,cp,sl,oo] at *
    have hn := nil_good
    change ¬hasBond .nil at hn
    by_cases hu : u=.nil <;> simp_all

lemma grammar_W :
    noLeaves=fun t => oo t ∨ cp nG noLeaves t := by
  funext t; apply propext
  cases t with
  | nil => simp [noLeaves,nil_good,nil_top,oo,cp]
  | node u v => simp [noLeaves,good,oo,cp,nG,node_bond,node_top]; tauto

lemma grammar_A :
    target=fun t => (oo t ∨ cp nG target t) ∨ cp oo noLeaves t := by
  funext t; apply propext
  cases t with
  | nil => simp [target,nil_good,show ¬twoGround .nil from fun k => nil_top (top_of_two k),oo,cp]
  | node u v =>
    simp [target,good,oo,cp,nG,noLeaves,node_bond,node_two]
    have a := @top_of_leaf v
    have b := @top_of_two v
    have hn := nil_good
    change ¬hasBond .nil at hn
    by_cases hu : u=.nil
    · subst u; simp_all; tauto
    · simp [hu]; tauto

lemma nilDis (P Q : Ft → Prop) (t : Ft) :
    oo t → cp P Q t → False := by rintro rfl h; exact h

lemma seq_equations :
    let F := seq good
    let V := seq beginning
    let N := seq nG
    let W := seq noLeaves
    let A := seq target
    F=(1+X)*V ∧ V=1+X*(N*F) ∧ W=1+X*(N*W) ∧
        A=1+X*(N*A)+X*W ∧ F=N+1 := by
  dsimp only
  have eqV := congrArg seq grammar_V
  rw [seq_or _ _ (nilDis _ _),seq_nil,seq_node] at eqV
  have eqW := congrArg seq grammar_W
  rw [seq_or _ _ (nilDis _ _),seq_nil,seq_node] at eqW
  have eqF := congrArg seq grammar_F
  rw [seq_or _ _ (by
    rintro t h k
    cases t with
    | nil => exact k
    | node u v => exact h.2 ⟨v,by rw [show u=.nil from k.1]⟩),seq_node,seq_nil,one_mul] at eqF
  have eqA := congrArg seq grammar_A
  rw [seq_or _ _ (by
    rintro t (h|h) k
    · exact nilDis _ _ _ h k
    · cases t with
      | nil => exact h
      | node u v => exact h.1.2 k.1),seq_or _ _ (nilDis _ _),seq_nil,seq_node,seq_node,seq_nil,one_mul] at eqA
  have N : good = fun t => nG t ∨ oo t := by
    funext t; apply propext
    by_cases h : t=.nil <;> simp [nG,oo,h,nil_good]
  have eqN := congrArg seq N
  rw [seq_or _ _ (fun t h k => h.2 k),seq_nil] at eqN
  exact ⟨by rw [add_mul,one_mul];exact eqF,eqV,eqW,eqA,eqN⟩

/-! ## Eliminating auxiliary series and identifying the square root -/

lemma target_seq (n : ℕ) :
    a 174 n=Nat.card (fam target n) := by
  rw [class_count]
  apply Nat.card_congr
  exact ⟨fun t => ⟨t.val.val,t.val.property,t.property⟩,
    fun t => ⟨⟨t.val,t.property.1⟩,t.property.2⟩,fun _ => rfl,fun _ => rfl⟩

lemma formal_elim (x F V N W A : PowerSeries ℚ)
    (fv : F=(1+x)*V) (vg : V=1+x*(N*F)) (wg : W=1+x*(N*W))
    (ag : A=1+x*(N*A)+x*W) (ng : F=N+1) :
    let S := 1+x+x^2-2*x*(1+x)*F
    S^2=x^4-2*x^3-5*x^2-2*x+1 ∧
    8*x*(1+x)^2*A=x^4+4*x^3+11*x^2+10*x+3-(x^2+5*x+3)*S := by
  dsimp only
  have q : x*(1+x)*F^2-(1+x+x^2)*F+(1+x)=0 := by
    linear_combination -fv - (1+x)*vg + x*(1+x)*F*ng
  constructor
  · linear_combination (4*x*(1+x))*q
  · let E := 1+x-x*F
    let H := x^4+4*x^3+11*x^2+10*x+3-(x^2+5*x+3)*(1+x+x^2-2*x*(1+x)*F)
    have ew : E*W=1 := by dsimp [E]; linear_combination wg-x*W*ng
    have ea : E*A=1+x*W := by dsimp [E]; linear_combination ag-x*A*ng
    have e2 : E^2*A=E+x := by linear_combination E*ea+x*ew
    have g : 8*x*(1+x)^2*(E+x)=H*E^2 := by
      dsimp [E,H]
      linear_combination (-2*x*(F*x^3+5*F*x^2+3*F*x-x^3-8*x^2-10*x-3))*q
    have h : (8*x*(1+x)^2*A)*E^2=H*E^2 := by linear_combination 8*x*(1+x)^2*e2+g
    have unit : E^2*W^2=1 := by rw [←mul_pow,ew,one_pow]
    change 8*x*(1+x)^2*A=H
    calc
      _=8*x*(1+x)^2*A*(E^2*W^2) := by rw [unit,mul_one]
      _=H*(E^2*W^2) := by rw [←mul_assoc,h,mul_assoc]
      _=H := by rw [unit,mul_one]

lemma finish : ∃ S : PowerSeries ℚ,
    coeff 0 S=1 ∧ S^2=X^4-2*X^3-5*X^2-2*X+1 ∧
    ∀ m ∈ ({174,234} : Finset ℕ),
      8*X*(1+X)^2*PowerSeries.mk (fun n => (a m n : ℚ)) =
        X^4+4*X^3+11*X^2+10*X+3-(X^2+5*X+3)*S := by
  obtain ⟨fv,vg,wg,ag,ng⟩ := seq_equations
  obtain ⟨sq,res⟩ := formal_elim X _ _ _ _ _ fv vg wg ag ng
  refine ⟨_,?_,sq,?_⟩
  · rw [coeff_zero_eq_constantCoeff_apply]
    simp
  · intro m hm
    have e (n : ℕ) : a m n=a 174 n := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl
      · rfl
      · exact (same_mask n).symm
    simpa only [seq,←target_seq,←e] using res

end Mesh321

theorem OMA.solution : type_of% @OMA.S_oeis_a289587.main := Mesh321.finish
