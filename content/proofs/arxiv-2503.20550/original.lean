import OMAStatements.S_arxiv_2503_20550

-- Pebble motion. The finite implication is PMP.finiteResult. Its proof first bounds the
-- number of blanks, then bounds the parts separated by cut vertices, then recovers the
-- cyclic blocks in the remaining large component. All estimates are for individual slides.
open Equiv SimpleGraph Filter
namespace PMP
variable {V : Type} {n : ℕ} {G : SimpleGraph V}

-- A placement maps each label to its vertex. Plays records a permutation of positions that
-- works uniformly for placements avoiding the designated blanks. Additional unoccupied
-- positions can be treated as temporary labels whose moves cost nothing.
def puzzle (G : SimpleGraph V) (n : ℕ) : SimpleGraph (Fin n ↪ V) :=
  SimpleGraph.fromRel fun f g =>
    ∃ p, G.Adj (f p) (g p) ∧ ∀ q ≠ p, f q = g q

def Reach (G : SimpleGraph V) (f g : Fin n ↪ V) (d : ℕ) : Prop :=
  (puzzle G n).edist f g ≤ d

variable {f g h : Fin n ↪ V} {a b d : ℕ}

lemma Reach.refl (f : Fin n ↪ V) : Reach G f f 0 := by
  simp [Reach]

lemma Reach.symm (p : Reach G f g a) : Reach G g f a := by
  unfold Reach at *
  rw [SimpleGraph.edist_comm]
  exact p

lemma Reach.trans (p : Reach G f g a) (q : Reach G g h b) : Reach G f h (a+b) := by
  unfold Reach at *
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add p q)

lemma Reach.weaken (p : Reach G f g a) (hab : a ≤ b) : Reach G f g b :=
  le_trans p (Nat.cast_le.mpr hab)

def act (σ : Perm V) (f : Fin n ↪ V) : Fin n ↪ V :=
  f.trans σ.toEmbedding

@[simp] lemma act_apply (σ : Perm V) (f : Fin n ↪ V) (i : Fin n) :
    act σ f i = σ (f i) := rfl

@[simp] lemma act_one (f : Fin n ↪ V) : act (1 : Perm V) f = f := by ext; rfl

lemma act_mul (σ τ : Perm V) (f : Fin n ↪ V) :
    act (σ * τ) f = act σ (act τ f) := rfl

def Clear (H : Set V) (f : Fin n ↪ V) : Prop := ∀ i, f i ∉ H

structure Plays (G : SimpleGraph V) (H K : Set V) (σ : Perm V) (d : ℕ) : Prop where
  mask : ∀ x, σ x ∈ K ↔ x ∈ H
  moves : ∀ {n : ℕ} (f : Fin n ↪ V), Clear H f → Reach G f (act σ f) d

abbrev Loop (G : SimpleGraph V) (H : Set V) := Plays G H H

variable {H K L : Set V} {σ τ : Perm V}

lemma Plays.clear (p : Plays G H K σ a) (hf : Clear H f) : Clear K (act σ f) :=
  fun i hi => hf i ((p.mask (f i)).mp hi)

lemma Plays.one : Loop G H 1 0 := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  intro n f _
  rw [act_one]
  exact Reach.refl _

lemma Plays.thenDo (p : Plays G H K σ a) (q : Plays G K L τ b) :
    Plays G H L (τ * σ) (a + b) :=
  ⟨fun x => (q.mask (σ x)).trans (p.mask x),
    fun f hf => (p.moves f hf).trans (q.moves _ (p.clear hf))⟩

lemma Plays.inv (p : Plays G H K σ a) : Plays G K H σ⁻¹ a := by
  have hm : ∀ x, σ⁻¹ x ∈ H ↔ x ∈ K := fun x => by
    simpa using (p.mask (σ⁻¹ x)).symm
  refine ⟨hm, ?_⟩
  intro n f hf
  have ht := p.moves (act σ⁻¹ f) (fun i hi => hf i ((hm _).mp hi))
  rw [← act_mul, mul_inv_cancel, act_one] at ht
  exact ht.symm

lemma Plays.weaken (p : Plays G H K σ a) (hab : a ≤ b) : Plays G H K σ b :=
  ⟨p.mask, fun f hf => (p.moves f hf).weaken hab⟩

lemma Plays.pow (p : Loop G H σ a) (r : ℕ) : Loop G H (σ ^ r) (r * a) := by
  induction r with
  | zero => simpa using (Plays.one (G := G) (H := H))
  | succ r ih =>
    rw [pow_succ', Nat.succ_mul]
    exact ih.thenDo p

section Slides
variable [DecidableEq V] {x y z : V}

lemma slide (e : G.Adj x y) (hx : ∀ i, f i ≠ x) :
    Reach G f (act (swap x y) f) 1 := by
  unfold Reach
  rw [Nat.cast_one, edist_le_one_iff_adj_or_eq]
  by_cases hy : ∃ p, f p = y
  · obtain ⟨p, hp⟩ := hy
    left
    rw [puzzle, SimpleGraph.fromRel_adj]
    have hp' : act (swap x y) f p = x := by simp [hp]
    refine ⟨?_, Or.inl ⟨p, by rw [hp, hp']; exact e.symm, ?_⟩⟩
    · intro h
      exact e.ne (hp'.symm.trans ((congrArg (fun g : Fin n ↪ V => g p) h.symm).trans hp))
    · intro q hq
      exact (swap_apply_of_ne_of_ne (hx q) (fun h => hq (f.injective (h.trans hp.symm)))).symm
  · right
    ext q
    exact (swap_apply_of_ne_of_ne (hx q) (fun h => hy ⟨q,h⟩)).symm

lemma Plays.step (e : G.Adj x y) (hx : x ∈ H)
    (hm : ∀ t, swap x y t ∈ K ↔ t ∈ H) :
    Plays G H K (swap x y) 1 :=
  ⟨hm, fun _f hf => slide e (fun i hi => hf i (hi.symm ▸ hx))⟩

lemma Plays.transfer (e : G.Adj x y) (hx : x ∉ H) (hy : y ∉ H) :
    Plays G (insert x H) (insert y H) (swap x y) 1 := by
  apply Plays.step e (Set.mem_insert x H)
  intro t
  rcases eq_or_ne t x with rfl|ht
  · simp
  rcases eq_or_ne t y with rfl|hu
  · simp [e.ne, e.ne.symm, hx, hy]
  simp [swap_apply_of_ne_of_ne ht hu, ht, hu]

lemma Plays.conj (p : Plays G H K σ a) (q : Loop G H (swap x y) b) :
    Loop G K (swap (σ x) (σ y)) (a + b + a) := by
  have t := (p.inv.thenDo q).thenDo p
  rw [← mul_assoc, mul_swap_eq_swap_mul, mul_inv_cancel_right] at t
  exact t

lemma Plays.back (p : Plays G H K σ a) (q : Loop G K (swap (σ x) (σ y)) b) :
    Loop G H (swap x y) (a + b + a) := by
  simpa using p.inv.conj q

lemma Plays.via (p : Loop G H (swap x z) a) (q : Loop G H (swap y z) b)
    (h : x ≠ y) (h' : y ≠ z) : Loop G H (swap x y) (a + b + a) := by
  simpa [swap_apply_of_ne_of_ne h.symm h', swap_comm y x] using p.conj q

lemma transfer2 (e : G.Adj x y) (hx : x ≠ z) (hy : y ≠ z) :
    Plays G ({x,z} : Set V) {y,z} (swap x y) 1 :=
  Plays.transfer e hx hy

lemma Plays.exchangeAt {w : V} (ex : G.Adj w x) (ey : G.Adj w y) (ez : G.Adj w z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Loop G ({w,z} : Set V) (swap x y) 6 := by
  have a1 := transfer2 ex ez.ne hxz
  have a2 := transfer2 ez.symm hxz.symm ex.ne
  have a3 := transfer2 ey ex.ne hxy.symm
  have a4 := transfer2 ex.symm hxy ey.ne
  have a5 := transfer2 ez ey.ne hyz.symm
  have a6 := transfer2 ey.symm hyz ez.ne
  rw [Set.pair_comm x z] at a1
  rw [Set.pair_comm x y] at a4
  rw [Set.pair_comm z y] at a5
  have a7 := ((((a1.thenDo a2).thenDo a3).thenDo a4).thenDo a5).thenDo a6
  have hh : (swap y w * (swap w z * (swap x w * (swap w y *
      (swap z w * swap w x)))) : Perm V) = swap x y * swap w z := by
    ext t
    rcases eq_or_ne t x with rfl|tx
    · simp [swap_apply_def, hxz, ex.ne.symm, ez.ne.symm, hxz.symm, hyz.symm]
    rcases eq_or_ne t y with rfl|ty
    · simp [swap_apply_def, tx, hyz, ex.ne.symm, ey.ne.symm, tx.symm, hxz]
    rcases eq_or_ne t z with rfl|tz
    · simp [swap_apply_def, tx, ey.ne.symm, ez.ne.symm, ty.symm, hxy.symm, ex.ne, ey.ne]
    rcases eq_or_ne t w with rfl|tw
    · simp [swap_apply_def, tx.symm, tz.symm, hxz, hxy, hxz.symm, hyz.symm]
    simp [swap_apply_def, tx, ty, tz, tw]
  rw [hh] at a7
  have hs : Loop G ({w,z} : Set V) (swap w z) 0 := by
    refine ⟨?_, ?_⟩
    · intro t
      rcases eq_or_ne t w with rfl|tw
      · simp
      rcases eq_or_ne t z with rfl|tz
      · simp
      simp [swap_apply_of_ne_of_ne tw tz]
    · intro n f hf
      have hfix : act (swap w z) f = f := by
        ext i
        have hne := hf i
        simp at hne
        exact swap_apply_of_ne_of_ne hne.1 hne.2
      rw [hfix]
      exact Reach.refl _
  have t := hs.thenDo a7
  rw [mul_assoc, swap_mul_self, mul_one] at t
  exact t

end Slides

-- A matching of disjoint swaps is cheaper than many separate swaps if they can share the
-- same preparations. The sweep lemma performs a full rotation schedule just once, inserting
-- each swap at its designated offset and reversing the rotations.
section Matchings
variable {I : Type} {s t : Finset I} {u v w : I → V} {i : I}

def Sep (s : Finset I) (u v : I → V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, u i ≠ v j

lemma Sep.symm (e : Sep s u v) : Sep s v u :=
  fun i hi j hj => (e j hj i hi).symm

lemma Sep.sub (e : Sep s u v) (h : t ⊆ s) : Sep t u v :=
  fun i hi j hj => e i (h hi) j (h hj)

structure Switches (s : Finset I) (u v : I → V) (σ : Perm V) : Prop where
  fst : ∀ i ∈ s, σ (u i) = v i
  snd : ∀ i ∈ s, σ (v i) = u i
  rest : ∀ a, (∀ i ∈ s, a ≠ u i) → (∀ i ∈ s, a ≠ v i) → σ a = a

def Offer (G : SimpleGraph V) (H : Set V) (s : Finset I) (u v : I → V) (d : ℕ) : Prop :=
  ∃ σ, Loop G H σ d ∧ Switches s u v σ

lemma Offer.symm (p : Offer G H s u v a) : Offer G H s v u a := by
  obtain ⟨σ, hσ, hs⟩ := p
  exact ⟨σ, hσ, hs.snd, hs.fst, fun a h k => hs.rest a k h⟩

lemma Offer.weaken (p : Offer G H s u v a) (hab : a ≤ b) : Offer G H s u v b := by
  obtain ⟨σ, hσ, hs⟩ := p
  exact ⟨σ, hσ.weaken hab, hs⟩

lemma Offer.empty : Offer G H ∅ u v 0 :=
  ⟨1, Plays.one, by simp, by simp, fun _ _ _ => rfl⟩

lemma Offer.back {u' v' : I → V} (q : Offer G K s u' v' b) (hσ : Plays G H K σ a)
    (hu : ∀ i ∈ s, σ (u i) = u' i) (hv : ∀ i ∈ s, σ (v i) = v' i) :
    Offer G H s u v (a + b + a) := by
  obtain ⟨τ, hτ, ht⟩ := q
  refine ⟨_, (hσ.thenDo hτ).thenDo hσ.inv, ?_, ?_, ?_⟩
  · intro i hi
    simp only [Perm.mul_apply, hu i hi, ht.fst i hi, ← hv i hi]
    simp
  · intro i hi
    simp only [Perm.mul_apply, hv i hi, ht.snd i hi, ← hu i hi]
    simp
  · intro x hx hy
    have h₁ : ∀ i ∈ s, σ x ≠ u' i := fun i hi h =>
      hx i hi (σ.injective (h.trans (hu i hi).symm))
    have h₂ : ∀ i ∈ s, σ x ≠ v' i := fun i hi h =>
      hy i hi (σ.injective (h.trans (hv i hi).symm))
    simp [ht.rest _ h₁ h₂]

lemma Offer.via (p : Offer G H s u w a) (q : Offer G H s v w b)
    (h : Sep s u v) (h' : Sep s v w) : Offer G H s u v (a+b+a) := by
  obtain ⟨σ,hσ,hs⟩ := p
  exact q.symm.back hσ hs.fst (fun i hi => hs.rest _ (h.symm i hi) (h' i hi))

lemma Offer.single [DecidableEq V] (h : Loop G H (swap (u i) (v i)) a) :
    Offer G H {i} u v a := by
  refine ⟨_, h, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro x hx hy
    exact swap_apply_of_ne_of_ne (hx i (Finset.mem_singleton_self _))
      (hy i (Finset.mem_singleton_self _))

lemma Offer.union [DecidableEq I] (p : Offer G H s u v a) (q : Offer G H t u v b)
    (hd : Disjoint s t) (hu : Set.InjOn u ↑(s ∪ t : Finset I))
    (hv : Set.InjOn v ↑(s ∪ t : Finset I)) (he : Sep (s ∪ t) u v) :
    Offer G H (s ∪ t) u v (a + b) := by
  obtain ⟨σ,hσ,hs⟩ := p
  obtain ⟨τ,hτ,ht⟩ := q
  have ls : s ⊆ s ∪ t := Finset.subset_union_left
  have rt : t ⊆ s ∪ t := Finset.subset_union_right
  have hu' : ∀ i ∈ s, ∀ j ∈ t, u i ≠ u j := by
    intro i hi j hj h
    exact Finset.disjoint_left.mp hd hi ((hu (ls hi) (rt hj) h).symm ▸ hj)
  have hv' : ∀ i ∈ s, ∀ j ∈ t, v i ≠ v j := by
    intro i hi j hj h
    exact Finset.disjoint_left.mp hd hi ((hv (ls hi) (rt hj) h).symm ▸ hj)
  refine ⟨_, hσ.thenDo hτ, ?_, ?_, ?_⟩
  · intro i hi
    rw [Perm.mul_apply]
    rcases Finset.mem_union.mp hi with h|h
    · rw [hs.fst _ h]
      exact ht.rest _ (fun j hj => he.symm _ hi _ (rt hj)) (hv' _ h)
    rw [hs.rest _ (fun j hj => (hu' _ hj _ h).symm) (fun j hj => he _ hi _ (ls hj))]
    exact ht.fst _ h
  · intro i hi
    rw [Perm.mul_apply]
    rcases Finset.mem_union.mp hi with h|h
    · rw [hs.snd _ h]
      exact ht.rest _ (hu' _ h) (fun j hj => he _ hi _ (rt hj))
    rw [hs.rest _ (fun j hj => he.symm _ hi _ (ls hj)) (fun j hj => (hv' _ hj _ h).symm)]
    exact ht.snd _ h
  · intro x hx hy
    rw [Perm.mul_apply, hs.rest _ (fun j hj => hx _ (ls hj)) (fun j hj => hy _ (ls hj))]
    exact ht.rest _ (fun j hj => hx _ (rt hj)) (fun j hj => hy _ (rt hj))

lemma offer_each [DecidableEq V] (hu : Set.InjOn u ↑s) (hv : Set.InjOn v ↑s) (he : Sep s u v)
    (hm : ∀ i ∈ s, Loop G H (swap (u i) (v i)) b) :
    Offer G H s u v (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Offer.empty (G := G) (H := H) (u := u) (v := v))
  | @insert i s hi ih =>
    have hs : s ⊆ insert i s := Finset.subset_insert _ _
    have p := ih (hu.mono hs) (hv.mono hs) (he.sub hs) (fun j hj => hm _ (hs hj))
    have q : Offer G H {i} u v b := Offer.single (hm _ (Finset.mem_insert_self _ _))
    have hst : s ∪ {i} = insert i s := by ext; simp
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul, ← hst]
    exact p.union q (by simpa using hi) (hst.symm ▸ hu) (hst.symm ▸ hv) (hst.symm ▸ he)

lemma inj_post (σ : Perm V) (hu : Set.InjOn u ↑s) : Set.InjOn (σ ∘ u) ↑s :=
  fun _ h _ k he => hu h k (σ.injective he)

lemma Sep.post (σ : Perm V) (he : Sep s u v) : Sep s (σ ∘ u) (σ ∘ v) :=
  fun i hi j hj h => he i hi j hj (σ.injective h)

lemma sweep [DecidableEq V] (hr : Loop G H σ a) (m : ℕ)
    (hu : Set.InjOn u ↑s) (hv : Set.InjOn v ↑s) (he : Sep s u v)
    (hm : ∀ i ∈ s, ∃ j ≤ m, Loop G H (swap ((σ ^ j) (u i)) ((σ ^ j) (v i))) b) :
    Offer G H s u v (2 * m * a + s.card * b) := by
  classical
  induction m generalizing u v s with
  | zero =>
    simp only [mul_zero, zero_mul, zero_add]
    apply offer_each hu hv he
    intro i hi
    obtain ⟨j,hj,h⟩ := hm _ hi
    simpa [show j = 0 by omega] using h
  | succ m ih =>
    let t := s.filter fun i => Loop G H (swap (u i) (v i)) b
    let r := s \ t
    have ht : t ⊆ s := Finset.filter_subset _ _
    have hrt : r ⊆ s := Finset.sdiff_subset
    have p : Offer G H t u v (t.card * b) :=
      offer_each (hu.mono ht) (hv.mono ht) (he.sub ht)
        (fun _ h => (Finset.mem_filter.mp h).2)
    have hmr : ∀ i ∈ r, ∃ j ≤ m,
        Loop G H (swap ((σ ^ j) ((σ ∘ u) i)) ((σ ^ j) ((σ ∘ v) i))) b := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨j,hj,h⟩ := hm i h₁
      cases j with
      | zero => exact (h₂ (Finset.mem_filter.mpr ⟨h₁, by simpa using h⟩)).elim
      | succ j =>
        refine ⟨j, by omega, ?_⟩
        simpa only [pow_succ, Perm.mul_apply, Function.comp_apply] using h
    have p' := ih (s := r) (inj_post σ (hu.mono hrt)) (inj_post σ (hv.mono hrt))
      ((he.sub hrt).post σ) hmr
    have p'' := p'.back (u := u) (v := v) hr (fun _ _ => rfl) (fun _ _ => rfl)
    have heq : t ∪ r = s := Finset.union_sdiff_of_subset ht
    have hdis : Disjoint t r := Finset.disjoint_sdiff
    have hcard : t.card + r.card = s.card := by rw [← Finset.card_union_of_disjoint hdis, heq]
    have pp := p.union p'' hdis (by rwa [heq]) (by rwa [heq]) (by rwa [heq])
    rw [heq] at pp
    refine pp.weaken ?_
    rw [← hcard]
    exact le_of_eq (by ring)

end Matchings

-- Flex bounds the cost of every matching up to a fixed size. Group incorrect labels by the
-- source and destination regions of a cover. From one large group extract a matching and
-- correct a whole batch without undoing any correct labels.
section Sorting
open Finset
variable {I : Type} {u v : I → V} {s : Finset I} {k q : ℕ} {T : Set V}

def Flex (G : SimpleGraph V) (H T : Set V) (k d : ℕ) : Prop :=
  ∀ {I : Type} {s : Finset I} {u v : I → V},
    s.card ≤ k → Set.InjOn u ↑s → Set.InjOn v ↑s → Sep s u v →
    (∀ i ∈ s, u i ∈ T) → (∀ i ∈ s, v i ∈ T) → Offer G H s u v d

lemma Flex.mono {T' : Set V} (h : Flex G H T k a) (ht : T' ⊆ T) (hd : a ≤ b) :
    Flex G H T' k b :=
  fun hs hu hv he pu pv =>
    (h hs hu hv he (fun i hi => ht (pu i hi)) (fun i hi => ht (pv i hi))).weaken hd

lemma spare [Fintype V] (s : Finset I) (u v : I → V)
    (hT : 3 * s.card ≤ T.ncard) :
    ∃ w : I → V, Set.InjOn w ↑s ∧ (∀ i ∈ s, w i ∈ T) ∧ Sep s u w ∧ Sep s v w := by
  classical
  let A := s.image u ∪ s.image v
  let B := T.toFinset \ A
  have hA : A.card ≤ s.card + s.card := (card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le)
  have hB : s.card ≤ B.card := by
    have h₁ := card_sdiff_add_card_inter T.toFinset A
    have h₂ := card_le_card (show T.toFinset ∩ A ⊆ A from inter_subset_right)
    have h₃ : T.toFinset.card = T.ncard := (Set.ncard_eq_toFinset_card' T).symm
    unfold B
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card B by simpa)
  let w := fun i => if hi : i ∈ s then (e ⟨i,hi⟩).val else u i
  have hw : ∀ i ∈ s, w i ∈ B := by
    intro i hi
    simp [w, hi]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj h
    simp only [w, dif_pos (show i ∈ s from hi), dif_pos (show j ∈ s from hj)] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · intro i hi
    simpa using (mem_sdiff.mp (hw i hi)).1
  · intro i hi j hj eq
    exact (mem_sdiff.mp (hw j hj)).2 (mem_union_left _ (eq ▸ mem_image_of_mem u hi))
  · intro i hi j hj eq
    exact (mem_sdiff.mp (hw j hj)).2 (mem_union_right _ (eq ▸ mem_image_of_mem v hi))

lemma Flex.across [Fintype V] {A B : Set V}
    (ha : Flex G H A k d) (hb : Flex G H B k d) (hAB : 3 * k ≤ (A ∩ B).ncard)
    (hs : s.card ≤ k) (hu : Set.InjOn u ↑s) (hv : Set.InjOn v ↑s) (he : Sep s u v)
    (pu : ∀ i ∈ s, u i ∈ A) (pv : ∀ i ∈ s, v i ∈ B) :
    Offer G H s u v (3*d) := by
  obtain ⟨w,hw,pw,huw,hvw⟩ := spare (T := A ∩ B) s u v (by omega)
  have p := ha hs hu hw huw pu (fun i hi => (pw i hi).1)
  have q := hb hs hv hw hvw pv (fun i hi => (pw i hi).2)
  exact (p.via q he hvw).weaken (by omega)

lemma many_disjoint (s : Finset I) (hu : Function.Injective u)
    (hv : Function.Injective v) (he : ∀ i ∈ s, u i ≠ v i) :
    ∃ t ⊆ s, Sep t u v ∧ s.card ≤ 3*t.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · exact ⟨∅, Subset.rfl, by simp [Sep], by simp⟩
    let A := s.filter fun j => u j = v i
    let B := s.filter fun j => v j = u i
    have hA : A.card ≤ 1 := card_le_one.mpr fun j hj l hl =>
      hu (((mem_filter.mp hj).2 : u j = v i).trans (mem_filter.mp hl).2.symm)
    have hB : B.card ≤ 1 := card_le_one.mpr fun j hj l hl =>
      hv (((mem_filter.mp hj).2 : v j = u i).trans (mem_filter.mp hl).2.symm)
    let r := s \ insert i (A ∪ B)
    have hrs : r ⊆ s := sdiff_subset
    have hir : i ∉ r := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    have hsmall : r ⊂ s := ⟨hrs, fun hs => hir (hs hi)⟩
    obtain ⟨t,ht,hsep,hcard⟩ := ih r hsmall (fun j hj => he j (hrs hj))
    have hit : i ∉ t := fun h => hir (ht h)
    refine ⟨insert i t, insert_subset hi (ht.trans hrs), ?_, ?_⟩
    · intro j hj l hl
      rcases mem_insert.mp hj with rfl|hj₁ <;> rcases mem_insert.mp hl with rfl|hl₁
      · exact he _ hi
      · exact fun e => (mem_sdiff.mp (ht hl₁)).2
          (mem_insert_of_mem (mem_union_right A (mem_filter.mpr ⟨hrs (ht hl₁), e.symm⟩)))
      · exact fun e => (mem_sdiff.mp (ht hj₁)).2
          (mem_insert_of_mem (mem_union_left B (mem_filter.mpr ⟨hrs (ht hj₁), e⟩)))
      · exact hsep _ hj₁ _ hl₁
    · have hm := (card_le_card (show s ∩ insert i (A ∪ B) ⊆ insert i (A ∪ B) from
          inter_subset_right)).trans (card_insert_le i (A ∪ B))
      have hm' := card_union_le A B
      have hr : r.card + (s ∩ insert i (A ∪ B)).card = s.card :=
        card_sdiff_add_card_inter _ _
      rw [card_insert_of_notMem hit]
      omega

structure Cover (G : SimpleGraph V) (H : Set V) (J : Type) (k d : ℕ) where
  zone : J → Set V
  color : V → J
  mem : ∀ x, x ∉ H → x ∈ zone (color x)
  flex : ∀ j, Flex G H (zone j) k d
  common : ∀ i j, 3 * k ≤ (zone i ∩ zone j).ncard

variable {J : Type} [Fintype V] [Fintype J]
def limit (J : Type) [Fintype J] (k : ℕ) := Fintype.card (J × J) * (3*k)

lemma Cover.pick (c : Cover G H J k d) (hk : 0 < k) (hf : Clear H f) (hg : Clear H g)
    (s : Finset (Fin n)) (hs : s.Nonempty) (hne : ∀ i ∈ s, f i ≠ g i) :
    ∃ t ⊆ s, 0 < t.card ∧ (limit J k < s.card → k ≤ t.card) ∧
      Offer G H t f g (3*d) := by
  classical
  by_cases h : limit J k < s.card
  · let φ : Fin n → J × J := fun i => (c.color (f i), c.color (g i))
    obtain ⟨⟨i,j⟩,_,hcard⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := s) (t := univ) (f := φ) (n := 3*k) (fun _ _ => mem_univ _)
      (by simpa only [card_univ, limit] using h)
    let r := s.filter fun l => φ l = (i,j)
    have hr : r ⊆ s := filter_subset _ _
    obtain ⟨b,hb,he,hcnt⟩ := many_disjoint r f.injective g.injective
      (fun l hl => hne l (hr hl))
    have hk' : k ≤ b.card := by
      change 3*k < r.card at hcard
      omega
    obtain ⟨t,ht,hkt⟩ := exists_subset_card_eq hk'
    refine ⟨t, ht.trans (hb.trans hr), hkt.symm ▸ hk, fun _ => hkt.ge, ?_⟩
    apply Flex.across (c.flex i) (c.flex j) (c.common i j) hkt.le
      f.injective.injOn g.injective.injOn (he.sub ht)
    · intro l hl
      have hh : φ l = (i,j) := (mem_filter.mp (hb (ht hl))).2
      have hi : c.color (f l) = i := congrArg Prod.fst hh
      rw [← hi]
      exact c.mem _ (hf _)
    · intro l hl
      have hh : φ l = (i,j) := (mem_filter.mp (hb (ht hl))).2
      have hj : c.color (g l) = j := congrArg Prod.snd hh
      rw [← hj]
      exact c.mem _ (hg _)
  · obtain ⟨i,hi⟩ := hs
    refine ⟨{i}, singleton_subset_iff.mpr hi, by simp, fun hh => (h hh).elim, ?_⟩
    apply Flex.across (c.flex (c.color (f i))) (c.flex (c.color (g i))) (c.common _ _)
      (by rw [card_singleton]; exact hk) f.injective.injOn g.injective.injOn
    · simpa [Sep] using hne i hi
    · simpa using c.mem _ (hf i)
    · simpa using c.mem _ (hg i)

def wrong [DecidableEq V] (f g : Fin n ↪ V) : Finset (Fin n) :=
  univ.filter fun i => f i ≠ g i

omit [Fintype V] in
lemma correct [DecidableEq V] {s : Finset (Fin n)}
    (hs : s ⊆ wrong f g) (hσ : Switches s f g σ) :
    (wrong (act σ f) g).card + s.card ≤ (wrong f g).card := by
  have he : wrong (act σ f) g ⊆ wrong f g \ s := by
    intro i hi
    have hne := (mem_filter.mp hi).2
    have hni : i ∉ s := fun h => hne (hσ.fst i h)
    apply Finset.mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hni⟩
    intro h
    apply hne
    rw [act_apply, hσ.rest, h]
    · intro j hj eq
      exact hni (f.injective eq ▸ hj)
    · intro j hj eq
      exact hni (g.injective (h.symm.trans eq) ▸ hj)
  exact (Nat.add_le_add_right (card_le_card he) _).trans (card_sdiff_add_card_eq_card hs).le

lemma Cover.sort [DecidableEq V] (c : Cover G H J k d) (hk : 0 < k)
    (hf : Clear H f) (hg : Clear H g) :
    ∃ m, Reach G f g m ∧ k * m ≤
      ((wrong f g).card + k * min (wrong f g).card (limit J k)) * (3*d) := by
  generalize he : (wrong f g).card = l
  induction l using Nat.strong_induction_on generalizing f with
  | h l ih =>
    rcases (wrong f g).eq_empty_or_nonempty with h|h
    · have eq : f = g := by
        ext i
        by_contra hne
        have hh : i ∈ wrong f g := mem_filter.mpr ⟨mem_univ _, hne⟩
        rw [h] at hh
        exact notMem_empty i hh
      subst f
      exact ⟨0, Reach.refl _, by simp⟩
    obtain ⟨t,ht,htp,hbig,hp⟩ := c.pick hk hf hg (wrong f g) h
      (fun _ hh => (mem_filter.mp hh).2)
    obtain ⟨σ,hσ,hst⟩ := hp
    have hc := correct ht hst
    let r := (wrong (act σ f) g).card
    have hrl : r < l := by unfold r; omega
    obtain ⟨m,hm,hk'⟩ := ih r hrl (hσ.clear hf) rfl
    have hle : k + (r + k * min r (limit J k)) ≤ l + k * min l (limit J k) := by
      by_cases hl : limit J k < l
      · have hkt := hbig (by omega)
        have hmin := Nat.mul_le_mul_left k (min_le_min_left (limit J k) hrl.le)
        rw [min_comm (limit J k), min_comm (limit J k)] at hmin
        change r + t.card ≤ _ at hc
        omega
      · rw [min_eq_left (by omega : r ≤ limit J k), min_eq_left (by omega : l ≤ limit J k)]
        have hh := Nat.mul_le_mul_left k hrl
        rw [Nat.mul_succ] at hh
        omega
    refine ⟨_, (hσ.moves _ hf).trans hm, ?_⟩
    rw [Nat.mul_add]
    refine (Nat.add_le_add_left hk' _).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ hle

end Sorting

-- A rotating set and independent outside positions give a flexible region. Each outside
-- position only needs a cheap link to one rotating position.
section Wheels
variable [DecidableEq V] {S B T : Set V} {k r m : ℕ}

structure Wheel (G : SimpleGraph V) (H S : Set V) (a m : ℕ) where
  spin : Perm V
  run : Loop G H spin a
  fixed : ∀ x, x ∉ S → spin x = x
  orbit : ∀ x ∈ S, ∀ y ∈ S, ∃ j ≤ m, (spin ^ j) x = y

def Link (G : SimpleGraph V) (H S : Set V) (d : ℕ) (x : V) : Prop :=
  ∃ y ∈ S, Loop G H (swap x y) d

lemma Link.weaken {x : V} (p : Link G H S a x) (h : a ≤ b) : Link G H S b x := by
  obtain ⟨y,hy,hm⟩ := p
  exact ⟨y,hy,hm.weaken h⟩

variable {I : Type} {s : Finset I} {u v : I → V}

lemma Wheel.through (c : Wheel G H S a m)
    (hu : Set.InjOn u ↑s) (hv : Set.InjOn v ↑s) (he : Sep s u v)
    (pu : ∀ i ∈ s, u i ∈ S) (pv : ∀ i ∈ s, v i ∉ S ∧ Link G H S b (v i)) :
    Offer G H s u v (2 * m * a + s.card * b) := by
  apply sweep c.run m hu hv he
  intro i hi
  obtain ⟨hne,y,hy,hs⟩ := pv _ hi
  obtain ⟨j,hj,heq⟩ := c.orbit _ (pu _ hi) y hy
  have hfix : (c.spin ^ j) (v i) = v i := by
    clear heq hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ, Perm.mul_apply, c.fixed _ hne]
      exact ih
  exact ⟨j,hj,by rw [heq, hfix, swap_comm]; exact hs⟩

variable [Fintype V]

lemma Wheel.core (c : Wheel G H S a m)
    (hb : 3 * k ≤ B.ncard) (hB : ∀ x ∈ B, x ∉ S ∧ Link G H S b x) :
    Flex G H S k (3 * (2*m*a + k*b)) := by
  intro I s u v hk hu hv he pu pv
  obtain ⟨w,hw,pw,huw,hvw⟩ := spare (T := B) s u v (by omega)
  have hw' := fun i hi => hB _ (pw i hi)
  have p := c.through hu hw huw pu hw'
  have q := c.through hv hw hvw pv hw'
  exact (p.via q he hvw).weaken (by have := Nat.mul_le_mul_right b hk; omega)

lemma Wheel.into (c : Wheel G H S a m)
    (hb : 3*k ≤ B.ncard) (hB : ∀ x ∈ B, x ∉ S ∧ Link G H S b x)
    (hs : s.card ≤ k) (hu : Set.InjOn u ↑s) (hv : Set.InjOn v ↑s) (he : Sep s u v)
    (pu : ∀ i ∈ s, u i ∈ S) (pv : ∀ i ∈ s, v i ∈ S ∨ Link G H S d (v i)) :
    Offer G H s u v (3 * (2*m*a + k*b) + (2*m*a + k*d)) := by
  classical
  let t := s.filter fun i => v i ∈ S
  let r := s \ t
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hr : r ⊆ s := Finset.sdiff_subset
  have htr : t ∪ r = s := Finset.union_sdiff_of_subset ht
  have hdis : Disjoint t r := Finset.disjoint_sdiff
  have p : Offer G H t u v (3 * (2*m*a + k*b)) :=
    c.core hb hB ((Finset.card_le_card ht).trans hs) (hu.mono ht) (hv.mono ht) (he.sub ht)
      (fun i hi => pu i (ht hi)) (fun i hi => (Finset.mem_filter.mp hi).2)
  have p' : Offer G H r u v (2*m*a + r.card*d) := by
    apply c.through (hu.mono hr) (hv.mono hr) (he.sub hr) (fun i hi => pu i (hr hi))
    intro i hi
    obtain ⟨his,hit⟩ := Finset.mem_sdiff.mp hi
    have hne : v i ∉ S := fun h => hit (Finset.mem_filter.mpr ⟨his,h⟩)
    exact ⟨hne, (pv i his).resolve_left hne⟩
  have pp := p.union p' hdis (by rwa [htr]) (by rwa [htr]) (by rwa [htr])
  rw [htr] at pp
  exact pp.weaken (by have := Nat.mul_le_mul_right d ((Finset.card_le_card hr).trans hs); omega)

def wheelBound (a m k b d : ℕ) := 3 * (3 * (2*m*a + k*b) + (2*m*a + k*d))

lemma Wheel.flex (c : Wheel G H S a m)
    (hS : 3*k ≤ S.ncard) (hb : 3*k ≤ B.ncard)
    (hB : ∀ x ∈ B, x ∉ S ∧ Link G H S b x)
    (hT : ∀ x ∈ T, x ∈ S ∨ Link G H S d x) :
    Flex G H T k (wheelBound a m k b d) := by
  intro I s u v hk hu hv he pu pv
  obtain ⟨w,hw,pw,huw,hvw⟩ := spare (T := S) s u v (by omega)
  have p := c.into hb hB hk hw hu huw.symm pw (fun i hi => hT _ (pu i hi))
  have q := c.into hb hB hk hw hv hvw.symm pw (fun i hi => hT _ (pv i hi))
  exact (p.symm.via q.symm he hvw).weaken (by unfold wheelBound; omega)

end Wheels

section Rings
variable [DecidableEq V] {x y z u : V} {l : List V}

lemma skip (e : G.Adj x y) (e' : G.Adj y z) (hne : x ≠ z) :
    Plays G ({x,y} : Set V) {z,y} (swap x z) 2 := by
  have a₁ := transfer2 e' e.ne.symm hne.symm
  have a₂ := transfer2 e hne e'.ne
  have a₃ : Loop G ({z,y} : Set V) (swap y z) 0 := by
    refine ⟨?_, ?_⟩
    · intro t
      rcases eq_or_ne t y with rfl|ty
      · simp
      rcases eq_or_ne t z with rfl|tz
      · simp
      simp [swap_apply_of_ne_of_ne ty tz]
    · intro n f hf
      have hfix : act (swap y z) f = f := by
        ext i
        have hne' := hf i
        simp at hne'
        exact swap_apply_of_ne_of_ne hne'.2 hne'.1
      rw [hfix]
      exact Reach.refl _
  rw [Set.pair_comm y x, Set.pair_comm z x] at a₁
  rw [Set.pair_comm y z] at a₂
  have h := (a₁.thenDo a₂).thenDo a₃
  rw [← mul_assoc, mul_swap_eq_swap_mul (swap y z) x y, swap_apply_of_ne_of_ne e.ne hne,
    swap_apply_left, mul_assoc, swap_mul_self, mul_one] at h
  exact h

lemma slideList (l : List V) (h : (u :: (l ++ [x])).IsChain G.Adj)
    (hy : y ∉ u :: (l ++ [x])) :
    Plays G ({x,y} : Set V) {u,y} (u :: (l ++ [x])).formPerm (l.length+1) := by
  induction l generalizing u with
  | nil =>
    simp only [List.nil_append, List.isChain_cons_cons] at h
    simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hy
    simpa [swap_comm x u] using transfer2 h.1.symm (Ne.symm hy.2) (Ne.symm hy.1)
  | cons v l ih =>
    rw [List.cons_append, List.isChain_cons_cons] at h
    rw [List.cons_append, List.mem_cons, not_or] at hy
    have e := transfer2 h.1.symm (Ne.symm (show y ≠ v from fun heq =>
      hy.2 (List.mem_cons.mpr (Or.inl heq)))) (Ne.symm hy.1)
    rw [List.cons_append, List.formPerm_cons_cons]
    rw [swap_comm v u] at e
    exact (ih h.2 hy.2).thenDo e

lemma rotateTwo (e : G.Adj x y) (ey : G.Adj y u)
    (hc : (u :: (l ++ [x])).IsChain G.Adj) (hn : (x :: y :: u :: l).Nodup) :
    Loop G ({x,y} : Set V) (u::l).formPerm (l.length+3) := by
  have hy : y ∉ u :: (l ++ [x]) := by
    have hh := hn.tail.notMem
    simp at hh
    simp [hh, e.ne.symm]
  have hxu : x ≠ u := fun h => hn.notMem (by simp [h])
  have hn' : (x :: u :: l).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hn.notMem (List.mem_cons_of_mem _ h), hn.tail.tail⟩
  have p := slideList l hc hy
  have hp : (u :: (l ++ [x])).formPerm = swap x u * (u :: l).formPerm := by
    simpa only [List.rotate_cons_succ, List.rotate_zero, List.cons_append,
      List.formPerm_cons_cons] using List.formPerm_rotate_one _ hn'
  rw [hp] at p
  have t := p.thenDo (skip e ey hxu).inv
  rw [swap_inv, ← mul_assoc, swap_mul_self, one_mul] at t
  exact t

lemma listOrbit (hn : l.Nodup) (hx : x ∈ l) (hy : y ∈ l) :
    ∃ j ≤ l.length, (l.formPerm ^ j) x = y := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hy
  by_cases h : i ≤ j
  · refine ⟨j-i, by omega, ?_⟩
    rw [List.formPerm_pow_apply_getElem l hn]
    simp [Nat.add_sub_of_le h, Nat.mod_eq_of_lt hj]
  · refine ⟨j+l.length-i, by omega, ?_⟩
    rw [List.formPerm_pow_apply_getElem l hn]
    have heq : (i + (j + l.length - i)) % l.length = j := by
      rw [Nat.add_sub_of_le (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    simp only [heq]

structure Circuit (G : SimpleGraph V) (x y : V) (l : List V) : Prop where
  distinct : (x::y::l).Nodup
  chain : (x::y::(l ++ [x])).IsChain G.Adj
  large : 2 ≤ l.length

def cells (l : List V) : Set V := {t | t ∈ l}

lemma cells_count (hn : l.Nodup) : (cells l).ncard = l.length := by
  have h : cells l = (l.toFinset : Set V) := by ext; simp [cells]
  rw [h, Set.ncard_coe_finset, List.toFinset_card_of_nodup hn]

lemma Circuit.wheel (h : Circuit G x y l) :
    Nonempty (Wheel G {x,y} (cells l) (l.length + 2) l.length) := by
  refine ⟨l.formPerm, ?_, fun _ hn => List.formPerm_apply_of_notMem hn, ?_⟩
  · cases l with
    | nil => have := h.large; simp at this
    | cons u l =>
      have hc := h.chain
      rw [List.cons_append, List.isChain_cons_cons, List.isChain_cons_cons] at hc
      exact rotateTwo hc.1 hc.2.1 hc.2.2 h.distinct
  · exact fun _ ht _ hs => listOrbit h.distinct.tail.tail ht hs

end Rings

section Travel
variable {C S : Set V} {x y z u v t : V}

def Join (G : SimpleGraph V) (C : Set V) (x y : V) :=
  ∃ (hx : x ∈ C) (hy : y ∈ C), (G.induce C).Reachable ⟨x,hx⟩ ⟨y,hy⟩

lemma Join.ends (h : Join G C x y) : x ∈ C ∧ y ∈ C := by
  obtain ⟨hx,hy,_⟩ := h
  exact ⟨hx,hy⟩

lemma Join.self (hx : x ∈ C) : Join G C x x := ⟨hx,hx,.rfl⟩

lemma Join.edge (e : G.Adj x y) (hx : x ∈ C) (hy : y ∈ C) : Join G C x y :=
  ⟨hx,hy,SimpleGraph.Adj.reachable e⟩

lemma Join.symm (h : Join G C x y) : Join G C y x := by
  obtain ⟨hx,hy,h⟩ := h
  exact ⟨hy,hx,h.symm⟩

lemma Join.trans (p : Join G C x y) (q : Join G C y z) : Join G C x z := by
  obtain ⟨hx,hy,p⟩ := p
  obtain ⟨_,hz,q⟩ := q
  exact ⟨hx,hz,p.trans q⟩

lemma Join.induct {P : V → Prop} (h : Join G C x y) (h₀ : P x)
    (h₁ : ∀ u ∈ C, ∀ v ∈ C, G.Adj u v → P u → P v) : P y := by
  obtain ⟨hx,hy,⟨p⟩⟩ := h
  suffices ∀ a b : C, (G.induce C).Walk a b → P a.val → P b.val from
    this ⟨x,hx⟩ ⟨y,hy⟩ p h₀
  intro a b w
  induction w with
  | nil => exact id
  | @cons a b c e w ih => exact fun ha => ih (h₁ a a.property b b.property e ha)

lemma Join.mono (p : Join G C x y) (h : C ⊆ S) : Join G S x y :=
  p.induct (P := fun t => Join G S x t) (.self (h p.ends.1)) fun _ hu _ hv e hu' =>
    hu'.trans (.edge e (h hu) (h hv))

def FixOff (C : Set V) (σ : Perm V) := ∀ x ∉ C, σ x = x

lemma FixOff.inv (h : FixOff C σ) : FixOff C σ⁻¹ := by
  intro t ht
  exact σ.injective (by simp [h t ht])

lemma FixOff.mul (h : FixOff C σ) (p : FixOff C τ) : FixOff C (σ * τ) := by
  intro t ht
  rw [Perm.mul_apply, p t ht, h t ht]

lemma FixOff.mem (h : FixOff C σ) (hx : x ∈ C) : σ x ∈ C := by
  by_contra he
  exact he ((σ.injective (h _ he)).symm ▸ hx)

lemma FixOff.mono (h : FixOff C σ) (hc : C ⊆ S) : FixOff S σ :=
  fun t ht => h t (fun hh => ht (hc hh))

lemma alongWalk [DecidableEq V] {p q : C} (w : (G.induce C).Walk p q) (ht : t ∉ C) :
    ∃ σ, Plays G ({p.val,t} : Set V) {q.val,t} σ w.length ∧ FixOff C σ := by
  induction w with
  | nil => exact ⟨_, Plays.one, fun _ _ => rfl⟩
  | @cons p r q e w ih =>
    obtain ⟨σ,hσ,hf⟩ := ih
    have e' : G.Adj p.val r.val := e
    have h₁ : p.val ≠ t := fun h => ht (h ▸ p.property)
    have h₂ : r.val ≠ t := fun h => ht (h ▸ r.property)
    rw [Walk.length_cons, Nat.add_comm]
    refine ⟨_, (transfer2 e' h₁ h₂).thenDo hσ, hf.mul ?_⟩
    intro a ha
    exact swap_apply_of_ne_of_ne (fun h => ha (h.symm ▸ p.property))
      (fun h => ha (h.symm ▸ r.property))

lemma Join.move [Fintype V] (h : Join G C x y) (ht : t ∉ C) :
    ∃ σ, Plays G ({x,t} : Set V) {y,t} σ (Fintype.card V) ∧ FixOff C σ := by
  classical
  obtain ⟨hx,hy,h⟩ := h
  obtain ⟨w,hw⟩ := h.exists_isPath
  obtain ⟨σ,hσ,hf⟩ := alongWalk w ht
  exact ⟨σ,hσ.weaken (hw.length_lt.le.trans (Fintype.card_subtype_le _)),hf⟩

def Robust (G : SimpleGraph V) (C : Set V) : Prop :=
  ∀ t, ∀ x ∈ C, ∀ y ∈ C, x ≠ t → y ≠ t → Join G (C \ {t}) x y

lemma Robust.move [Fintype V] (h : Robust G C) (hx : x ∈ C) (hy : y ∈ C)
    (hxt : x ≠ t) (hyt : y ≠ t) :
    ∃ σ, Plays G ({x,t} : Set V) {y,t} σ (Fintype.card V) ∧ FixOff C σ := by
  obtain ⟨σ,hσ,hf⟩ := (h t x hx y hy hxt hyt).move (t := t) (by simp)
  exact ⟨σ, hσ, hf.mono Set.sdiff_subset⟩

lemma Robust.pair [Fintype V] (h : Robust G C) (hx : x ∈ C) (hy : y ∈ C)
    (hu : u ∈ C) (hv : v ∈ C) (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ σ, Plays G ({x,y} : Set V) {u,v} σ (2 * Fintype.card V) ∧ FixOff C σ := by
  rw [two_mul]
  by_cases h₁ : y = u
  · subst y
    obtain ⟨σ,hσ,hf⟩ := Robust.move h hx hv hxy huv.symm
    rw [Set.pair_comm u v]
    exact ⟨σ,hσ.weaken (by omega),hf⟩
  obtain ⟨σ,hσ,hf⟩ := Robust.move h hx hu hxy (Ne.symm h₁)
  obtain ⟨τ,hτ,hg⟩ := Robust.move h hy hv h₁ huv.symm
  rw [Set.pair_comm y u, Set.pair_comm v u] at hτ
  exact ⟨_, hσ.thenDo hτ, hg.mul hf⟩

end Travel

section Robustness
variable {C : Set V} {x y z u v : V} {l : List V}

lemma chainJoin (hc : List.IsChain G.Adj l) (hC : ∀ w ∈ l, w ∈ C)
    (hx : x ∈ l) (hy : y ∈ l) : Join G C x y := by
  induction l generalizing x y with
  | nil => simp at hx
  | cons a l ih =>
    rcases l with _ | ⟨b,l⟩
    · simp at hx hy
      subst x y
      exact .self (hC _ (by simp))
    obtain ⟨e,ht⟩ := List.isChain_cons_cons.mp hc
    have h' := fun w hw => hC w (List.mem_cons_of_mem _ hw)
    have hb : b ∈ b::l := List.mem_cons_self
    have p := Join.edge e (hC _ List.mem_cons_self) (h' b hb)
    rcases List.mem_cons.mp hx with rfl|hx'
    · rcases List.mem_cons.mp hy with rfl|hy'
      · exact .self p.ends.1
      exact p.trans (ih ht h' hb hy')
    rcases List.mem_cons.mp hy with rfl|hy'
    · exact (ih ht h' hx' hb).trans p.symm
    exact ih ht h' hx' hy'

lemma robustList {a : V} (hn : (a::l).Nodup) (hc : (a::(l ++ [a])).IsChain G.Adj) :
    Robust G (cells (a::l)) := by
  intro t x hx y hy hxt hyt
  change x ∈ a::l at hx
  change y ∈ a::l at hy
  by_cases ht : t = a
  · subst t
    have hl : l.IsChain G.Adj := (show (l ++ [a]).IsChain G.Adj from hc.tail).left_of_append
    refine chainJoin hl ?_ ((List.mem_cons.mp hx).resolve_left hxt)
      ((List.mem_cons.mp hy).resolve_left hyt)
    exact fun _ hw => ⟨List.mem_cons_of_mem _ hw, fun h => hn.notMem (show a ∈ l from
      (show _ = a from h) ▸ hw)⟩
  by_cases htl : t ∈ l
  · obtain ⟨p,q,rfl⟩ := List.append_of_mem htl
    have hp : (a::p).IsChain G.Adj := by
      rw [List.append_assoc, List.cons_append, ← List.cons_append] at hc
      exact hc.left_of_append
    have hq : (q ++ [a]).IsChain G.Adj := by
      rw [List.append_assoc, List.cons_append] at hc
      exact ((List.isChain_cons_split.mp hc).2).tail
    have htp : t ∉ p := fun h => (List.nodup_append.mp hn.tail).2.2 t h t List.mem_cons_self rfl
    have htq : t ∉ q := (List.nodup_append.mp hn.tail).2.1.notMem
    have first : ∀ w ∈ a::p, w ∈ cells (a::(p ++ t::q)) \ {t} := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · exact ⟨List.mem_cons_self,Ne.symm ht⟩
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ hw),
        fun h => htp ((show w = t from h) ▸ hw)⟩
    have last : ∀ w ∈ q ++ [a], w ∈ cells (a::(p ++ t::q)) \ {t} := by
      intro w hw
      rcases List.mem_append.mp hw with hw|hw
      · exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw)),
          fun h => htq ((show w = t from h) ▸ hw)⟩
      have hw' := List.mem_singleton.mp hw
      subst w
      exact ⟨List.mem_cons_self,Ne.symm ht⟩
    have via : ∀ w ∈ a::(p ++ t::q), w ≠ t → Join G (cells (a::(p ++ t::q)) \ {t}) w a := by
      intro w hw hwt
      rcases List.mem_cons.mp hw with rfl|hw
      · exact .self (first _ List.mem_cons_self)
      rcases List.mem_append.mp hw with hw|hw
      · exact chainJoin hp first (List.mem_cons_of_mem _ hw) List.mem_cons_self
      exact chainJoin hq last (List.mem_append_left _ ((List.mem_cons.mp hw).resolve_left hwt))
        List.mem_concat_self
    exact (via x hx hxt).trans (via y hy hyt).symm
  · rw [← List.cons_append] at hc
    refine chainJoin hc.left_of_append ?_ hx hy
    intro w hw
    refine ⟨hw, ?_⟩
    intro he
    have hw' : t ∈ a::l := (show w = t from he) ▸ hw
    exact htl ((List.mem_cons.mp hw').resolve_left ht)

lemma Circuit.robust (r : Circuit G x y l) : Robust G (cells (x::y::l)) :=
  robustList r.distinct (by simpa only [List.cons_append] using r.chain)

lemma Join.neighbor (h : Join G C x y) (hxy : x ≠ y) : ∃ u ∈ C, G.Adj x u := by
  obtain ⟨hx,hy,h⟩ := h
  obtain ⟨u,e⟩ := h.nonempty_neighborSet_left
    (fun eq => hxy (congrArg Subtype.val eq))
  exact ⟨_,u.property,e⟩

lemma third [Finite V] (hC : 3 ≤ C.ncard) (x y : V) : ∃ z ∈ C, z ≠ x ∧ z ≠ y := by
  by_contra! h
  have hs : C ⊆ ({x,y} : Set V) := by
    intro z hz
    by_cases e : z = x
    · exact Or.inl e
    exact Or.inr (h _ hz e)
  have h₁ := (Set.ncard_le_ncard hs).trans (Set.ncard_insert_le x {y})
  rw [Set.ncard_singleton] at h₁
  omega

lemma Robust.two [Finite V] (h : Robust G C) (hC : 3 ≤ C.ncard) (hx : x ∈ C) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ G.Adj x u ∧ G.Adj x v := by
  obtain ⟨y,hy,hyx,_⟩ := third hC x x
  obtain ⟨z,hz,hzx,hzy⟩ := third hC x y
  obtain ⟨u,hu,e⟩ := (h z _ hx _ hy hzx.symm hzy.symm).neighbor hyx.symm
  obtain ⟨v,hv,e'⟩ := (h u _ hx _ hz e.ne (Ne.symm hu.2)).neighbor hzx.symm
  exact ⟨_,hu.1,_,hv.1,Ne.symm hv.2,e,e'⟩

end Robustness

-- With two blanks on a cycle, a neighboring vertex can exchange with a vertex on the cycle.
-- Propagate such a link along an exterior path by using cycles through its edges.
section Ports

variable {C S : Set V} {x y z u v t p q : V}

structure Hub (G : SimpleGraph V) (x y : V) (C : Set V) (N : ℕ) where
  hx : x ∈ C
  hy : y ∈ C
  diff : x ≠ y
  large : 4 ≤ C.ncard
  rob : Robust G C
  rot : Wheel G {x,y} (C \ {x,y}) N N

lemma Circuit.hub [Fintype V] {l : List V} (r : Circuit G x y l) :
    Nonempty (Hub G x y (cells (x::y::l)) (Fintype.card V)) := by
  classical
  have hx : x ∈ cells (x::y::l) := List.mem_cons_self
  have hy : y ∈ cells (x::y::l) := List.mem_cons_of_mem _ List.mem_cons_self
  have hxy : x ≠ y := fun h => r.distinct.notMem (by simp [h])
  have hcount := cells_count r.distinct
  simp only [List.length_cons] at hcount
  have hk : l.length + 2 ≤ Fintype.card V := by
    rw [← hcount]
    simpa using Set.ncard_le_ncard (Set.subset_univ (cells (x::y::l)))
  have he : cells (x::y::l) \ {x,y} = cells l := by
    ext w
    have hh : x ∉ l := fun h => r.distinct.notMem (List.mem_cons_of_mem _ h)
    have h' := r.distinct.tail.notMem
    simp only [cells, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, List.mem_cons]
    grind
  obtain ⟨c⟩ := r.wheel
  refine ⟨hx, hy, hxy, by have := r.large; omega, r.robust, ?_⟩
  rw [he]
  refine ⟨c.spin, c.run.weaken hk, c.fixed, ?_⟩
  intro u hu v hv
  obtain ⟨j,hj,e⟩ := c.orbit u hu v hv
  exact ⟨j,by omega,e⟩

lemma Wheel.moves [Finite V] {m : ℕ} (c : Wheel G H S a m) (hs : 2 ≤ S.ncard)
    (hp : p ∈ S) : c.spin p ≠ p := by
  intro h
  have hfix : ∀ j : ℕ, (c.spin ^ j) p = p := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, Perm.mul_apply, h, ih]
  have hsub : S ⊆ ({p} : Set V) := by
    intro q hq
    obtain ⟨j,_,hj⟩ := c.orbit p hp q hq
    exact hj.symm.trans (hfix j)
  have h₁ := Set.ncard_le_ncard hsub
  rw [Set.ncard_singleton] at h₁
  omega

variable [Fintype V] [DecidableEq V]

lemma Hub.direct (h : Hub G x y C (Fintype.card V))
    (hz : z ∉ C) (hu : u ∈ C) (e : G.Adj u z) :
    Link G {x,y} (C \ {x,y}) (4 * Fintype.card V + 6) z := by
  obtain ⟨v,hv,w,hw,hvw,ev,ew⟩ := Robust.two h.rob (by have := h.large; omega) hu
  obtain ⟨σ,hσ,hf⟩ := Robust.pair h.rob h.hx h.hy hu hw h.diff ew.ne
  have hswap := Plays.exchangeAt e ev ew (fun he => hz (he.symm ▸ hv))
    (fun he => hz (he.symm ▸ hw)) hvw
  have hc := hσ.inv.conj hswap
  rw [hf.inv z hz] at hc
  refine ⟨_, ⟨hf.inv.mem hv, ?_⟩, hc.weaken (by omega)⟩
  intro hm
  have hh := (hσ.inv.mask v).mp hm
  exact (show v ≠ u from ev.ne.symm) (Or.resolve_right hh hvw)

def Escape (G : SimpleGraph V) (C : Set V) (p q : V) :=
  ∃ w ∈ C, Join G ((insert w Cᶜ) \ {q}) p w

omit [Fintype V] [DecidableEq V] in
lemma escape_of_join (hp : p ∉ C) (hu : u ∈ C) (h : Join G ({q}ᶜ : Set V) p u) :
    Escape G C p q := by
  suffices Escape G C p q ∨ Join G (Cᶜ \ {q}) p u from
    this.resolve_right fun hh => hh.ends.2.1 hu
  apply h.induct (P := fun t => Escape G C p q ∨ Join G (Cᶜ \ {q}) p t)
  · exact Or.inr (.self ⟨hp,h.ends.1⟩)
  intro a ha b hb e h₁
  rcases h₁ with h₁|h₁
  · exact Or.inl h₁
  by_cases hbc : b ∈ C
  · have h' : Cᶜ \ {q} ⊆ (insert b Cᶜ) \ {q} :=
      fun _ ht => ⟨Or.inr ht.1,ht.2⟩
    exact Or.inl ⟨b,hbc,(h₁.mono h').trans (.edge e (h' h₁.ends.2)
      ⟨Set.mem_insert _ _,hb⟩)⟩
  exact Or.inr (h₁.trans (.edge e h₁.ends.2 ⟨hbc,hb⟩))

lemma Hub.thread (h : Hub G x y C (Fintype.card V))
    (hp : p ∉ C) (hq : q ∉ C) (e : G.Adj p q) (ep : Escape G C p q) (eq : Escape G C q p) :
    ∃ σ, Loop G {x,y} σ (6 * Fintype.card V + 1) ∧ σ p = q ∧
      ∀ r ∈ C \ {x,y}, ∀ s ∈ C \ {x,y}, r ≠ s →
        σ r ∈ C \ {x,y} ∨ σ s ∈ C \ {x,y} := by
  obtain ⟨w,hw,ew⟩ := ep
  obtain ⟨v,hv,ev⟩ := eq
  obtain ⟨t,ht,htv,htw⟩ := third (by have := h.large; omega : 3 ≤ C.ncard) v w
  obtain ⟨α,hα,fα⟩ := Robust.pair h.rob h.hx h.hy hv ht h.diff htv.symm
  obtain ⟨β,hβ,fβ⟩ := Join.move ev.symm (t := t)
    (fun he => he.1.elim htv (fun hn => hn ht))
  obtain ⟨γ,hγ,fγ⟩ := Join.move ew (t := t)
    (fun he => he.1.elim htw (fun hn => hn ht))
  obtain ⟨δ,hδ,fδ⟩ := Robust.pair h.rob hw ht h.hx h.hy htw.symm h.diff
  have hstep := transfer2 e.symm (fun h => hq (h.symm ▸ ht)) (fun h => hp (h.symm ▸ ht))
  have H := (((hα.thenDo hβ).thenDo hstep).thenDo hγ).thenDo hδ
  refine ⟨_,H.weaken (by omega),?_,?_⟩
  · simp only [Perm.mul_apply, fα p hp, fβ p (by simp), swap_apply_right, fγ q (by simp), fδ q hq]
  have good : ∀ r ∈ C \ {x,y}, α r ≠ w →
      (δ * (γ * (swap q p * (β * α)))) r ∈ C \ {x,y} := by
    intro r hr hne
    have hr' := fα.mem hr.1
    have hnv : α r ≠ v := fun hh => hr.2 ((hα.mask _).mp (Or.inl hh))
    have hnp : α r ≠ p := fun hh => hp (hh ▸ hr')
    have hnq : α r ≠ q := fun hh => hq (hh ▸ hr')
    refine ⟨?_, fun hh => hr.2 ((H.mask _).mp hh)⟩
    have hβ' := fβ (α r) (fun he => he.1.elim hnv (fun hn => hn hr'))
    have hγ' := fγ (α r) (fun he => he.1.elim hne (fun hn => hn hr'))
    simp only [Perm.mul_apply, hβ', swap_apply_of_ne_of_ne hnq hnp, hγ']
    exact fδ.mem hr'
  intro r hr s hs hrs
  rcases eq_or_ne (α r) w with h₁|h₁
  · exact Or.inr (good _ hs (fun h₂ => hrs (α.injective (h₁.trans h₂.symm))))
  exact Or.inl (good _ hr h₁)

lemma Hub.step (h : Hub G x y C (Fintype.card V)) (hp : p ∉ C) (hq : q ∉ C)
    (e : G.Adj p q) (ep : Escape G C p q) (eq : Escape G C q p)
    (hl : Link G {x,y} (C \ {x,y}) d p) :
    Link G {x,y} (C \ {x,y}) (d + (14 * Fintype.card V + 2)) q := by
  obtain ⟨σ,hσ,hpq,hgood⟩ := h.thread hp hq e ep eq
  obtain ⟨r,hr,hr'⟩ := hl
  have hcard : 2 ≤ (C \ {x,y}).ncard := by
    have h₁ := Set.ncard_sdiff_add_ncard_of_subset (show ({x,y} : Set V) ⊆ C from
      Set.insert_subset h.hx (Set.singleton_subset_iff.mpr h.hy))
    rw [Set.ncard_pair h.diff] at h₁
    have := h.large
    omega
  have hr₂ : h.rot.spin r ∈ C \ {x,y} :=
    FixOff.mem (C := C \ {x,y}) h.rot.fixed hr
  rcases hgood _ hr _ hr₂ (h.rot.moves hcard hr).symm with he|he
  · have t := hσ.conj hr'
    rw [hpq] at t
    exact ⟨_,he,t.weaken (by omega)⟩
  · have t := hσ.conj (h.rot.run.conj hr')
    rw [h.rot.fixed p (fun he => hp he.1), hpq] at t
    exact ⟨_,he,t.weaken (by omega)⟩

end Ports

section Neighborhood
variable {C X : Set V} {x y z p q : V}

def Road (G : SimpleGraph V) (X : Set V) (d : ℕ) (p q : V) : Prop :=
  ∃ (hp : p ∈ X) (hq : q ∈ X) (w : (G.induce X).Walk ⟨p,hp⟩ ⟨q,hq⟩), w.length ≤ d

def Near (G : SimpleGraph V) (X C : Set V) (d : ℕ) : Set V :=
  {z | ∃ p ∈ C, Road G X d p z}

lemma Road.ends (r : Road G X a p q) : p ∈ X ∧ q ∈ X := by
  obtain ⟨hp,hq,_⟩ := r
  exact ⟨hp,hq⟩

lemma Road.refl (hp : p ∈ X) : Road G X d p p := ⟨hp,hp,.nil,Nat.zero_le _⟩

lemma Road.mono (r : Road G X a p q) (h : a ≤ b) : Road G X b p q := by
  obtain ⟨hp,hq,w,hl⟩ := r
  exact ⟨hp,hq,w,hl.trans h⟩

lemma Road.symm (r : Road G X a p q) : Road G X a q p := by
  obtain ⟨hp,hq,w,hl⟩ := r
  exact ⟨hq,hp,w.reverse,by simpa using hl⟩

lemma Road.trans (r : Road G X a p q) (s : Road G X b q z) : Road G X (a+b) p z := by
  obtain ⟨hp,hq,w,hl⟩ := r
  obtain ⟨_,hz,v,hv⟩ := s
  exact ⟨hp,hz,w.append v,by rw [Walk.length_append]; exact Nat.add_le_add hl hv⟩

lemma Road.extend (r : Road G X a p q) (e : G.Adj q z) (hz : z ∈ X) :
    Road G X (a+1) p z :=
  r.trans ⟨r.ends.2,hz,.cons (show (G.induce X).Adj ⟨q,r.ends.2⟩ ⟨z,hz⟩ from e) .nil, le_rfl⟩

lemma near_mono (h : a ≤ b) : Near G X C a ⊆ Near G X C b := by
  rintro z ⟨p,hp,r⟩
  exact ⟨p,hp,r.mono h⟩

lemma seed_near (h : C ⊆ X) : C ⊆ Near G X C d := fun z hz =>
  ⟨z,hz,.refl (h hz)⟩

lemma near_sub : Near G X C d ⊆ X := by
  rintro z ⟨_,_,r⟩
  exact r.ends.2

lemma Robust.join (h : Robust G X) (hX : 3 ≤ X.ncard) [Finite V]
    (hp : p ∈ X) (hq : q ∈ X) : Join G X p q := by
  obtain ⟨t,_,hpt,hqt⟩ := third hX p q
  exact (h _ _ hp _ hq hpt.symm hqt.symm).mono Set.sdiff_subset

def Span (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, Join G X p q

lemma Span.grow (h : Span G X) (hs : C ⊆ X) (hne : C.Nonempty)
    (hmiss : ¬ X ⊆ C) : ∃ p ∈ C, ∃ q ∈ X, q ∉ C ∧ G.Adj p q := by
  by_contra! hc
  apply hmiss
  obtain ⟨p,hp⟩ := hne
  intro q hq
  exact (h p (hs hp) q hq).induct (P := fun z => z ∈ C) hp
    (fun u _ v hv e hu => by by_contra h'; exact hc u hu v hv h' e)

lemma Span.size [Finite V] (h : Span G X) (hs : C ⊆ X) (hne : C.Nonempty)
    (d : ℕ) :
    X ⊆ Near G X C d ∨ C.ncard + d ≤ (Near G X C d).ncard := by
  induction d with
  | zero => exact Or.inr (by simpa using Set.ncard_le_ncard (seed_near (G := G) (d := 0) hs))
  | succ d ih =>
    have inc : Near G X C d ⊆ Near G X C (d+1) := near_mono (Nat.le_succ _)
    by_cases hall : X ⊆ Near G X C d
    · exact Or.inl (hall.trans inc)
    obtain ⟨p,hp,q,hq,hq',e⟩ := Span.grow h near_sub (hne.mono (seed_near hs)) hall
    obtain ⟨z,hz,r⟩ := hp
    have he : q ∈ Near G X C (d+1) := ⟨z,hz,r.extend e hq⟩
    have ht := Set.ncard_lt_ncard (show Near G X C d ⊂ Near G X C (d+1)
      from ⟨inc, fun h => hq' (h he)⟩)
    have := ih.resolve_left hall
    right
    omega

variable [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma Hub.esc (h : Hub G x y C (Fintype.card V)) (hr : Robust G X)
    (hc : C ⊆ X) (hp : p ∈ X) (hp' : p ∉ C) (hq : q ∉ C) (hpq : p ≠ q) :
    Escape G C p q := by
  have hxq : x ≠ q := fun he => hq (he ▸ h.hx)
  exact escape_of_join hp' h.hx ((hr q p hp x (hc h.hx) hpq hxq).mono
    (fun _ ht => ht.2))

def linkCost (N d : ℕ) := d * (14*N+6)

lemma Hub.near (h : Hub G x y C (Fintype.card V)) (hr : Robust G X)
    (hc : C ⊆ X) (hn : z ∈ Near G X C d) (hz : z ∉ C) :
    Link G {x,y} (C \ {x,y}) (linkCost (Fintype.card V) d) z := by
  obtain ⟨p,hp,hpx,hzx,w,hw⟩ := hn
  suffices ∀ u v : X, ∀ t : (G.induce X).Walk u v, u.val ∈ C → v.val ∉ C →
      Link G {x,y} (C \ {x,y}) (linkCost (Fintype.card V) t.length) v.val by
    exact (this _ _ w hp hz).weaken (Nat.mul_le_mul_right _ hw)
  intro u v t
  induction t using SimpleGraph.Walk.concatRec with
  | Hnil => exact fun hu hv => (hv hu).elim
  | @Hconcat u v w t e ih =>
    intro hu hw
    have evw : G.Adj v.val w.val := e
    rw [Walk.length_concat]
    by_cases hv : v.val ∈ C
    · exact (h.direct hw hv evw).weaken (by unfold linkCost; rw [Nat.succ_mul t.length]; omega)
    have a := h.esc hr hc v.property hv hw evw.ne
    have b := h.esc hr hc w.property hw hv evw.ne.symm
    exact (h.step hv hw evw a b (ih hu hv)).weaken (by unfold linkCost; rw [Nat.succ_mul t.length]; omega)

end Neighborhood

section Covering
variable {C X : Set V} {x y z p q : V} {k m : ℕ} [Fintype V]

def routeBound (N k d : ℕ) :=
  wheelBound N N k (linkCost N (3*k)) (linkCost N d)

lemma Hub.radius (h : Hub G x y C (Fintype.card V)) (hr : Robust G X)
    (hc : C ⊆ X) (h₁ : 3*k+2 ≤ C.ncard) (h₂ : C.ncard + 3*k ≤ X.ncard) (d : ℕ) :
    Flex G {x,y} (Near G X C d \ {x,y}) k (routeBound (Fintype.card V) k d) := by
  classical
  have hspan : Span G X :=
    fun _ hu _ hv => Robust.join hr ((le_trans (by have := h.large; omega : 3 ≤ C.ncard)
      (Set.ncard_le_ncard hc))) hu hv
  have hs : 3*k ≤ (C \ {x,y}).ncard := by
    have h₃ := Set.ncard_sdiff_add_ncard_of_subset (show ({x,y} : Set V) ⊆ C from
      Set.insert_subset h.hx (Set.singleton_subset_iff.mpr h.hy))
    rw [Set.ncard_pair h.diff] at h₃
    omega
  have hb : 3*k ≤ (Near G X C (3*k) \ C).ncard := by
    have h₃ := Set.ncard_sdiff_add_ncard_of_subset (seed_near (G := G) (d := 3*k) hc)
    rcases Span.size hspan hc ⟨x,h.hx⟩ (3*k) with hm|hm
    · have := Set.ncard_le_ncard hm
      omega
    omega
  apply h.rot.flex hs hb
  · exact fun t ht => ⟨fun hh => ht.2 hh.1, h.near hr hc ht.1 ht.2⟩
  intro t ht
  by_cases ht' : t ∈ C
  · exact Or.inl ⟨ht',ht.2⟩
  exact Or.inr (h.near hr hc ht.1 ht')

lemma span_net (h : Span G X) (d : ℕ) (m : ℕ)
    (hm : X.ncard < (m+1)*(d+1)) :
    ∃ A : Finset V, (∀ v ∈ A, v ∈ X) ∧ A.card ≤ m+1 ∧ X ⊆ Near G X (A : Set V) (2*d) := by
  classical
  let ok (A : Finset V) := (∀ v ∈ A, v ∈ X) ∧
    A.card * (d+1) ≤ (Near G X (A : Set V) d).ncard
  let options := (Finset.univ : Finset (Finset V)).filter ok
  have hems : (∅ : Finset V) ∈ options := by simp [options,ok]
  obtain ⟨A,hA,ha⟩ := Finset.exists_max_image options Finset.card ⟨∅,hems⟩
  obtain ⟨hAX,hl⟩ := (Finset.mem_filter.mp hA).2
  have hsize : A.card ≤ m := by
    have h₁ := hl.trans (Set.ncard_le_ncard near_sub)
    by_contra! h
    exact (not_le.mpr hm) ((Nat.mul_le_mul_right (d+1) h).trans h₁)
  by_cases hall : X ⊆ Near G X (A : Set V) (2*d)
  · exact ⟨A,hAX,hsize.trans (Nat.le_succ _),hall⟩
  obtain ⟨p,hp,hp'⟩ := Set.not_subset.mp hall
  have hpa : p ∉ A := fun h => hp' ⟨p,h,.refl hp⟩
  let B := Near G X ({p} : Set V) d
  rcases Span.size h (Set.singleton_subset_iff.mpr hp) (Set.singleton_nonempty p) d with hb|hb
  · exact ⟨{p}, by simpa using hp, by simp, by simpa using hb.trans (near_mono (by omega : d ≤ 2*d))⟩
  have hb' : d+1 ≤ B.ncard := by
    unfold B
    rw [Set.ncard_singleton] at hb
    omega
  let U := Near G X (A : Set V) d
  have hdis : Disjoint U B := by
    rw [Set.disjoint_left]
    rintro v ⟨u,hu,ru⟩ ⟨w,hw,rw⟩
    have he : w = p := hw
    subst w
    exact hp' ⟨u,hu,(ru.trans rw.symm).mono (by omega)⟩
  have hsub : U ∪ B ⊆ Near G X (↑(insert p A : Finset V)) d := by
    rintro v (⟨w,hw,rw⟩|⟨w,hw,rw⟩)
    · exact ⟨w,Finset.mem_insert_of_mem hw,rw⟩
    exact ⟨w,Finset.mem_insert.mpr (Or.inl hw),rw⟩
  have hins : insert p A ∈ options := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · simpa using And.intro hp hAX
    apply le_trans _ (Set.ncard_le_ncard hsub)
    rw [Set.ncard_union_eq hdis, Finset.card_insert_of_notMem hpa,Nat.succ_mul]
    exact Nat.add_le_add hl hb'
  have hbad := ha _ hins
  rw [Finset.card_insert_of_notMem hpa] at hbad
  omega

end Covering

-- To build a cover, choose cycles through a common edge and sample a finite net of centers.
-- The resulting regions share enough positions near that edge to transfer a batch.
section Plan
variable {C X : Set V} {x y z p q : V} {k m t : ℕ} [Fintype V]

structure Good (G : SimpleGraph V) (X : Set V) (x y : V) (k : ℕ) where
  ring : Set V
  inside : ring ⊆ X
  hub : Hub G x y ring (Fintype.card V)
  long : 3*k + 2 ≤ ring.ncard
  misses : ring.ncard + 3*k ≤ X.ncard

def Wide (G : SimpleGraph V) (X : Set V) (x y : V) (k t : ℕ) :=
  ∀ p ∈ X, ∃ w : Good G X x y k, p ∈ Near G X w.ring t

omit [Fintype V] in
lemma Near.cross (hp : p ∈ Near G X C a) (hq : q ∈ Near G X {p} b) :
    q ∈ Near G X C (a+b) := by
  obtain ⟨z,hz,h⟩ := hp
  obtain ⟨v,hv,h'⟩ := hq
  obtain rfl : v = p := hv
  exact ⟨z,hz,h.trans h'⟩

lemma Good.big (w : Good G X x y k) : 4 ≤ X.ncard :=
  w.hub.large.trans (Set.ncard_le_ncard w.inside)

lemma Good.span (w : Good G X x y k) (hr : Robust G X) : Span G X :=
  fun _ hu _ hv => Robust.join hr (le_trans (by decide : 3 ≤ 4) w.big) hu hv

lemma Good.overlap (w w' : Good G X x y k) (hr : Robust G X)
    (hd : 3*k + 2 ≤ d) :
    3*k ≤ ((Near G X w.ring d \ {x,y}) ∩ (Near G X w'.ring d \ {x,y})).ncard := by
  let B := Near G X {x} d
  have hx := w.inside w.hub.hx
  have hB : 3*k+2 ≤ B.ncard := by
    rcases Span.size (w.span hr) (Set.singleton_subset_iff.mpr hx) (Set.singleton_nonempty x) d
      with h|h
    · exact w.long.trans (Set.ncard_le_ncard (w.inside.trans h))
    unfold B
    omega
  have hB' : 3*k ≤ (B \ {x,y}).ncard := by
    have h₁ := Set.ncard_sdiff_add_ncard_of_subset (show B ∩ {x,y} ⊆ B from Set.inter_subset_left)
    have h₂ := Set.ncard_le_ncard (show B ∩ {x,y} ⊆ ({x,y} : Set V) from Set.inter_subset_right)
    have he : B \ (B ∩ {x,y}) = B \ {x,y} := by ext; simp
    rw [he] at h₁
    rw [Set.ncard_pair w.hub.diff] at h₂
    omega
  apply hB'.trans
  refine Set.ncard_le_ncard ?_
  rintro u ⟨⟨v,hv,r⟩,hu⟩
  have he : v = x := hv
  subst v
  exact ⟨⟨⟨x,w.hub.hx,r⟩,hu⟩,⟨⟨x,w'.hub.hx,r⟩,hu⟩⟩

structure Plan (G : SimpleGraph V) (X : Set V) (x y : V) (k d : ℕ) where
  centers : Finset V
  count : centers.card ≤ k+1
  assign : V → centers
  work : centers → Good G X x y k
  reach : ∀ p ∈ X, p ∈ Near G X (work (assign p)).ring d

def radius (N k t : ℕ) := 2 * (N / k) + t + (3*k+2)

lemma Wide.plan (h : Wide G X x y k t) (hr : Robust G X) (hne : X.Nonempty) (hk : 0 < k) :
    Nonempty (Plan G X x y k (radius (Fintype.card V) k t)) := by
  classical
  obtain ⟨p,hp⟩ := hne
  obtain ⟨w,_⟩ := h p hp
  have hm : X.ncard < (k+1) * (Fintype.card V / k + 1) := by
    have hx : X.ncard ≤ Fintype.card V := by
      simpa using Set.ncard_le_ncard (Set.subset_univ X)
    have hlt := Nat.lt_mul_div_succ (Fintype.card V) hk
    exact lt_of_le_of_lt hx (hlt.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  obtain ⟨A,hAX,hA,hall⟩ := span_net (w.span hr) _ _ hm
  obtain ⟨a,ha,_⟩ := hall hp
  have hchoice : ∀ v, ∃ i : A, v ∈ X → v ∈ Near G X {i.val} (2 * (Fintype.card V / k)) := by
    intro v
    by_cases hv : v ∈ X
    · obtain ⟨u,hu,huv⟩ := hall hv
      exact ⟨⟨u,hu⟩,fun _ => ⟨u,rfl,huv⟩⟩
    exact ⟨⟨a,ha⟩,fun h' => (hv h').elim⟩
  choose f hf using hchoice
  choose g hg using (fun i : A => h i.val (hAX _ i.property))
  refine ⟨A,hA,f,g,?_⟩
  intro v hv
  exact near_mono (by unfold radius; omega :
    t + 2 * (Fintype.card V / k) ≤ radius (Fintype.card V) k t)
    (Near.cross (hg (f v)) (hf v hv))

def overhead (k : ℕ) := (k+1)*(k+1)*(3*k)

end Plan

section Bounds
open Filter
variable {x y : V} {k t N : ℕ}

def floorSize (k t : ℕ) :=
  1 + k + k * overhead k + 3*k*k + k*(t + (3*k+2))

end Bounds

-- Use simple paths through prescribed vertices to find long cycles, or bound the distance
-- to an existing cycle. A path outside a cycle can replace either of the arcs between its
-- contacts.
section Ears
variable {X : Set V} {x y z a b u v : V} {l r s : List V}

structure Strand (G : SimpleGraph V) (X : Set V) (y x : V) (l : List V) : Prop where
  nd : l.Nodup
  first : l.head? = some y
  last : l.getLast? = some x
  chain : l.IsChain G.Adj
  inside : cells l ⊆ X

lemma Strand.start (c : Strand G X y x l) : y ∈ l := by
  cases l with
  | nil => have := c.first; simp at this
  | cons z l =>
    have h : z = y := Option.some.inj c.first
    exact List.mem_cons.mpr (Or.inl h.symm)

lemma Strand.finish (c : Strand G X y x l) : x ∈ l := by
  have hh := c.last
  cases l using List.reverseRecOn with
  | nil => simp at hh
  | append_singleton l t =>
    simp at hh
    simp [hh]

lemma Strand.middle (c : Strand G X y x l) (h : y ≠ x) :
    ∃ r, l = y::(r ++ [x]) := by
  have hf := c.first
  have ht := c.last
  cases l with
  | nil => simp at hf
  | cons u l =>
    have hy : u = y := Option.some.inj hf
    subst u
    cases l using List.reverseRecOn with
    | nil => simp [h] at ht
    | append_singleton l z =>
      rw [← List.cons_append] at ht
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at ht
      have heq : z = x := Option.some.inj ht
      exact ⟨l, by rw [heq]⟩

lemma Strand.road (h : Strand G X y x l) (hz : z ∈ l) :
    Road G X l.length y z := by
  have r : ∀ {x y : V} {l : List V}, (y::l).IsChain G.Adj → cells (y::l) ⊆ X →
      x ∈ y::l → Road G X (y::l).length y x := by
    intro a b m
    induction m generalizing b with
    | nil =>
      intro _ hs ha
      have : a = b := List.mem_singleton.mp ha
      subst a
      exact .refl (hs List.mem_cons_self)
    | cons c m ih =>
      intro hc hs ha
      rcases List.mem_cons.mp ha with rfl|ha'
      · exact .refl (hs List.mem_cons_self)
      have r := ih (List.isChain_cons_cons.mp hc).2
        (fun _ h => hs (List.mem_cons_of_mem _ h)) ha'
      exact (r.symm.extend (List.isChain_cons_cons.mp hc).1.symm
        (hs List.mem_cons_self)).symm
  have hf := h.first
  cases l with
  | nil => simp at hz
  | cons t l =>
    have : t = y := Option.some.inj hf
    subst t
    exact r h.chain h.inside hz

lemma Strand.circuit (c : Strand G X y x l) (e : G.Adj x y) (hl : 4 ≤ l.length) :
    ∃ r, Circuit G x y r ∧ l = y::(r++[x]) ∧ cells (x::y::r) = cells l := by
  obtain ⟨r,rfl⟩ := c.middle e.ne.symm
  have hn := c.nd
  rw [← List.cons_append,List.nodup_append] at hn
  have hx : x ∉ y::r := fun hh => hn.2.2 _ hh _ List.mem_cons_self rfl
  refine ⟨r,⟨List.nodup_cons.mpr ⟨hx,hn.1⟩, List.isChain_cons_cons.mpr ⟨e,c.chain⟩,
    by simp at hl; omega⟩,rfl,?_⟩
  ext v
  simp [cells]
  tauto

lemma either_order (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v) :
    (∃ p q s : List V, l = p ++ u::(q ++ v::s)) ∨
    (∃ p q s : List V, l = p ++ v::(q ++ u::s)) := by
  obtain ⟨p,t,rfl⟩ := List.append_of_mem hu
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨b,c,rfl⟩ := List.append_of_mem h
    exact Or.inr ⟨b,c,t,by simp⟩
  obtain ⟨b,c,rfl⟩ := List.append_of_mem ((List.mem_cons.mp h).resolve_left hne.symm)
  exact Or.inl ⟨p,b,c,rfl⟩

lemma spliceNd {p q t : List V}
    (h : (p ++ q ++ t).Nodup) (hs : s.Nodup)
    (hdis : ∀ a ∈ s, a ∉ p ++ q ++ t) : (p ++ s ++ t).Nodup := by
  simp only [List.nodup_append, List.mem_append] at h hdis ⊢
  refine ⟨⟨h.1.1,hs,?_⟩,h.2.1,?_⟩
  · intro a ha b hb hab
    subst b
    exact hdis a hb (Or.inl (Or.inl ha))
  intro a ha b hb hab
  subst b
  rcases ha with hp|hs'
  · exact h.2.2 a (Or.inl hp) _ hb rfl
  exact hdis a hs' (Or.inr hb)

lemma Strand.splice {p q t : List V}
    (c : Strand G X y x (p ++ u::(q ++ v::t)))
    (hs : s.Nodup) (hc : (u::(s ++ [v])).IsChain G.Adj)
    (ho : ∀ a ∈ s, a ∉ p ++ u::(q ++ v::t)) (hi : cells s ⊆ X) :
    Strand G X y x (p ++ u::(s ++ v::t)) := by
  constructor
  · have hp := c.nd
    have he : ∀ r, p ++ u::(r ++ v::t) = (p ++ [u]) ++ r ++ v::t := fun r => by simp
    rw [he] at hp
    simp only [he q] at ho
    rw [he]
    exact spliceNd hp hs ho
  · have h := c.first
    simpa only [List.head?_append, List.head?_cons] using h
  · have h := c.last
    rw [← List.cons_append, ← List.append_assoc] at h ⊢
    simpa only [List.getLast?_append, List.getLast?_cons, Option.or_some,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v t)] using h
  · obtain ⟨h₁,h₂⟩ := List.isChain_split.mp c.chain
    exact List.isChain_split.mpr ⟨h₁,
      List.isChain_cons_split.mpr ⟨hc,(List.isChain_cons_split.mp h₂).2⟩⟩
  · intro w hw
    simp only [cells,Set.mem_ofPred_eq,List.mem_append,List.mem_cons] at hw
    by_cases h : w ∈ s
    · exact hi h
    apply c.inside
    simp only [cells,Set.mem_ofPred_eq,List.mem_append,List.mem_cons]
    tauto

end Ears

section Expansion
variable {X C : Set V} {x y z a b u v : V} {l r s : List V}

lemma Join.between (p : Join G X a b) (e : G.Adj u a) (e' : G.Adj b v) :
    ∃ s : List V, s.Nodup ∧ cells s ⊆ X ∧ a ∈ s ∧ (u :: (s ++ [v])).IsChain G.Adj := by
  classical
  obtain ⟨ha,hb,p⟩ := p
  obtain ⟨w,hw⟩ := p.exists_isPath
  let s := w.support.map Subtype.val
  have hc : s.IsChain G.Adj :=
    List.isChain_map_of_isChain (S := G.Adj) (Subtype.val : X → V) (fun _ _ e => e) w.isChain_adj_support
  have hf : s.head? = some a := by
    unfold s
    rw [List.head?_map,List.head?_eq_some_head w.support_ne_nil,Walk.head_support]; rfl
  have hl : s.getLast? = some b := by
    unfold s
    rw [List.getLast?_map,List.getLast?_eq_some_getLast w.support_ne_nil,Walk.getLast_support]; rfl
  refine ⟨s,hw.support_nodup.map Subtype.val_injective,?_,?_,?_⟩
  · intro t ht
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact t.property
  · exact List.mem_map.mpr ⟨_,w.start_mem_support,rfl⟩
  rw [← List.cons_append,List.isChain_append]
  refine ⟨.cons hc ?_, List.IsChain.singleton _, ?_⟩
  · intro t ht
    have : a = t := Option.some.inj (hf.symm.trans ht)
    exact this ▸ e
  · intro t ht w' hw'
    have hne : s ≠ [] := by intro hh; simp [hh] at hf
    have hb' : (u::s).getLast? = some b := by
      change ([u] ++ s).getLast? = _
      rw [List.getLast?_append_of_ne_nil _ hne, hl]
    have : t = b := Option.some.inj ((show _ = some t from ht).symm.trans hb')
    have : w' = v := by simpa [eq_comm] using hw'
    subst w' t
    exact e'

lemma reach_boundary (h : Join G X a b) (ha : a ∉ C) (hb : b ∈ C) :
    ∃ p ∈ X \ C, ∃ v ∈ C ∩ X, Join G (X \ C) a p ∧ G.Adj p v := by
  let goal := ∃ p ∈ X \ C, ∃ v ∈ C ∩ X, Join G (X \ C) a p ∧ G.Adj p v
  suffices goal ∨ Join G (X \ C) a b from this.resolve_right fun hh => hh.ends.2.2 hb
  apply h.induct (P := fun t => goal ∨ Join G (X \ C) a t)
  · exact Or.inr (.self ⟨h.ends.1,ha⟩)
  intro p hp v hv e h'
  rcases h' with h'|h'
  · exact Or.inl h'
  by_cases hvc : v ∈ C
  · exact Or.inl ⟨p,h'.ends.2,v,⟨hvc,hv⟩,h',e⟩
  exact Or.inr (h'.trans (.edge e h'.ends.2 ⟨hv,hvc⟩))

lemma revChain (h : (u :: (s ++ [v])).IsChain G.Adj) :
    (v :: (s.reverse ++ [u])).IsChain G.Adj := by
  have hh : (u :: (s ++ [v])).reverse.IsChain G.Adj :=
    List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)
  simpa using hh

lemma Robust.ear (h : Robust G X) (hc : C ⊆ X) (_hu : u ∈ C) (ha : a ∈ X)
    (ha' : a ∉ C) (e : G.Adj u a) (hb : b ∈ C) (hne : b ≠ u) :
    ∃ v ∈ C, v ≠ u ∧ ∃ s : List V, s.Nodup ∧ cells s ⊆ X \ C ∧ a ∈ s ∧
      (u :: (s ++ [v])).IsChain G.Adj := by
  obtain ⟨p,_,v,hv,path,ep⟩ := reach_boundary (h u a ha b (hc hb) e.ne.symm hne) ha' hb
  obtain ⟨s,hs,hs',ha'',hc'⟩ := path.between e ep
  exact ⟨v,hv.1,hv.2.2,s,hs,fun _ ht => ⟨(hs' ht).1.1,(hs' ht).2⟩,ha'',hc'⟩

lemma Robust.extendStrand (h : Robust G X) (e : G.Adj x y) (c : Strand G X y x l)
    (hu : u ∈ l) (ha : a ∈ X) (e' : G.Adj u a) : ∃ r, Strand G X y x r ∧ a ∈ r := by
  by_cases h₁ : a ∈ l
  · exact ⟨l,c,h₁⟩
  obtain ⟨b,hb,hb'⟩ : ∃ b ∈ l, b ≠ u := by
    rcases eq_or_ne u x with rfl|hux
    · exact ⟨y,c.start,e.ne.symm⟩
    exact ⟨x,c.finish,hux.symm⟩
  obtain ⟨v,hv,hvu,s,hs,hs',ha',hc⟩ :=
    Robust.ear h c.inside hu ha h₁ e' hb hb'
  rcases either_order hu hv hvu.symm with ⟨p,q,t,rfl⟩|⟨p,q,t,rfl⟩
  · refine ⟨_,c.splice hs hc (fun _ ht => (hs' ht).2) (fun _ ht => (hs' ht).1), ?_⟩
    simp [ha']
  refine ⟨_,c.splice (List.nodup_reverse.mpr hs) (revChain hc) ?_ ?_, ?_⟩
  · exact fun _ ht => (hs' (List.mem_reverse.mp ht)).2
  · exact fun _ ht => (hs' (List.mem_reverse.mp ht)).1
  · simp [ha']

lemma Robust.strand [Finite V] (h : Robust G X) (hX : 3 ≤ X.ncard)
    (e : G.Adj x y) (hx : x ∈ X) (hy : y ∈ X) (ha : a ∈ X) :
    ∃ r, Strand G X y x r ∧ a ∈ r := by
  apply (Robust.join h hX hx ha).induct (P := fun z => ∃ r, Strand G X y x r ∧ z ∈ r)
  · refine ⟨[y,x], ⟨by simp [e.ne.symm],rfl,rfl,List.isChain_pair.mpr e.symm,?_⟩,by simp⟩
    intro z hz
    simp [cells] at hz
    rcases hz with rfl|rfl <;> assumption
  rintro u hu v hv e' ⟨r,hr,hu'⟩
  exact Robust.extendStrand h e hr hu' hv e'

end Expansion

section Long
variable [Fintype V] {X : Set V} {x y z a b u v : V} {l : List V} {k : ℕ}

def Long (G : SimpleGraph V) (X : Set V) (k : ℕ) (x y : V) (l : List V) :=
  Circuit G x y l ∧ cells (x::y::l) ⊆ X ∧ 3*k ≤ l.length

def NearFull (G : SimpleGraph V) (X : Set V) (k : ℕ) (x y : V) (l : List V) :=
  Long G X k x y l ∧ X.ncard < (cells (x::y::l)).ncard + 3*k

lemma Long.good (h : Long G X k x y l) (hm : ¬ NearFull G X k x y l) :
    ∃ w : Good G X x y k, w.ring = cells (x::y::l) := by
  classical
  obtain ⟨hub⟩ := h.1.hub
  have hcount := cells_count h.1.distinct
  refine ⟨⟨_,h.2.1,hub,?_,?_⟩,rfl⟩
  · rw [hcount]
    simp only [List.length_cons]
    have := h.2.2
    omega
  exact le_of_not_gt (fun h' => hm ⟨h,h'⟩)

lemma Robust.wide (hr : Robust G X) (hk : 0 < k)
    (h : Long G X k x y l) (hm : ∀ l', ¬ NearFull G X k x y l') :
    Wide G X x y k (3*k+2) := by
  obtain ⟨w,hw⟩ := h.good (hm _)
  have hxy := (List.isChain_cons_cons.mp h.1.chain).1
  intro p hp
  obtain ⟨r,hc,hp'⟩ := Robust.strand hr (le_trans (by decide : 3 ≤ 4) w.big)
    hxy (w.inside w.hub.hx) (w.inside w.hub.hy) hp
  by_cases hlong : 3*k+2 ≤ r.length
  · obtain ⟨s,cs,he,hc'⟩ := hc.circuit hxy (by omega)
    have h' : Long G X k x y s :=
      ⟨cs,hc' ▸ hc.inside,by simp only [he,List.length_cons,List.length_append,
        List.length_nil] at hlong; omega⟩
    obtain ⟨w',hw'⟩ := h'.good (hm _)
    refine ⟨w',p,?_,.refl hp⟩
    rw [hw',hc']
    exact hp'
  exact ⟨w,y,w.hub.hy,(hc.road hp').mono (by omega)⟩

end Long

section Short
variable {X : Set V} {x y z u v a b : V} {l : List V} {k : ℕ}

lemma triangle_circuit {s : List V} (hs : s.Nodup) (he : s ≠ [])
    (h : (u :: (s ++ [v])).IsChain G.Adj)
    (hbu : G.Adj b u) (hbv : G.Adj b v) (huv : u ≠ v)
    (hou : u ∉ s) (hov : v ∉ s) (hob : b ∉ s) :
    Circuit G b u (s ++ [v]) := by
  refine ⟨?_,?_,?_⟩
  · have hn : (s ++ [v]).Nodup := List.nodup_append.mpr
      ⟨hs, List.nodup_singleton v, fun _ ht _ hw heq =>
        hov (heq.trans (List.mem_singleton.mp hw) ▸ ht)⟩
    exact List.nodup_cons.mpr ⟨by simp [hbu.ne,hbv.ne,hob],
      List.nodup_cons.mpr ⟨by simp [hou,huv],hn⟩⟩
  · rw [List.append_assoc, List.singleton_append]
    exact List.isChain_cons_cons.mpr ⟨hbu, List.isChain_cons_split.mpr
      ⟨h,List.isChain_pair.mpr hbv.symm⟩⟩
  · have := List.length_pos_iff.mpr he
    simp
    omega

lemma Robust.small [Fintype V] (h : Robust G X) (hN : 3 ≤ X.ncard)
    (hk : 0 < k) (hshort : ∀ x y l, ¬ Long G X k x y l)
    (e : G.Adj x y) (hx : x ∈ X) (hy : y ∈ X) (ha : a ∈ X) :
    Road G X (3*k+2) y a := by
  obtain ⟨r,hr,ha'⟩ := Robust.strand h hN e hx hy ha
  apply (hr.road ha').mono
  by_contra! hlen
  obtain ⟨s,hs,he,hc⟩ := hr.circuit e (by omega)
  exact hshort _ _ _ ⟨hs,hc ▸ hr.inside,by simp [he] at hlen; omega⟩

end Short

section SmallBound
variable [DecidableEq V] {C : Set V} {x y p q z : V} {l : List V} {k m r : ℕ}

lemma Wheel.one (w : Wheel G H C a m) (hp : p ∉ C) (hl : Link G H C b p)
    (hq : q ∈ C) : Loop G H (swap q p) (2*m*a+b) := by
  obtain ⟨t,ht,hst⟩ := hl
  obtain ⟨j,hj,hj'⟩ := w.orbit q hq t ht
  have hf : (w.spin ^ j) p = p := by
    clear hj hj'
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, Perm.mul_apply,w.fixed p hp,ih]
  have hh : Loop G H (swap ((w.spin ^ j) q) ((w.spin ^ j) p)) b := by
    rw [hf,hj',swap_comm]
    exact hst
  exact ((w.run.pow j).back hh).weaken (by rw [Nat.mul_assoc]; have := Nat.mul_le_mul_right a hj; omega)

lemma Wheel.star (w : Wheel G H C a m) (hp : p ∉ C) (hl : Link G H C b p)
    (hq : q ∈ C ∨ Link G H C b q) :
    Loop G H (swap q p) (2*m*a+3*b) := by
  rcases eq_or_ne q p with h|h
  · rw [h,swap_self]
    exact Plays.one.weaken (Nat.zero_le _)
  rcases hq with hq|⟨z,hz,hs⟩
  · exact (w.one hp hl hq).weaken (by omega)
  have h₁ := w.one hp hl hz
  rw [swap_comm z p] at h₁
  exact (hs.via h₁ h (fun he => hp (he.symm ▸ hz))).weaken (by omega)

variable [Fintype V]

def smallCost (N k : ℕ) :=
  3 * (2 * (3*k+2) * N + 3 * linkCost N (3*k+2))

end SmallBound

section ShortDiameter
variable {k N m : ℕ} {G : SimpleGraph (Fin N)}

lemma smallCost_le (hN : 1 ≤ N) :
    smallCost N k ≤ (186 * (3*k+2)) * N := by
  have hh : 14*N+6 ≤ 20*N := by omega
  unfold smallCost linkCost
  calc
    _ ≤ 3 * (2*(3*k+2)*N + 3*((3*k+2)*(20*N))) := by gcongr
    _ = _ := by ring

end ShortDiameter

section Belts
variable {X : Set V} {x y z u v a b : V} {l p q s : List V} {k : ℕ}

structure Belt (G : SimpleGraph V) (l : List V) : Prop where
  nd : l.Nodup
  close : ∀ a r, l = a :: r → (a :: (r ++ [a])).IsChain G.Adj

lemma Belt.chain (h : Belt G l) : l.IsChain G.Adj := by
  cases l with
  | nil => exact .nil
  | cons a r =>
    have c := h.close a r rfl
    rw [← List.cons_append] at c
    exact c.left_of_append

lemma Circuit.belt (h : Circuit G x y l) : Belt G (x::y::l) := by
  refine ⟨h.distinct,?_⟩
  rintro a r he
  obtain ⟨rfl,rfl⟩ := List.cons.inj he
  exact h.chain

lemma Belt.step (h : Belt G (a::l)) : Belt G (l ++ [a]) := by
  have hn := h.nd
  have hc := h.close _ _ rfl
  constructor
  · exact List.nodup_append.mpr ⟨hn.tail,List.nodup_singleton _,
      fun _ hx _ hy hxy => hn.notMem ((hxy.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
  intro b r he
  cases l with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact hc
  | cons v s =>
    rw [List.cons_append] at hc he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    obtain ⟨e,hc⟩ := List.isChain_cons_cons.mp hc
    rw [List.append_assoc, List.singleton_append]
    exact List.isChain_cons_split.mpr ⟨hc,List.isChain_pair.mpr e⟩

lemma Belt.turn (h : Belt G (p ++ q)) : Belt G (q ++ p) := by
  induction p generalizing q with
  | nil => simpa using h
  | cons u p ih =>
    rw [List.cons_append] at h
    have ht := h.step
    rw [List.append_assoc] at ht
    simpa using ih ht

lemma Belt.pivot (h : Belt G l) (hu : u ∈ l) :
    ∃ p q, l = p ++ u::q ∧ Belt G (u::(q ++ p)) := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hu
  exact ⟨p,q,rfl, h.turn⟩

lemma Belt.pair (h : Belt G l) (hu : u ∈ l) (hv : v ∈ l) (hne : u ≠ v) :
    ∃ p q : List V, Belt G (u::(p ++ v::q)) ∧
      cells (u::(p ++ v::q)) = cells l ∧ l.length = p.length+q.length+2 := by
  obtain ⟨a,b,rfl,h'⟩ := h.pivot hu
  have hv' : v ∈ b ++ a := by simp at hv ⊢; tauto
  obtain ⟨p,q,he⟩ := List.append_of_mem hv'
  refine ⟨p,q,by rw [← he]; exact h', ?_, ?_⟩
  · rw [← he]
    ext w
    simp [cells]
    tauto
  · have hh := congrArg List.length he
    simp at hh ⊢
    omega

lemma Belt.arcs (h : Belt G (u::(p ++ v::q))) :
    (u::(p ++ [v])).IsChain G.Adj ∧ (v::(q ++ [u])).IsChain G.Adj := by
  have hh := h.close _ _ rfl
  rw [List.append_assoc,List.cons_append] at hh
  exact List.isChain_cons_split.mp hh

lemma belt_of_arcs (hn : (u::(p ++ v::q)).Nodup)
    (hp : (u::(p ++ [v])).IsChain G.Adj) (hq : (v::(q ++ [u])).IsChain G.Adj) :
    Belt G (u::(p ++ v::q)) := by
  refine ⟨hn,?_⟩
  rintro a r he
  obtain ⟨rfl,rfl⟩ := List.cons.inj he
  rw [List.append_assoc,List.cons_append]
  exact List.isChain_cons_split.mpr ⟨hp,hq⟩

lemma Belt.replace (h : Belt G (u::(p ++ v::q))) (hs : s.Nodup)
    (ho : ∀ a ∈ s, a ∉ u::(p ++ v::q)) (hc : (u::(s ++ [v])).IsChain G.Adj) :
    Belt G (u::(s ++ v::q)) ∧ Belt G (u::(s ++ v::p.reverse)) := by
  have h₁ : u ∉ s := fun he => ho u he List.mem_cons_self
  have h₂ : v ∉ s := fun he => ho v he (by simp)
  have hn := h.nd
  simp only [List.nodup_cons,List.mem_append,List.mem_cons,not_or,List.nodup_append] at hn
  have hq : (v::q).Nodup := h.nd.tail.of_append_right
  have hp : (v::p.reverse).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_reverse.mpr hn.2.1⟩
    rw [List.mem_reverse]
    intro hv
    exact hn.2.2.2 v hv v (Or.inl rfl) rfl
  have aux : ∀ r : List V, (∀ t ∈ r, t ∈ p ∨ t ∈ q) → (v::r).Nodup →
      (u::(s ++ v::r)).Nodup := by
    intro r hr hnr
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨hs,hnr,?_⟩⟩
    · intro he
      rcases List.mem_append.mp he with he|he
      · exact h₁ he
      rcases List.mem_cons.mp he with he|he
      · exact hn.1.2.1 he
      exact (hr _ he).elim hn.1.1 hn.1.2.2
    intro a ha b hb he
    subst b
    apply ho a ha
    rcases List.mem_cons.mp hb with hb|hb
    · simp [hb]
    simp only [List.mem_cons,List.mem_append]
    exact Or.inr ((hr _ hb).imp_right Or.inr)
  exact ⟨belt_of_arcs (aux q (fun _ h => Or.inr h) hq) hc h.arcs.2,
    belt_of_arcs (aux p.reverse (fun _ h => Or.inl (List.mem_reverse.mp h)) hp) hc
      (revChain h.arcs.1)⟩

lemma Belt.asCircuit (h : Belt G (x::y::l)) (h₁ : 2 ≤ l.length) :
    Circuit G x y l := ⟨h.nd,h.close _ _ rfl,h₁⟩

def Tight (G : SimpleGraph V) (X : Set V) (k : ℕ) (l : List V) : Prop :=
  Belt G l ∧ cells l ⊆ X ∧ X.ncard < l.length + 3*k ∧
    ∀ r, Belt G r → cells r ⊆ X → X.ncard < r.length + 3*k → l.length ≤ r.length

lemma exists_tight [Fintype V] (h : NearFull G X k x y l) : ∃ r, Tight G X k r := by
  classical
  let P := fun n : ℕ => ∃ r, Belt G r ∧ cells r ⊆ X ∧ X.ncard < r.length + 3*k ∧ r.length = n
  have hex : ∃ n, P n :=
    ⟨_,x::y::l,h.1.1.belt,h.1.2.1,by rw [← cells_count h.1.1.distinct]; exact h.2,rfl⟩
  obtain ⟨r,hr,hx,hc,he⟩ := Nat.find_spec hex
  refine ⟨r,hr,hx,hc,?_⟩
  intro t ht ht' hn
  rw [he]
  exact Nat.find_min' hex ⟨t,ht,ht',hn,rfl⟩

end Belts

-- Choose a shortest cycle among those missing very few vertices of the core. A strict
-- shortcut would produce either a shorter such cycle or one or two cycles with enough
-- independent storage for batch sorting.
section NoCut
variable {X C : Set V} {x y z u v : V} {l p q r s : List V} {k : ℕ}

lemma Tight.same [Finite V] (h : Tight G X k l) (hb : Belt G r)
    (he : cells r = cells l) : Tight G X k r := by
  classical
  have he' : r.length = l.length := by
    rw [← cells_count hb.nd,he,cells_count h.1.nd]
  exact ⟨hb,he.symm ▸ h.2.1,by rw [he']; exact h.2.2.1,
    fun t ht hc hn => he' ▸ h.2.2.2 t ht hc hn⟩

lemma Tight.miss (h : Tight G X k l) (hb : Belt G r) (hi : cells r ⊆ X)
    (hl : r.length < l.length) : r.length + 3*k ≤ X.ncard := by
  by_contra! he
  exact hl.not_ge (h.2.2.2 _ hb hi he)

lemma Span.all_near [Finite V] (h : Span G X) (hi : C ⊆ X) (hne : C.Nonempty)
    (hn : X.ncard < C.ncard + d) : X ⊆ Near G X C d := by
  rcases Span.size h hi hne d with h'|h'
  · exact h'
  exact (hn.not_ge (h'.trans (Set.ncard_le_ncard near_sub))).elim

lemma Belt.good [Fintype V] (h : Belt G (x::y::l)) (hi : cells (x::y::l) ⊆ X)
    (hk : 0 < k) (hm : (x::y::l).length + 3*k ≤ X.ncard)
    (hl : 3*k+2 ≤ (x::y::l).length) :
    ∃ w : Good G X x y k, w.ring = cells (x::y::l) := by
  classical
  have h₁ := hl
  simp only [List.length_cons] at h₁
  have hlong : Long G X k x y l := ⟨h.asCircuit (by omega),hi,by omega⟩
  apply hlong.good
  rintro ⟨_,hbad⟩
  rw [cells_count h.nd] at hbad
  omega

lemma two_belts_wide [Fintype V] (hr : Robust G X) (hk : 0 < k)
    (h₁ : Belt G (x::y::l)) (hi₁ : cells (x::y::l) ⊆ X)
    (h₂ : Belt G (x::y::r)) (hi₂ : cells (x::y::r) ⊆ X)
    (hm₁ : (x::y::l).length + 3*k ≤ X.ncard)
    (hm₂ : (x::y::r).length + 3*k ≤ X.ncard)
    (hl₁ : 3*k+2 ≤ (x::y::l).length) (hl₂ : 3*k+2 ≤ (x::y::r).length)
    (hc : X.ncard < (cells (x::y::l) ∪ cells (x::y::r)).ncard + 6*k) :
    Wide G X x y k (6*k) := by
  obtain ⟨w,hw⟩ := h₁.good hi₁ hk hm₁ hl₁
  obtain ⟨v,hv⟩ := h₂.good hi₂ hk hm₂ hl₂
  have ha := Span.all_near (w.span hr) (Set.union_subset hi₁ hi₂)
    ⟨x,Or.inl List.mem_cons_self⟩ hc
  intro p hp
  obtain ⟨a,ha,hap⟩ := ha hp
  rcases ha with ha|ha
  · exact ⟨w,a,hw.symm ▸ ha,hap⟩
  exact ⟨v,a,hv.symm ▸ ha,hap⟩

lemma one_belt_wide [Fintype V] (hr : Robust G X) (hk : 0 < k)
    (h : Belt G (x::y::l)) (hi : cells (x::y::l) ⊆ X)
    (hm : (x::y::l).length + 3*k ≤ X.ncard)
    (hl : 3*k+2 ≤ (x::y::l).length) (hc : X.ncard < (x::y::l).length + 6*k) :
    Wide G X x y k (6*k) := by
  classical
  obtain ⟨w,hw⟩ := h.good hi hk hm hl
  have ha := Span.all_near (d := 6*k) (w.span hr) w.inside ⟨x,w.hub.hx⟩
    (by rw [hw, cells_count h.nd]; exact hc)
  exact fun _ hp => ⟨w,ha hp⟩

lemma Tight.no_cut [Fintype V] (h : Tight G X k (u::(p ++ v::q))) (hk : 0 < k)
    (hr : Robust G X) (hN : 10*k+2 ≤ X.ncard)
    (hw : ∀ a b, ¬ Wide G X a b k (6*k))
    (hs : s.Nodup) (hi : cells s ⊆ X)
    (ho : ∀ a ∈ s, a ∉ u::(p ++ v::q)) (hc : (u::(s ++ [v])).IsChain G.Adj) :
    p.length ≤ s.length ∨ q.length ≤ s.length := by
  classical
  by_contra! hcut
  obtain ⟨b₁,b₂⟩ := h.1.replace hs ho hc
  have aux : ∀ r : List V, (∀ t ∈ r, t ∈ p ∨ t ∈ q) → cells (u::(s ++ v::r)) ⊆ X := by
    intro r hh t ht
    by_cases hts : t ∈ s
    · exact hi hts
    apply h.2.1
    simp only [cells, Set.mem_ofPred_eq,List.mem_cons,List.mem_append] at ht ⊢
    have := fun ht => hh t ht
    tauto
  have h₁ := aux q (fun _ ht => Or.inr ht)
  have h₂ := aux p.reverse (fun _ ht => Or.inl (List.mem_reverse.mp ht))
  have hm₁ := h.miss b₁ h₁ (by simp only [List.length_cons,List.length_append]; omega)
  have hm₂ := h.miss b₂ h₂ (by simp only [List.length_cons,List.length_append,List.length_reverse]; omega)
  have hsub : cells (u::(p ++ v::q)) ⊆
      cells (u::(s ++ v::q)) ∪ cells (u::(s ++ v::p.reverse)) := by
    intro t ht
    simp [cells] at ht ⊢
    tauto
  have hs₁ := Set.ncard_le_ncard hsub
  rw [cells_count h.1.nd] at hs₁
  have hs₂ := h.2.2.1
  have hsum : X.ncard < (cells (u::(s ++ v::q)) ∪ cells (u::(s ++ v::p.reverse))).ncard +
      6*k := by omega
  have hl₁ : (u::(s ++ v::q)).length = s.length + q.length + 2 := by simp; omega
  have hl₂ : (u::(s ++ v::p.reverse)).length = s.length + p.length + 2 := by simp; omega
  have hl : (u::(p ++ v::q)).length = p.length + q.length + 2 := by simp; omega
  obtain ⟨y,l,r,he₁,he₂⟩ : ∃ y l r,
      u::(s ++ v::q) = u::y::l ∧ u::(s ++ v::p.reverse) = u::y::r := by
    cases s with
    | nil => exact ⟨v,_,_,rfl,rfl⟩
    | cons z s => exact ⟨z,_,_,rfl,rfl⟩
  rw [he₁] at b₁ h₁ hm₁ hl₁ hsum
  rw [he₂] at b₂ h₂ hm₂ hl₂ hsum
  by_cases ha : 3*k+2 ≤ (u::y::l).length
  · by_cases hb : 3*k+2 ≤ (u::y::r).length
    · exact hw _ _ (two_belts_wide hr hk b₁ h₁ b₂ h₂ hm₁ hm₂ ha hb hsum)
    exact hw _ _ (one_belt_wide hr hk b₁ h₁ hm₁ ha (by omega))
  exact hw _ _ (one_belt_wide hr hk b₂ h₂ hm₂ (by omega) (by omega))

end NoCut

section Spacing
variable {l r p q : List V} {x y u v z a b : V} {C : Set V} {i j k D : ℕ}

def Sees (G : SimpleGraph V) (C : Set V) (z u : V) : Prop :=
  u ∈ C ∧ ∃ a, Join G Cᶜ z a ∧ G.Adj a u

lemma Sees.out (h : Sees G C z u) : z ∉ C := by
  obtain ⟨-,_,h,-⟩ := h
  exact h.ends.1

lemma Sees.direct (hz : z ∉ C) (hu : u ∈ C) (e : G.Adj z u) :
    Sees G C z u := ⟨hu,z,.self hz,e⟩

lemma Sees.along (h : Sees G C z u) (p : Join G Cᶜ y z) : Sees G C y u := by
  obtain ⟨hu,a,h,e⟩ := h
  exact ⟨hu,a,p.trans h,e⟩

lemma sees_some (hg : G.Connected) (hc : C.Nonempty) (hz : z ∉ C) :
    ∃ u, Sees G C z u := by
  obtain ⟨v,hv⟩ := hc
  have h : Join G Set.univ z v := by
    apply (show Join G Set.univ z v from ?_)
    have hs : ∀ p q : V, G.Walk p q → Join G Set.univ p q := by
      intro p q w
      induction w with
      | nil => exact Join.self (Set.mem_univ _)
      | cons e _ ih => exact (Join.edge e (Set.mem_univ _) (Set.mem_univ _)).trans ih
    obtain ⟨w⟩ := hg z v
    exact hs _ _ w
  obtain ⟨p,_,u,hu,hp,e⟩ := reach_boundary h hz hv
  exact ⟨_,hu.1,p,hp.mono (fun _ ht => ht.2),e⟩

lemma Sees.ear (h : Sees G C z u) (h' : Sees G C z v) :
    ∃ s, s.Nodup ∧ cells s ⊆ Cᶜ ∧ (u::(s ++ [v])).IsChain G.Adj := by
  obtain ⟨_,a,pa,e⟩ := h
  obtain ⟨_,b,pb,e'⟩ := h'
  obtain ⟨s,hs,h₁,-,hc⟩ := (pa.symm.trans pb).between e.symm e'
  exact ⟨_,hs,h₁,hc⟩

variable [DecidableEq V]

def Marks (G : SimpleGraph V) (l : List V) (z : V) (i : ℕ) :=
  ∃ u, Sees G (cells l) z u ∧ l.idxOf u = i

lemma Marks.lt (h : Marks G l z i) : i < l.length := by
  obtain ⟨u,h,rfl⟩ := h
  exact List.idxOf_lt_length_of_mem h.1

lemma Marks.out (h : Marks G l z i) : z ∉ cells l := by
  obtain ⟨_,h,_⟩ := h
  exact h.out

lemma Marks.along (h : Marks G l z i) (p : Join G (cells l)ᶜ y z) :
    Marks G l y i := by
  obtain ⟨u,h,e⟩ := h
  exact ⟨_,h.along p,e⟩

lemma first_idx (h : (p ++ u::q).Nodup) : (p ++ u::q).idxOf u = p.length := by
  have hn : u ∉ p := fun ht => (List.nodup_append.mp h).2.2 u ht u List.mem_cons_self rfl
  rw [List.idxOf_append_of_notMem hn]
  simp

lemma indices (h : (p ++ u::(q ++ v::r)).Nodup) :
    (p ++ u::(q ++ v::r)).idxOf u = p.length ∧
    (p ++ u::(q ++ v::r)).idxOf v = p.length+1+q.length := by
  refine ⟨first_idx h,?_⟩
  have he : p ++ u::(q ++ v::r) = (p ++ u::q) ++ v::r := by simp
  rw [he] at h ⊢
  rw [first_idx h]
  simp
  omega

lemma idx_order (h : l.Nodup) (hu : u ∈ l) (hv : v ∈ l) (hlt : l.idxOf u < l.idxOf v) :
    ∃ p q r : List V, l = p ++ u::(q ++ v::r) := by
  have hne : u ≠ v := by rintro rfl; omega
  rcases either_order hu hv hne with ht|⟨p,q,r,rfl⟩
  · exact ht
  obtain ⟨h₁,h₂⟩ := indices h
  omega

def Close (n b i j : ℕ) := j ≤ i+b ∨ n+i ≤ j+b

structure Spaced (G : SimpleGraph V) (l : List V) (D : ℕ) : Prop where
  belt : Belt G l
  extras : (cells l)ᶜ.ncard ≤ D
  edges : ∀ u ∈ l, ∀ v ∈ l, G.Adj u v → l.idxOf u < l.idxOf v →
    Close l.length 1 (l.idxOf u) (l.idxOf v)
  ports : ∀ z i j, Marks G l z i → Marks G l z j → i < j → Close l.length D i j

end Spacing

section Clean
open Finset
variable [Fintype V] [DecidableEq V] {l r : List V} {D i j k : ℕ} {u v z : V}

def fence (A : Finset V) (f : V → ℕ) (D : ℕ) :=
  A.biUnion fun z => Icc (f z - 2*D) (f z + D)

omit [Fintype V] [DecidableEq V] in
lemma fence_card (A : Finset V) (f : V → ℕ) (D : ℕ) :
    (fence A f D).card ≤ A.card * (3*D+1) := by
  unfold fence
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ A, (3*D+1) := by
      apply Finset.sum_le_sum
      intro z _
      rw [Nat.card_Icc]
      omega
    _ = _ := by simp

def cap (D : ℕ) := D * (3*D+1)

lemma choose_fence (hg : G.Connected) (hc : (cells l).Nonempty)
    (he : (cells l)ᶜ.ncard ≤ D) :
    ∃ (f : V → ℕ) (A : Finset V), (fence A f D).card ≤ cap D ∧
      ∀ z ∉ cells l, z ∈ A ∧ Marks G l z (f z) := by
  classical
  have h₁ : ∀ z, ∃ i, z ∉ cells l → Marks G l z i := by
    intro z
    by_cases h : z ∈ cells l
    · exact ⟨0,fun hz => (hz h).elim⟩
    obtain ⟨u,hu⟩ := sees_some hg hc h
    exact ⟨_,fun _ => ⟨u,hu,rfl⟩⟩
  choose f hf using h₁
  let A := (cells l)ᶜ.toFinset
  have hA : A.card ≤ D := by
    unfold A
    rwa [← Set.ncard_eq_toFinset_card']
  exact ⟨f,A,(fence_card _ _ _).trans (Nat.mul_le_mul_right _ hA),
    fun z hz => ⟨Set.mem_toFinset.mpr hz,hf z hz⟩⟩

def margin (D : ℕ) := cap D + 3*D + 3

lemma clean_start (hg : G.Connected) (h : Spaced G l D) (hl : margin D ≤ l.length) :
    ∃ t : ℕ, t + 2*D < l.length ∧ ∀ z i, Marks G l z i → t ≤ i → i ≤ t+D → False := by
  unfold margin at hl
  have hne : (cells l).Nonempty := by
    cases l with
    | nil => simp at hl
    | cons a l => exact ⟨a,List.mem_cons_self⟩
  obtain ⟨f,A,hf,ha⟩ := choose_fence hg hne h.extras
  have hcard : (fence A f D).card < (Icc D (l.length-(2*D+1))).card := by
    rw [Nat.card_Icc]
    omega
  obtain ⟨t,ht,ht'⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_Icc] at ht
  refine ⟨t,by omega,?_⟩
  intro z i hi hti hit
  obtain ⟨hz,hm⟩ := ha _ hi.out
  apply ht'
  refine Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_Icc.mpr ?_⟩
  have hn := hm.lt
  rcases lt_trichotomy i (f z) with hlt|heq|hgt
  · have hh := h.ports _ _ _ hi hm hlt
    unfold Close at hh
    omega
  · omega
  · have hh := h.ports _ _ _ hm hi hgt
    unfold Close at hh
    omega

structure Linear (G : SimpleGraph V) (l : List V) (D : ℕ) : Prop where
  spaced : Spaced G l D
  localPort : ∀ z i j, Marks G l z i → Marks G l z j → j ≤ i+D

end Clean

-- Keep exactly the cyclic indices that are not strictly between contacts of an exterior
-- component. They are the terminals. The bounds on contacts limit how many indices can be
-- lost.
section Frames
open Finset
variable [DecidableEq V] {l : List V} {D i j a b r : ℕ} {u v z : V}

def Free (G : SimpleGraph V) (l : List V) (i : ℕ) :=
  ¬ ∃ z a b, Marks G l z a ∧ Marks G l z b ∧ a < i ∧ i < b

structure Frame (G : SimpleGraph V) (l : List V) (r : ℕ) where
  f : Fin (r+3) ↪o ℕ
  range : ∀ i, i ∈ Set.range f ↔ i < l.length ∧ Free G l i
  belt : Belt G l

lemma Linear.frame [Fintype V] (h : Linear G l D) (hg : G.Connected)
    (hl : margin D ≤ l.length) :
    ∃ r, Nonempty (Frame G l r) ∧ Fintype.card V ≤ r+3+(D+cap D) := by
  classical
  unfold margin at hl
  have hne : (cells l).Nonempty := by
    cases l with
    | nil => simp at hl
    | cons a l => exact ⟨a,List.mem_cons_self⟩
  obtain ⟨f,A,hf,ha⟩ := choose_fence hg hne h.spaced.extras
  let T := (Finset.range l.length).filter (Free G l)
  have hs : Finset.range l.length ⊆ T ∪ fence A f D := by
    intro i hi
    by_cases ht : Free G l i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,ht⟩)
    unfold Free at ht
    obtain ⟨z,a,b,ha',hb',hai,hib⟩ := not_not.mp ht
    obtain ⟨hz,hm⟩ := ha z ha'.out
    have h₁ := h.localPort _ _ _ ha' hm
    have h₂ := h.localPort _ _ _ hm hb'
    exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_Icc.mpr (by omega)⟩)
  have hcnt := (card_le_card hs).trans (card_union_le _ _)
  rw [Finset.card_range] at hcnt
  have hN := Set.ncard_compl_add_ncard (cells l)
  rw [cells_count h.spaced.belt.nd,Nat.card_eq_fintype_card] at hN
  have hD := h.spaced.extras
  let m := T.card-3
  have hm : T.card = m+3 := by unfold m; omega
  refine ⟨m,⟨T.orderEmbOfFin hm,?_,h.spaced.belt⟩, by omega⟩
  intro i
  rw [Finset.range_orderEmbOfFin]
  simp [T]

namespace Frame
variable (F : Frame G l r) {j t : Fin (r+3)}

lemma good (i : Fin (r+3)) : F.f i < l.length ∧ Free G l (F.f i) :=
  (F.range _).mp ⟨i,rfl⟩

lemma lt (i : Fin (r+3)) : F.f i < l.length := (F.good i).1

include F in
lemma pos : 0 < l.length := by
  have := F.lt 0
  omega

lemma zero : F.f 0 = 0 := by
  have hs : Free G l 0 := by rintro ⟨_,_,_,_,_,hh,_⟩; omega
  obtain ⟨i,hi⟩ := (F.range 0).mpr ⟨F.pos,hs⟩
  exact Nat.eq_zero_of_le_zero ((F.f.monotone (Fin.zero_le i)).trans hi.le)

lemma top : F.f (Fin.last (r+2)) + 1 = l.length := by
  have hn := F.pos
  have hs : Free G l (l.length-1) := by
    rintro ⟨z,a,b,ha,hb,_,hh⟩
    have := hb.lt
    omega
  obtain ⟨i,hi⟩ := (F.range _).mpr ⟨by omega,hs⟩
  have hm := F.f.monotone (Fin.le_last i)
  have ht := F.lt (Fin.last (r+2))
  omega

omit [DecidableEq V] in
lemma lastSucc (r : ℕ) : (Fin.last (r+2) : Fin (r+3)) + 1 = 0 := by
  ext
  rw [Fin.val_add, Fin.val_one, Fin.val_last,Fin.val_zero]
  exact Nat.mod_self _

omit [DecidableEq V] in
lemma ahead (hj : j ≠ Fin.last (r+2)) : (j + 1).val = j.val + 1 := by
  have h := lt_of_le_of_ne (Fin.le_last j) hj
  rw [Fin.lt_def, Fin.val_last] at h
  exact Fin.val_add_one_of_lt' (by omega)

lemma inc (hj : j ≠ Fin.last (r+2)) : F.f j < F.f (j+1) := by
  apply F.f.strictMono
  rw [Fin.lt_def,ahead hj]
  omega

lemma order (h : j < t) : F.f (j+1) ≤ F.f t := by
  have hn : j ≠ Fin.last (r+2) := fun he => (Fin.le_last t).not_gt (he ▸ h)
  apply F.f.monotone
  rw [Fin.le_def,ahead hn]
  exact h

lemma unique (ha : F.f j < a) (hb : a < F.f (j+1))
    (hat : F.f t ≤ a) (hbt : a ≤ F.f (t+1)) : t = j := by
  rcases lt_trichotomy t j with h|h|h
  · exact (ha.not_ge (hbt.trans (F.order h))).elim
  · exact h
  exact (hb.not_ge ((F.order h).trans hat)).elim

lemma missing (ha : F.f j < a) (hb : a < F.f (j+1)) : ¬ Free G l a := by
  intro h
  obtain ⟨t,ht⟩ := (F.range _).mpr ⟨hb.trans (F.lt _),h⟩
  have hlt : j < t := F.f.lt_iff_lt.mp (ha.trans_eq ht.symm)
  exact hb.not_ge ((F.order hlt).trans ht.le)

lemma bracket (ha : a < l.length) : ∃ i, F.f i ≤ a ∧ a ≤ F.f (i+1) ∧
    (a = F.f (i+1) → a+1 = l.length) := by
  classical
  by_cases hend : a+1 = l.length
  · let i : Fin (r+3) := ⟨r+1,by omega⟩
    have hne : i ≠ Fin.last (r+2) := by simp [i,Fin.ext_iff]
    have he : i+1 = Fin.last (r+2) := by
      apply Fin.ext
      rw [ahead hne,Fin.val_last]
    have hi := F.inc hne
    rw [he] at hi
    have := F.top
    exact ⟨i, by omega, by rw [he]; omega, fun _ => hend⟩
  let T := univ.filter (fun i => F.f i ≤ a)
  have hT : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,by rw [F.zero]; omega⟩⟩
  let i := T.max' hT
  have hi : F.f i ≤ a := (mem_filter.mp (T.max'_mem hT)).2
  have hne : i ≠ Fin.last (r+2) := by
    intro e
    rw [e] at hi
    have := F.top
    omega
  have ht : a < F.f (i+1) := by
    by_contra! he
    have hh := T.le_max' (i+1) (mem_filter.mpr ⟨mem_univ _,he⟩)
    exact (F.inc hne).not_ge (F.f.monotone hh)
  exact ⟨i,hi,ht.le,fun h => (ht.ne h).elim⟩

end Frame
end Frames

section Parts
variable [DecidableEq V] {l : List V} {r i a b : ℕ} {u v z : V}

def Loc (G : SimpleGraph V) (l : List V) (z : V) (i : ℕ) :=
  (z ∈ l ∧ l.idxOf z = i) ∨ Marks G l z i

lemma Loc.lt (h : Loc G l z i) : i < l.length := by
  rcases h with ⟨hz,rfl⟩|h
  · exact List.idxOf_lt_length_of_mem hz
  exact h.lt

lemma Loc.along (p : Join G (cells l)ᶜ u v) : Loc G l u = Loc G l v := by
  funext i
  apply propext
  exact ⟨fun h => Or.inr ((h.resolve_left (fun hh => p.ends.1 hh.1)).along p.symm),
    fun h => Or.inr ((h.resolve_left (fun hh => p.ends.2 hh.1)).along p)⟩

lemma Loc.between (h : Loc G l z a) (h' : Loc G l z b) (ha : a < i) (hb : i < b) :
    ¬ Free G l i := by
  rcases h with ⟨hz,rfl⟩|h <;> rcases h' with ⟨hz',rfl⟩|h'
  · omega
  · exact (h'.out hz).elim
  · exact (h.out hz').elim
  exact fun hh => hh ⟨_,_,_,h,h',ha,hb⟩

namespace Frame

variable (F : Frame G l r)

def term : Fin (r+3) ↪ V where
  toFun j := l[F.f j]'(F.lt j)
  inj' := by
    intro j t h
    have e := congrArg (fun z => l.idxOf z) h
    dsimp only at e
    rw [F.belt.nd.idxOf_getElem,F.belt.nd.idxOf_getElem] at e
    exact F.f.injective e

lemma term_mem (j) : F.term j ∈ cells l := List.getElem_mem _

lemma index (j) : l.idxOf (F.term j) = F.f j :=
  F.belt.nd.idxOf_getElem _ (F.lt j)

lemma is_term {j} (hz : z ∈ l) (h : l.idxOf z = F.f j) : z = F.term j :=
  (List.idxOf_inj hz).mp (h.trans (F.index j).symm)

lemma fit (z : V) : ∃ j, ∀ a, Loc G l z a → F.f j ≤ a ∧ a ≤ F.f (j+1) := by
  classical
  by_cases h : ∃ i, Loc G l z i
  · let i := Nat.find h
    have hi : Loc G l z i := Nat.find_spec h
    obtain ⟨j,hj,hj',hlast⟩ := F.bracket hi.lt
    refine ⟨j,fun a ha => ⟨hj.trans (Nat.find_min' h ha),?_⟩⟩
    by_contra! hb
    rcases lt_or_eq_of_le hj' with h'|h'
    · exact hi.between ha h' hb (F.good _).2
    have := hlast h'
    have := ha.lt
    omega
  exact ⟨0,fun a ha => (h ⟨a,ha⟩).elim⟩

structure Assignment where
  slot : V → Fin (r+3)
  fits : ∀ z a, Loc G l z a → F.f (slot z) ≤ a ∧ a ≤ F.f (slot z+1)
  stable : ∀ u v, Join G (cells l)ᶜ u v → slot u = slot v

lemma assign : Nonempty (Assignment F) := by
  classical
  have h : ∀ P : ℕ → Prop, ∃ j, ∀ z, Loc G l z = P →
      ∀ i, P i → F.f j ≤ i ∧ i ≤ F.f (j+1) := by
    intro P
    by_cases he : ∃ z, Loc G l z = P
    · obtain ⟨z,rfl⟩ := he
      obtain ⟨j,hj⟩ := F.fit z
      exact ⟨j,fun _ _ => hj⟩
    exact ⟨0,fun z hz => (he ⟨z,hz⟩).elim⟩
  choose f hf using h
  exact ⟨fun z => f (Loc G l z),fun z => hf _ z rfl,
    fun _ _ h => congrArg f (Loc.along h)⟩

namespace Assignment
variable {F} (A : F.Assignment) {j t : Fin (r+3)}

def block (j : Fin (r+3)) : Set V :=
  {v | v = F.term j ∨ v = F.term (j+1) ∨ (v ∉ Set.range F.term ∧ A.slot v = j)}

lemma left (j) : F.term j ∈ A.block j := Or.inl rfl

lemma right (j) : F.term (j+1) ∈ A.block j := Or.inr (Or.inl rfl)

lemma off (hz : z ∉ cells l) (h : A.slot z = j) : z ∈ A.block j :=
  Or.inr (Or.inr ⟨by rintro ⟨i,rfl⟩; exact hz (F.term_mem i),h⟩)

lemma off_slot (hz : z ∉ cells l) (h : z ∈ A.block j) : A.slot z = j := by
  rcases h with rfl|rfl|h
  · exact (hz (F.term_mem _)).elim
  · exact (hz (F.term_mem _)).elim
  exact h.2

lemma covers (hz : z ∈ l) (hlo : F.f j ≤ l.idxOf z) (hhi : l.idxOf z ≤ F.f (j+1)) :
    z ∈ A.block j := by
  rcases lt_or_eq_of_le hlo with lo|lo
  · rcases lt_or_eq_of_le hhi with hi|hi
    · have ht := A.fits z _ (Or.inl ⟨hz,rfl⟩)
      refine Or.inr (Or.inr ⟨?_,F.unique lo hi ht.1 ht.2⟩)
      rintro ⟨t,rfl⟩
      exact F.missing lo hi (by rw [F.index]; exact (F.good t).2)
    exact Or.inr (Or.inl (F.is_term hz hi))
  exact Or.inl (F.is_term hz lo.symm)

lemma at_index (hi : i < l.length) (hlo : F.f j ≤ i) (hhi : i ≤ F.f (j+1)) :
    l[i] ∈ A.block j := by
  apply A.covers (List.getElem_mem _)
  · rwa [F.belt.nd.idxOf_getElem]
  rwa [F.belt.nd.idxOf_getElem]

lemma on_bounds (hz : z ∈ l) (h : z ∈ A.block j) (hi : F.f j ≤ F.f (j+1)) :
    F.f j ≤ l.idxOf z ∧ l.idxOf z ≤ F.f (j+1) := by
  rcases h with rfl|rfl|⟨_,h⟩
  · rw [F.index]
    exact ⟨le_rfl,hi⟩
  · rw [F.index]
    exact ⟨hi,le_rfl⟩
  rw [← h]
  exact A.fits _ _ (Or.inl ⟨hz,rfl⟩)

lemma sees_mem (hs : Sees G (cells l) z u) (he : A.slot z = j) : u ∈ A.block j := by
  have hh := A.fits z _ (Or.inr ⟨u,hs,rfl⟩)
  rw [he] at hh
  exact A.covers hs.1 hh.1 hh.2

lemma on_edge (hu : u ∈ l) (hv : v ∈ l) (hlt : l.idxOf u < l.idxOf v)
    (he : Close l.length 1 (l.idxOf u) (l.idxOf v)) :
    ∃ j, u ∈ A.block j ∧ v ∈ A.block j := by
  have h₁ := List.idxOf_lt_length_of_mem hu
  have h₂ := List.idxOf_lt_length_of_mem hv
  unfold Close at he
  rcases he with he|he
  · obtain ⟨j,hj,hj',hlast⟩ := F.bracket h₁
    have hm := mt hlast (by omega)
    exact ⟨j,A.covers hu hj hj',A.covers hv (by omega) (by omega)⟩
  have htop := F.top
  have eu : u = F.term 0 := F.is_term hu (by rw [F.zero]; omega)
  have ev : v = F.term (Fin.last (r+2)) := F.is_term hv (by omega)
  exact ⟨Fin.last (r+2),by rw [eu,← lastSucc r]; exact A.right _,by rw [ev]; exact A.left _⟩

lemma edges {D : ℕ} (hs : Spaced G l D) (e : G.Adj u v) :
    ∃ j, u ∈ A.block j ∧ v ∈ A.block j := by
  by_cases hu : u ∈ l
  · by_cases hv : v ∈ l
    · rcases lt_trichotomy (l.idxOf u) (l.idxOf v) with h|h|h
      · exact A.on_edge hu hv h (hs.edges u hu v hv e h)
      · exact (e.ne ((List.idxOf_inj hu).mp h)).elim
      obtain ⟨j,hj,hj'⟩ := A.on_edge hv hu h (hs.edges v hv u hu e.symm h)
      exact ⟨j,hj',hj⟩
    exact ⟨_,A.sees_mem (.direct hv hu e.symm) rfl,A.off hv rfl⟩
  by_cases hv : v ∈ l
  · exact ⟨_,A.off hu rfl,A.sees_mem (.direct hu hv e) rfl⟩
  exact ⟨_,A.off hu rfl,A.off hv (A.stable u v (.edge e hu hv)).symm⟩

end Assignment
end Frame
end Parts

-- Check the induced blocks, including the wraparound edge. A nontrivial gap between
-- successive terminals provides a second neighbor at each end in the same block.
section Blocks
variable [DecidableEq V] {l : List V} {r i a b : ℕ} {u v z : V}

lemma Belt.wrap (h : Belt G l) (hu : u ∈ l) (hv : v ∈ l)
    (h₁ : l.idxOf u = 0) (h₂ : l.idxOf v + 1 = l.length) (hl : 2 ≤ l.length) :
    G.Adj v u := by
  obtain ⟨p,q,s,he⟩ := idx_order h.nd hu hv (by omega)
  subst l
  obtain ⟨h₃,h₄⟩ := indices h.nd
  simp only [List.length_cons,List.length_append] at h₂
  have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst p s
  rw [List.nil_append] at h
  exact List.isChain_pair.mp h.arcs.2

omit [DecidableEq V] in
lemma Belt.next (h : Belt G l) (hi : i+1 < l.length) :
    G.Adj l[i] l[i+1] := List.isChain_iff_getElem.mp h.chain i hi

namespace Frame.Assignment
variable {F : Frame G l r} (A : F.Assignment) {j : Fin (r+3)}

lemma boundary (h : j = Fin.last (r+2)) : G.Adj (F.term j) (F.term (j+1)) := by
  subst j
  rw [Frame.lastSucc]
  have hm : F.f 0 < F.f (Fin.last (r+2)) :=
    F.f.strictMono (by rw [Fin.lt_def,Fin.val_zero,Fin.val_last]; omega)
  apply F.belt.wrap (F.term_mem 0) (F.term_mem _)
  · rw [F.index,F.zero]
  · rw [F.index,F.top]
  have := F.top
  omega

lemma connectedOn (hu : u ∈ l) (hm : u ∈ A.block j) :
    Join G (A.block j) (F.term j) u := by
  by_cases hlast : j = Fin.last (r+2)
  · have h := boundary (F := F) hlast
    rcases hm with rfl|rfl|⟨_,hs⟩
    · exact .self (A.left _)
    · exact .edge h (A.left _) (A.right _)
    have hd := A.fits u _ (Or.inl ⟨hu,rfl⟩)
    rw [hs,hlast,Frame.lastSucc,F.zero] at hd
    have ht := F.top
    have hs' : F.f 0 < F.f (Fin.last (r+2)) :=
      F.f.strictMono (by rw [Fin.lt_def,Fin.val_zero,Fin.val_last]; omega)
    omega
  obtain ⟨h₁,h₂⟩ := A.on_bounds hu hm (F.inc hlast).le
  have hpath : ∀ n, F.f j ≤ n → n ≤ F.f (j+1) → ∀ hn : n < l.length,
      Join G (A.block j) (F.term j) l[n] := by
    intro n hlo
    induction n, hlo using Nat.le_induction with
    | base =>
      intro _ _
      exact .self (A.left _)
    | succ n hlo ih =>
      intro hhi hn
      have hp := ih (by omega) (by omega)
      exact hp.trans (.edge (F.belt.next hn) hp.ends.2 (A.at_index hn (by omega) hhi))
  have hh := hpath _ h₁ h₂ (List.idxOf_lt_length_of_mem hu)
  rwa [List.getElem_idxOf] at hh

lemma connected (hg : G.Connected) (j : Fin (r+3)) : (G.induce (A.block j)).Connected := by
  have ht : ∀ z ∈ A.block j, Join G (A.block j) (F.term j) z := by
    intro z hz
    by_cases hh : z ∈ l
    · exact A.connectedOn hh hz
    have hslot := A.off_slot hh hz
    obtain ⟨u,hu⟩ := sees_some hg (show (cells l).Nonempty from ⟨_,F.term_mem j⟩) hh
    have hp := A.connectedOn hu.1 (A.sees_mem hu hslot)
    obtain ⟨-,v,hv,e⟩ := hu
    have hvj : A.slot v = j := (A.stable _ _ hv).symm.trans hslot
    have he := Join.edge e.symm hp.ends.2 (A.off hv.ends.2 hvj)
    have hret : Join G (A.block j) z v := by
      refine (hv.induct (P := fun t => Join G (cells l)ᶜ z t ∧ Join G (A.block j) z t)
        (h₀ := ⟨Join.self hh,Join.self hz⟩) ?_).2
      intro a ha b hb e p
      have hb' := p.1.trans (.edge e ha hb)
      have hbj := (A.stable _ _ hb').symm.trans hslot
      exact ⟨hb',p.2.trans (.edge e p.2.ends.2 (A.off hb hbj))⟩
    exact (hp.trans he).trans hret.symm
  rw [SimpleGraph.connected_iff]
  refine ⟨?_,⟨⟨_,A.left j⟩⟩⟩
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  obtain ⟨_,_,h⟩ := (ht a ha).symm.trans (ht b hb)
  exact h

lemma outsideNeighbor (h : Marks G l z (F.f t)) (hs : A.slot z = j) :
    ∃ v ∈ A.block j, v ∉ cells l ∧ G.Adj (F.term t) v := by
  obtain ⟨u,⟨hu,v,hv,e⟩,he⟩ := h
  rw [F.is_term hu he] at e
  exact ⟨v,A.off hv.ends.2 ((A.stable z v hv).symm.trans hs),hv.ends.2,e.symm⟩

lemma gap (h : F.f j < i) (h' : i < F.f (j+1)) :
    ∃ z a b, Marks G l z a ∧ Marks G l z b ∧ a < i ∧ i < b ∧
      F.f j ≤ a ∧ b ≤ F.f (j+1) ∧ A.slot z = j := by
  obtain ⟨z,a,b,ha,hb,h₁,h₂⟩ := not_not.mp (F.missing h h')
  have h₃ : F.f j ≤ a := by
    by_contra! he
    exact (F.good _).2 ⟨z,a,b,ha,hb,he,h.trans h₂⟩
  have h₄ : b ≤ F.f (j+1) := by
    by_contra! he
    exact (F.good _).2 ⟨z,a,b,ha,hb,h₁.trans h',he⟩
  have h₅ := A.fits z _ (Or.inr ha)
  have h₆ := A.fits z _ (Or.inr hb)
  exact ⟨z,a,b,ha,hb,h₁,h₂,h₃,h₄,F.unique h h' (by omega) (by omega)⟩

lemma neighbors [Finite V] (j : Fin (r+3)) :
    G.Adj (F.term j) (F.term (j+1)) ∨
    (2 ≤ (A.block j ∩ G.neighborSet (F.term j)).ncard ∧
     2 ≤ (A.block j ∩ G.neighborSet (F.term (j+1))).ncard) := by
  by_cases hj : j = Fin.last (r+2)
  · exact Or.inl (boundary (F := F) hj)
  have hi := F.inc hj
  have hn := F.lt (j+1)
  by_cases h : F.f j+1 = F.f (j+1)
  · left
    have he := F.belt.next (i := F.f j) (by omega)
    simp only [h] at he
    exact he
  right
  have aux : ∀ (t : Fin (r+3)) (v : V), v ∈ l → v ∈ A.block j →
      G.Adj (F.term t) v → (∃ z, Marks G l z (F.f t) ∧ A.slot z = j) →
      2 ≤ (A.block j ∩ G.neighborSet (F.term t)).ncard := by
    rintro t v hv hm htv ⟨z,hz,hj⟩
    obtain ⟨u,hu,hou,he⟩ := A.outsideNeighbor hz hj
    have hne : u ≠ v := fun he => hou (he.symm ▸ hv)
    rw [← Set.ncard_pair hne]
    exact Set.ncard_le_ncard (Set.insert_subset ⟨hu,he⟩ (Set.singleton_subset_iff.mpr ⟨hm,htv⟩))
  constructor
  · obtain ⟨z,a,b,ha,_,h₁,_,h₂,_,hs⟩ := A.gap (j := j) (i := F.f j+1) (by omega) (by omega)
    have hd : F.f j+1 < l.length := by omega
    exact aux j _ (List.getElem_mem hd) (A.at_index hd (by omega) (by omega))
      (F.belt.next hd) ⟨z,by rwa [← show a = F.f j by omega],hs⟩
  obtain ⟨z,a,b,_,hb,_,h₁,_,h₂,hs⟩ := A.gap (j := j) (i := F.f (j+1)-1) (by omega) (by omega)
  have hd : F.f (j+1)-1 < l.length := by omega
  have he := (F.belt.next (i := F.f (j+1)-1) (by omega)).symm
  simp only [show F.f (j+1)-1+1 = F.f (j+1) by omega] at he
  exact aux (j+1) _ (List.getElem_mem hd) (A.at_index hd (by omega) (by omega))
    he ⟨z,by rwa [← show b = F.f (j+1) by omega],hs⟩

end Frame.Assignment
end Blocks

section Result
open Filter

def Assembled {N : ℕ} (G : SimpleGraph (Fin N)) (K : ℕ) : Prop :=
  ∃ (r : ℕ) (cycle : Fin (r + 3) ↪ Fin N) (attach : Fin N → Fin (r + 3)),
    N ≤ r + 3 + K ∧
    let block : Fin (r + 3) → Set (Fin N) := fun i =>
      {v | v = cycle i ∨ v = cycle (i + 1) ∨ (v ∉ Set.range cycle ∧ attach v = i)}
    (∀ v w, G.Adj v w → ∃ i, v ∈ block i ∧ w ∈ block i) ∧
    ∀ i,
      (G.induce (block i)).Connected ∧
      (G.Adj (cycle i) (cycle (i + 1)) ∨
        (2 ≤ (block i ∩ G.neighborSet (cycle i)).ncard ∧
         2 ≤ (block i ∩ G.neighborSet (cycle (i + 1))).ncard))

lemma assemble {N D : ℕ} {G : SimpleGraph (Fin N)} {l : List (Fin N)}
    (hg : G.Connected) (h : Linear G l D) (hl : margin D ≤ l.length) :
    Assembled G (D+cap D) := by
  obtain ⟨r,⟨F⟩,hn⟩ := h.frame hg hl
  obtain ⟨A⟩ := F.assign
  rw [Fintype.card_fin] at hn
  exact ⟨r,F.term,A.slot,hn,fun _ _ e => A.edges h.spaced e,
    fun i => ⟨A.connected hg i,A.neighbors i⟩⟩

end Result

-- Holes and mask changes. The first estimate permits moving a prescribed number of blanks.
-- A sharper version later charges just the number of missing targets.
section Masks
variable {X S : Set V} {x y u v z t : V}

lemma Plays.image (p : Plays G H K σ a) : σ '' H = K := by
  ext t
  obtain ⟨z,rfl⟩ := σ.surjective t
  rw [Set.mem_image_equiv, Equiv.symm_apply_apply, p.mask]

lemma Plays.count (p : Plays G H K σ a) : K.ncard = H.ncard := by
  rw [← p.image, Set.ncard_image_of_injective _ σ.injective]

lemma Plays.restrict (p : Loop G H σ a) (h : H ⊆ K)
    (hfix : ∀ z ∈ K, σ z = z) : Loop G K σ a := by
  refine ⟨fun z => ⟨fun hz => ?_,fun hz => by rwa [hfix z hz]⟩,
    fun f hf => p.moves f (fun i hi => hf i (h hi))⟩
  rwa [← σ.injective (hfix _ hz)]

lemma Plays.swapMore [DecidableEq V] (p : Loop G H (swap x y) a) (h : H ⊆ K)
    (hx : x ∉ K) (hy : y ∉ K) : Loop G K (swap x y) a :=
  p.restrict h (fun _ hz => swap_apply_of_ne_of_ne (fun he => hx (he ▸ hz))
    (fun he => hy (he ▸ hz)))

def shift (H : Set V) (x y : V) := insert y (H \ {x})

lemma shift_mem : z ∈ shift H x y ↔ z = y ∨ z ∈ H ∧ z ≠ x := Iff.rfl

lemma shift_sub (h : H ⊆ S) (hy : y ∈ S) : shift H x y ⊆ S :=
  Set.insert_subset hy (Set.sdiff_subset.trans h)

lemma Plays.shift [DecidableEq V] (e : G.Adj x y) (hx : x ∈ H) (hy : y ∉ H) :
    Plays G H (PMP.shift H x y) (swap x y) 1 := by
  apply Plays.step e hx
  intro u
  rcases eq_or_ne u x with rfl|hu
  · simp [PMP.shift,hx]
  rcases eq_or_ne u y with rfl|hv
  · simp [PMP.shift,e.ne,hy]
  simp [swap_apply_of_ne_of_ne hu hv,PMP.shift,hu,hv]

lemma FixOff.swap [DecidableEq V] (hx : x ∈ X) (hy : y ∈ X) :
    FixOff X (Equiv.swap x y) := fun _ hz =>
  swap_apply_of_ne_of_ne (fun h => hz (h.symm ▸ hx)) (fun h => hz (h.symm ▸ hy))

lemma shiftWalk [DecidableEq V] {p q : X} (w : (G.induce X).Walk p q)
    (hp : p.val ∈ H) (hq : q.val ∉ H) :
    ∃ σ, Plays G H (shift H p.val q.val) σ w.length ∧ FixOff X σ := by
  induction w generalizing H with
  | nil => exact (hq hp).elim
  | @cons p r q e w ih =>
    have e' : G.Adj p.val r.val := e
    have hpq : p.val ≠ q.val := fun he => hq (he ▸ hp)
    rw [Walk.length_cons]
    by_cases hr : r.val ∈ H
    · obtain ⟨σ,hσ,hf⟩ := ih hr hq
      have hpr : p.val ∈ shift H r.val q.val := Or.inr ⟨hp,e'.ne⟩
      have hrq : r.val ≠ q.val := fun he => hq (he ▸ hr)
      have hrr : r.val ∉ shift H r.val q.val := by simp [shift,hrq]
      have h := hσ.thenDo (Plays.shift e' hpr hrr)
      have heq : shift (shift H r.val q.val) p.val r.val = shift H p.val q.val := by
        ext z
        simp only [shift_mem]
        grind
      rw [heq] at h
      exact ⟨_,h,(FixOff.swap p.property r.property).mul hf⟩
    · have hs := Plays.shift e' hp hr
      by_cases hrq : r.val = q.val
      · rw [← hrq]
        exact ⟨_,hs.weaken (by omega),FixOff.swap p.property r.property⟩
      have hq' : q.val ∉ shift H p.val r.val := by simp [shift,Ne.symm hrq,hq]
      obtain ⟨σ,hσ,hf⟩ := ih (H := shift H p.val r.val) (Set.mem_insert _ _) hq'
      have h := hs.thenDo hσ
      have heq : shift (shift H p.val r.val) r.val q.val = shift H p.val q.val := by
        ext z
        simp only [shift_mem]
        grind
      rw [heq,Nat.add_comm] at h
      exact ⟨_,h,hf.mul (FixOff.swap p.property r.property)⟩

variable [Fintype V]

lemma Join.shift (h : Join G X x y) (hx : x ∈ H) (hy : y ∉ H) :
    ∃ σ, Plays G H (PMP.shift H x y) σ (Fintype.card V) ∧ FixOff X σ := by
  classical
  obtain ⟨hx',hy',h⟩ := h
  obtain ⟨w,hw⟩ := h.exists_isPath
  obtain ⟨σ,hσ,hf⟩ := shiftWalk w hx hy
  exact ⟨σ,hσ.weaken (hw.length_lt.le.trans (Fintype.card_subtype_le _)),hf⟩

lemma Span.masks (h : Span G X) (hH : H ⊆ X) (hK : K ⊆ X) (hc : H.ncard = K.ncard) :
    ∃ σ, Plays G H K σ (H.ncard * Fintype.card V) ∧ FixOff X σ := by
  suffices ∀ m, (K \ H).ncard ≤ m →
      ∃ σ, Plays G H K σ (m * Fintype.card V) ∧ FixOff X σ by
    exact this _ ((Set.ncard_le_ncard Set.sdiff_subset).trans hc.ge)
  intro m
  induction m generalizing H with
  | zero =>
    intro hm
    have he := ((Set.ncard_eq_zero (s := K \ H)).mp (Nat.eq_zero_of_le_zero hm))
    have hh := Set.eq_of_subset_of_ncard_le (Set.sdiff_eq_empty.mp he) hc.le
    subst H
    exact ⟨_,Plays.one.weaken (Nat.zero_le _),fun _ _ => rfl⟩
  | succ m ih =>
    intro hm
    by_cases he : H = K
    · subst H
      exact ⟨_,Plays.one.weaken (Nat.zero_le _),fun _ _ => rfl⟩
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
      (show ¬ H ⊆ K from fun hs => he (Set.eq_of_subset_of_ncard_le hs hc.ge))
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp
      (show ¬ K ⊆ H from fun hs => he (Set.eq_of_subset_of_ncard_le hs hc.le).symm)
    obtain ⟨σ,hσ,hf⟩ := (h _ (hH hx) _ (hK hy)).shift hx hy'
    have hdrop : (K \ shift H x y).ncard < (K \ H).ncard := by
      refine Set.ncard_lt_ncard ?_
      constructor
      · rintro z ⟨hz,hz'⟩
        exact ⟨hz,fun hu => hz' (Or.inr ⟨hu,fun e => hx' (e ▸ hz)⟩)⟩
      · exact fun hh => (hh (show y ∈ K \ H from ⟨hy,hy'⟩)).2 (Or.inl rfl)
    obtain ⟨τ,hτ,hg⟩ := ih (shift_sub hH (hK hy)) (hσ.count.trans hc) (by omega)
    rw [Nat.succ_mul, Nat.add_comm]
    exact ⟨_,hσ.thenDo hτ,hg.mul hf⟩

def holes (f : Fin n ↪ V) := (Set.range f)ᶜ

lemma holes_count (f : Fin n ↪ V) : (holes f).ncard + n = Fintype.card V := by
  have h := Set.ncard_compl_add_ncard (Set.range f)
  rw [Set.ncard_range_of_injective f.injective,Nat.card_fin,Nat.card_eq_fintype_card] at h
  exact h

omit [Fintype V] in
lemma holes_clear (f : Fin n ↪ V) : Clear (holes f) f :=
  fun i h => h ⟨i,rfl⟩

lemma fill (hH : H.ncard + n = Fintype.card V) :
    ∃ f : Fin n ↪ V, holes f = H := by
  classical
  have hc : Fintype.card (↥(Hᶜ)) = n := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    have ht := Set.ncard_compl_add_ncard H
    rw [Nat.card_eq_fintype_card] at ht
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f : Fin n ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have he : Set.range f = Hᶜ := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hz
      obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  exact ⟨f,by rw [holes,he,compl_compl]⟩

omit [Fintype V] in
lemma fullSpan (h : G.Connected) : Span G Set.univ := by
  intro x hx y hy
  obtain ⟨p⟩ := h.preconnected x y
  induction p with
  | nil => exact .self hx
  | cons e p ih => exact (Join.edge e hx (Set.mem_univ _)).trans (ih (Set.mem_univ _) hy)

lemma clearMask (hg : G.Connected) (hH : H.ncard+n = Fintype.card V) (f : Fin n ↪ V) :
    ∃ g, Reach G f g (H.ncard * Fintype.card V) ∧ Clear H g := by
  have he : (holes f).ncard = H.ncard := by have := holes_count f; omega
  obtain ⟨σ,hσ,_⟩ := Span.masks (fullSpan hg) (Set.subset_univ _) (Set.subset_univ _) he
  rw [he] at hσ
  exact ⟨_,hσ.moves _ (holes_clear f),hσ.clear (holes_clear f)⟩

end Masks

-- A core comes with a projection to its vertices. Every edge involving a vertex outside the
-- core stays in one fiber. A large core supplies a connected reserve next to each gate.
section Base
variable {X F Y S : Set V} {D m : ℕ} {x y z u v r w : V}

structure Core (G : SimpleGraph V) (X : Set V) (D : ℕ) where
  rob : Robust G X
  root : V → V
  inside : ∀ u, root u ∈ X
  here : ∀ u ∈ X, root u = u
  size : ∀ t ∈ X, {u | root u = t}.ncard ≤ D
  outer : ∀ u ∉ X, ∀ v, G.Adj u v → root u = root v

def Core.fiber (B : Core G X D) (r : V) := {u | B.root u = r}

lemma Core.only (B : Core G X D) (hx : x ∈ B.fiber r) (hx' : x ∈ X) : x = r :=
  (B.here x hx').symm.trans hx

lemma Core.exit (B : Core G X D) (hx : x ∈ B.fiber r) (hy : y ∉ B.fiber r)
    (e : G.Adj x y) : x = r := by
  by_cases ht : x ∈ X
  · exact B.only hx ht
  exact (hy ((B.outer x ht y e).symm.trans hx)).elim

def Domain (G : SimpleGraph V) (S : Set V) (w : V) : Set V :=
  {z | Join G S w z}

lemma domainSpan : Span G (Domain G S w) := by
  have sub : ∀ t, Join G S w t → Join G (Domain G S w) w t := by
    intro t h
    apply h.induct (P := fun z => Join G (Domain G S w) w z)
    · exact .self (Join.self h.ends.1)
    intro x hx y hy e h'
    have h'' : Join G S w x := h'.ends.2
    exact h'.trans (.edge e h'' (h''.trans (.edge e hx hy)))
  exact fun _ hx _ hy => (sub _ hx).symm.trans (sub _ hy)

lemma domainCover (h : Span G S) (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w) :
    S ⊆ Domain G (S \ {w}) v ∪ Domain G (S \ {v}) w := by
  intro z hz
  have h₁ : v ∈ Domain G (S \ {w}) v := Join.self ⟨hv,hne⟩
  have h₂ : w ∈ Domain G (S \ {v}) w := Join.self ⟨hw,hne.symm⟩
  apply (h v hv z hz).induct
    (P := fun t => t ∈ Domain G (S \ {w}) v ∪ Domain G (S \ {v}) w) (Or.inl h₁)
  intro u _ t ht e hu
  rcases eq_or_ne t v with rfl|htv
  · exact Or.inl h₁
  rcases eq_or_ne t w with rfl|htw
  · exact Or.inr h₂
  rcases hu with hu|hu
  · have hj : Join G (S \ {w}) v u := hu
    exact Or.inl (hj.trans (.edge e hj.ends.2 ⟨ht,htw⟩))
  have hj : Join G (S \ {v}) w u := hu
  exact Or.inr (hj.trans (.edge e hj.ends.2 ⟨ht,htv⟩))

structure Gate (G : SimpleGraph V) (F Y : Set V) (r v w : V) : Prop where
  hr : r ∈ F
  hw : w ∈ Y
  hv : v ∉ F ∪ Y
  sep : ∀ u ∈ F, u ∉ Y
  span : Span G Y
  edge : G.Adj r w
  arm : G.Adj r v
  exit : ∀ x ∈ F, ∀ y ∉ F, G.Adj x y → x = r

lemma Core.gate [Finite V] (B : Core G X D) (hr : r ∈ X) (hb : 2*m+3 ≤ X.ncard) :
    ∃ v ∈ X, ∃ w Y, Y ⊆ X ∧ m < Y.ncard ∧ Gate G (B.fiber r) Y r v w := by
  obtain ⟨v,hv,w,hw,hne,e,f⟩ := Robust.two B.rob (by omega) hr
  let S := X \ {r}
  have hv' : v ∈ S := ⟨hv,e.ne.symm⟩
  have hw' : w ∈ S := ⟨hw,f.ne.symm⟩
  have h : Span G S := fun x hx y hy => B.rob r x hx.1 y hy.1 hx.2 hy.2
  have hd := (Set.ncard_le_ncard (domainCover h hv' hw' hne)).trans (Set.ncard_union_le _ _)
  have hs : S.ncard + 1 = X.ncard := by
    simpa [S] using Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hr)
  have good : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj r a → G.Adj r b →
      Gate G (B.fiber r) (Domain G (S \ {a}) b) r a b := by
    intro a ha b hb' hab ea eb
    refine ⟨B.here r hr,Join.self ⟨hb',hab.symm⟩,?_,?_,domainSpan,eb,ea,
      fun _ hx _ hy he => B.exit hx hy he⟩
    · rintro (ha'|ha')
      · exact ea.ne.symm (B.only ha' ha.1)
      exact (show Join G (S \ {a}) b a from ha').ends.2.2 rfl
    intro t ht ht'
    have hm := (show Join G (S \ {a}) b t from ht').ends.2.1
    exact hm.2 (B.only ht hm.1)
  have sub : ∀ a b, Domain G (S \ {a}) b ⊆ X :=
    fun _ _ t ht => (show Join G _ _ t from ht).ends.2.1.1
  by_cases hh : m < (Domain G (S \ {v}) w).ncard
  · exact ⟨v,hv,w,_,sub _ _,hh,good v hv' w hw' hne e f⟩
  exact ⟨w,hw,v,_,sub _ _,by omega,good w hw' v hv' hne.symm f e⟩

end Base

section Carry
variable [Fintype V] {X Y : Set V} {x y v u : V}

lemma Robust.carryStep (h : Robust G X) (hx : x ∈ X) (hy : y ∈ X) (e : G.Adj x y)
    (hH : H ⊆ X) (he : H.Nonempty) (hx' : x ∉ H) :
    ∃ σ K, Plays G H K σ (Fintype.card V + 1) ∧ FixOff X σ ∧ σ x = y := by
  classical
  have hs : ∃ σ L, Plays G H L σ (Fintype.card V) ∧ FixOff X σ ∧ σ x = x ∧ y ∈ L := by
    by_cases hh : y ∈ H
    · exact ⟨_,_,Plays.one.weaken (Nat.zero_le _),fun _ _ => rfl,rfl,hh⟩
    obtain ⟨p,hp⟩ := he
    have hpx : p ≠ x := fun heq => hx' (heq ▸ hp)
    obtain ⟨σ,hσ,hf⟩ := (h x _ (hH hp) _ hy hpx e.ne.symm).shift hp hh
    exact ⟨_,_,hσ,hf.mono Set.sdiff_subset,hf x (by simp),Or.inl rfl⟩
  obtain ⟨σ,L,hσ,hf,hσx,hy'⟩ := hs
  have hxL : x ∉ L := fun hp => hx' ((hσ.mask x).mp (hσx.symm ▸ hp))
  exact ⟨_,_,hσ.thenDo (Plays.shift e.symm hy' hxL),(FixOff.swap hy hx).mul hf,
    by simp [hσx]⟩

omit [Fintype V] in
lemma Plays.contained (p : Plays G H K σ a) (hf : FixOff X σ) (hH : H ⊆ X) :
    K ⊆ X := by
  rw [← p.image]
  rintro _ ⟨x,hx,rfl⟩
  exact hf.mem (hH hx)

lemma Robust.carry (h : Robust G X) (r : Road G X d x y)
    (hH : H ⊆ X) (he : H.Nonempty) (hx' : x ∉ H) :
    ∃ σ K, Plays G H K σ (d * (Fintype.card V + 1)) ∧ FixOff X σ ∧ σ x = y := by
  obtain ⟨hx,hy,w,hw⟩ := r
  suffices ∀ p q : X, ∀ t : (G.induce X).Walk p q, p.val ∉ H →
      ∃ σ K, Plays G H K σ (t.length * (Fintype.card V + 1)) ∧ FixOff X σ ∧ σ p.val = q.val by
    obtain ⟨σ,K,hσ,hf,heq⟩ := this _ _ w hx'
    exact ⟨σ,K,hσ.weaken (Nat.mul_le_mul_right _ hw),hf,heq⟩
  intro p q t
  induction t using SimpleGraph.Walk.concatRec with
  | Hnil =>
    intro _
    rw [Walk.length_nil, Nat.zero_mul]
    exact ⟨_,_,Plays.one,fun _ _ => rfl,rfl⟩
  | @Hconcat p q z t e ih =>
    intro hp
    obtain ⟨σ,K,hσ,hf,heq⟩ := ih hp
    have he' : K.Nonempty := by rw [← hσ.image]; exact he.image _
    have hq : q.val ∉ K := fun hh => hp ((hσ.mask _).mp (heq.symm ▸ hh))
    obtain ⟨τ,L,hτ,hg,ht⟩ := Robust.carryStep h q.property z.property e
      (hσ.contained hf hH) he' hq
    rw [Walk.length_concat,Nat.succ_mul]
    exact ⟨_,_,hσ.thenDo hτ,hg.mul hf,by rw [Perm.mul_apply,heq,ht]⟩

lemma Robust.prepare (h : Robust G X) (r : Road G X d x v) (hH : H ⊆ X)
    (he : H.Nonempty) (hx : x ∉ H) (hY : Y ⊆ X) (hv : v ∉ Y) (hy : H.ncard ≤ Y.ncard) :
    ∃ σ K, Plays G H K σ (d*(Fintype.card V+1) + H.ncard*Fintype.card V) ∧
      FixOff X σ ∧ σ x = v ∧ K ⊆ Y := by
  obtain ⟨σ,L,hσ,hf,hs⟩ := Robust.carry h r hH he hx
  have ht : L ⊆ X \ {v} := by
    intro z hz
    refine ⟨hσ.contained hf hH hz, ?_⟩
    intro heq
    have : σ x = z := hs.trans (Eq.symm heq)
    exact hx ((hσ.mask _).mp (this.symm ▸ hz))
  obtain ⟨K,hK,hc⟩ := Set.exists_subset_card_eq hy
  have hu : K ⊆ X \ {v} := fun _ hz => ⟨hY (hK hz), fun heq =>
    hv ((show _ = v from heq) ▸ hK hz)⟩
  have hh : Span G (X \ {v}) := fun _ ha _ hb => h v _ ha.1 _ hb.1 ha.2 hb.2
  obtain ⟨τ,hτ,hg⟩ := Span.masks hh ht hu (hσ.count.trans hc.symm)
  rw [hσ.count] at hτ
  exact ⟨_,_,hσ.thenDo hτ,(hg.mono Set.sdiff_subset).mul hf,
    by rw [Perm.mul_apply,hs,hg v (by simp)],hK⟩

end Carry

-- Project a feasible path onto the distinguished pebble and the holes in a bounded fiber.
-- Repeated states can be removed. The compressed path can be replayed while protecting a
-- specified location in the core.
section Views
variable {F Y B B' : Set V} {r v w z x y u p q : V} {m D : ℕ}

def Agree (F K B : Set V) := ∀ z ∈ F, z ∈ K ↔ z ∈ B

lemma Agree.outside [Finite V] (h : Agree F K B) (hc : K.ncard = B.ncard)
    (hs : ¬ B ⊆ F) : ¬ K ⊆ F := by
  intro ht
  have hkb : K ⊆ B := fun _ hk => (h _ (ht hk)).mp hk
  exact hs (Set.eq_of_subset_of_ncard_le hkb hc.ge ▸ ht)

lemma Agree.step (h : Agree F K B) {x' y' : V} (hx : ∀ t ∈ F, t = x' ↔ t = x)
    (hy : ∀ t ∈ F, t = y' ↔ t = y) :
    Agree F (shift K x' y') (shift B x y) := by
  intro t ht
  simp only [shift_mem,hy t ht,h t ht,ne_eq,hx t ht]

def Replay (G : SimpleGraph V) (H F Y : Set V) (u v p : V) (B : Set V) (d : ℕ) :=
  ∃ σ K, Plays G H K σ d ∧ σ v = v ∧ σ u = p ∧ K ⊆ F ∪ Y ∧ Agree F K B

lemma Replay.mono (h : Replay G H F Y u v p B a) (hd : a ≤ b) (he : Agree F B B') :
    Replay G H F Y u v p B' b := by
  obtain ⟨σ,K,hσ,hv,hu,hK,hA⟩ := h
  exact ⟨σ,K,hσ.weaken hd,hv,hu,hK,fun t ht => (hA t ht).trans (he t ht)⟩

lemma replayStable [Finite V] (G : SimpleGraph V) (H F Y : Set V) (u v : V)
    (d : ℕ) (hF : F.ncard ≤ D) :
    ∃ m ≤ D * 2^D, ∀ p ∈ F, ∀ B, Replay G H F Y u v p B ((m+1)*d) →
      Replay G H F Y u v p B (m*d) := by
  classical
  let R (j : ℕ) : Set (V × Set V) :=
    {t | t.1 ∈ F ∧ t.2 ⊆ F ∧ Replay G H F Y u v t.1 t.2 (j*d)}
  have hm : ∀ j, R j ⊆ R (j+1) := by
    intro j t ht
    exact ⟨ht.1,ht.2.1,ht.2.2.mono (Nat.mul_le_mul_right d (Nat.le_succ _)) (fun _ _ => Iff.rfl)⟩
  have hb : ∀ j, (R j).ncard ≤ D*2^D := by
    intro j
    have h := Set.ncard_le_ncard (show R j ⊆ F ×ˢ (𝒫 F) from fun _ ht => ⟨ht.1,ht.2.1⟩)
    rw [Set.ncard_prod, Set.ncard_powerset] at h
    exact h.trans (Nat.mul_le_mul hF (Nat.pow_le_pow_right (by decide) hF))
  have he : ∃ j ≤ D*2^D, R (j+1) ⊆ R j := by
    by_contra! hn
    have hi : ∀ j, j ≤ D*2^D+1 → j ≤ (R j).ncard := by
      intro j
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih =>
        intro hj
        have ht := Set.ncard_lt_ncard (show R j ⊂ R (j+1) from ⟨hm j,hn j (by omega)⟩)
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) ht)
    exact Nat.not_succ_le_self _ ((hi _ le_rfl).trans (hb _))
  obtain ⟨j,hj,h⟩ := he
  refine ⟨j,hj,?_⟩
  intro p hp B hp'
  have ht : (p,B ∩ F) ∈ R (j+1) :=
    ⟨hp,Set.inter_subset_right,hp'.mono le_rfl (fun z hz => by simp [hz])⟩
  exact (h ht).2.2.mono le_rfl (fun z hz => by simp [hz])

variable [Fintype V]

lemma Gate.park (g : Gate G F Y r v w) (h : Replay G H F Y u v p B a)
    (hp : p ∈ F) (hc : B.ncard = H.ncard) (hl : H.ncard < Y.ncard)
    (P : Prop) (hP : P → ¬ B ⊆ F) :
    ∃ σ K, Plays G H K σ (a + Fintype.card V) ∧ σ v = v ∧ σ u = p ∧
      K ⊆ F ∪ Y ∧ Agree F K B ∧ (w ∈ K ↔ P) := by
  obtain ⟨σ,K,hσ,hv,hu,hK,hA⟩ := h
  have done : ∀ τ L, Plays G K L τ (Fintype.card V) → FixOff Y τ → (w ∈ L ↔ P) →
      ∃ σ K, Plays G H K σ (a + Fintype.card V) ∧ σ v = v ∧ σ u = p ∧
        K ⊆ F ∪ Y ∧ Agree F K B ∧ (w ∈ K ↔ P) := by
    intro τ L hτ hf hw
    refine ⟨_,_,hσ.thenDo hτ,?_,?_,hτ.contained (hf.mono Set.subset_union_right) hK,?_,hw⟩
    · rw [Perm.mul_apply,hv,hf v (fun hh => g.hv (Or.inr hh))]
    · rw [Perm.mul_apply,hu,hf p (g.sep _ hp)]
    intro z hz
    have ht := hτ.mask z
    rw [hf z (g.sep _ hz)] at ht
    exact ht.trans (hA z hz)
  by_cases hw : w ∈ K ↔ P
  · exact done _ _ (Plays.one.weaken (Nat.zero_le _)) (fun _ _ => rfl) hw
  by_cases h' : P
  · have hw' : w ∉ K := fun h'' => hw (iff_of_true h'' h')
    obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp (hA.outside (hσ.count.trans hc.symm) (hP h'))
    obtain ⟨τ,hτ,hf⟩ := (g.span _ ((hK ht).resolve_left ht') _ g.hw).shift ht hw'
    exact done _ _ hτ hf (iff_of_true (Or.inl rfl) h')
  have hw' : w ∈ K := by by_contra h''; exact hw (iff_of_false h'' h')
  obtain ⟨t,ht,ht'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (show K.ncard < Y.ncard by rw [hσ.count]; exact hl)
  obtain ⟨τ,hτ,hf⟩ := (g.span _ g.hw _ ht).shift hw' ht'
  have hwt : w ≠ t := fun h'' => ht' (h'' ▸ hw')
  exact done _ _ hτ hf (iff_of_false (by simp [shift,hwt]) h')

variable [DecidableEq V]

lemma Gate.replay (g : Gate G F Y r v w) (h : Replay G H F Y u v p B a)
    (hp : p ∈ F) (hc : B.ncard = H.ncard) (hl : H.ncard < Y.ncard)
    (e : G.Adj x y) (hx : x ∈ B) (hy : y ∉ B) (hpx : p ≠ x)
    (hstay : p = y → x ∈ F) :
    Replay G H F Y u v (swap x y p) (shift B x y) (a + (Fintype.card V + 1)) := by
  by_cases both : x ∉ F ∧ y ∉ F
  · have hpy : p ≠ y := fun he => both.2 (he ▸ hp)
    rw [swap_apply_of_ne_of_ne hpx hpy]
    apply h.mono (by omega)
    intro z hz
    have hx' : z ≠ x := fun h' => both.1 (h' ▸ hz)
    have hy' : z ≠ y := fun h' => both.2 (h' ▸ hz)
    simp [shift_mem,hx',hy']
  obtain ⟨σ,K,hσ,hv,hu,hK,hA,hw⟩ := g.park h hp hc hl (x ∉ F) (fun ho hs => ho (hs hx))
  have ww : w ∉ F := fun hh => g.sep _ hh g.hw
  have out : ∀ t ∉ F, ∀ z ∈ F, z = w ↔ z = t := by
    intro t ht z hz
    exact iff_of_false (fun h' => ww (h' ▸ hz)) (fun h' => ht (h' ▸ hz))
  have step : ∃ x' ∈ F ∪ Y, ∃ y' ∈ F ∪ Y, G.Adj x' y' ∧ x' ∈ K ∧ y' ∉ K ∧
      (∀ t ∈ F, t = x' ↔ t = x) ∧ (∀ t ∈ F, t = y' ↔ t = y) ∧ (x ∈ F → x' = x) := by
    by_cases hx' : x ∈ F
    · have hxx := (hA _ hx').mpr hx
      by_cases hy' : y ∈ F
      · exact ⟨_,Or.inl hx',_,Or.inl hy',e,hxx,fun hz => hy ((hA _ hy').mp hz),
          fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ => rfl⟩
      have he : x = r := g.exit _ hx' _ hy' e
      exact ⟨_,Or.inl hx',_,Or.inr g.hw,he.symm ▸ g.edge,hxx,fun hz => hw.mp hz hx',
        fun _ _ => Iff.rfl,out _ hy',fun _ => rfl⟩
    have hy' : y ∈ F := by by_contra hy'; exact both ⟨hx',hy'⟩
    have he : y = r := g.exit _ hy' _ hx' e.symm
    exact ⟨_,Or.inr g.hw,_,Or.inl hy',he.symm ▸ g.edge.symm,hw.mpr hx',
      fun hz => hy ((hA _ hy').mp hz),out _ hx',fun _ _ => Iff.rfl,fun hz => (hx' hz).elim⟩
  obtain ⟨x',hx',y',hy',e',hxx,hyy,ex,ey,ex'⟩ := step
  rw [← Nat.add_assoc]
  have hs := Plays.shift e' hxx hyy
  have hf := FixOff.swap hx' hy'
  refine ⟨_,_,hσ.thenDo hs,?_,?_,shift_sub hK hy',hA.step ex ey⟩
  · rw [Perm.mul_apply,hv,hf v g.hv]
  rw [Perm.mul_apply,hu]
  by_cases hpy : p = y
  · have hy'y := ((ey p hp).mpr hpy).symm.trans hpy
    rw [hy'y,ex' (hstay hpy)]
  rw [swap_apply_of_ne_of_ne (mt (ex _ hp).mp hpx) (mt (ey _ hp).mp hpy),
    swap_apply_of_ne_of_ne hpx hpy]

lemma Gate.win (g : Gate G F Y r v w) (h : Replay G H F Y u v p B a)
    (hp : p ∈ F) (hc : B.ncard = H.ncard) (hl : H.ncard < Y.ncard)
    (e : G.Adj r p) (hr : r ∈ B) (ho : ¬ B ⊆ F) (hu : u ∉ H) :
    Loop G H (swap u v) (a + Fintype.card V + 6 + (a + Fintype.card V)) := by
  obtain ⟨σ,K,hσ,hv,he,hK,hA,hw⟩ := g.park h hp hc hl True (fun _ => ho)
  apply hσ.back
  have hu' : σ u ∉ K := fun h' => hu ((hσ.mask _).mp h')
  rw [he] at hu'
  rw [he,hv]
  have hv' : v ∉ K := fun h' => g.hv (hK h')
  have hw' := hw.mpr trivial
  have hs : ({r,w} : Set V) ⊆ K := Set.insert_subset ((hA _ g.hr).mpr hr)
    (Set.singleton_subset_iff.mpr hw')
  exact (Plays.exchangeAt e g.arm g.edge (fun h' => g.hv (Or.inl (h' ▸ hp)))
    (fun h' => hu' (h'.symm ▸ hw')) (fun h' => hv' (h'.symm ▸ hw'))).swapMore hs hu' hv'

end Views

section Project
variable {F Y B : Set V} {r v w z x y u p q : V} {m D : ℕ}

lemma toSlide (h : (puzzle G n).Adj f g) :
    ∃ i, G.Adj (f i) (g i) ∧ ∀ j ≠ i, f j = g j := by
  rw [puzzle,fromRel_adj] at h
  rcases h.2 with h|⟨i,hi,hi'⟩
  · exact h
  exact ⟨i,hi.symm,fun j hj => (hi' j hj).symm⟩

lemma actualStep [DecidableEq V] (h : (puzzle G n).Adj f g) :
    ∃ x ∈ holes f, ∃ y ∉ holes f, G.Adj x y ∧ g = act (swap x y) f ∧
      holes g = shift (holes f) x y := by
  obtain ⟨i,e,he⟩ := toSlide h
  have hx : g i ∈ holes f := by
    rintro ⟨j,hj⟩
    by_cases hj' : j = i
    · exact e.ne (hj' ▸ hj)
    exact hj' (g.injective ((he _ hj').symm.trans hj))
  have hy := holes_clear f i
  have heq : g = act (swap (g i) (f i)) f := by
    ext j
    rcases eq_or_ne j i with rfl|hj
    · simp
    rw [act_apply,swap_apply_of_ne_of_ne (fun h' => hx ⟨j,h'⟩)
      (fun h' => hj (f.injective h')),he _ hj]
  refine ⟨_,hx,_,hy,e.symm,heq,?_⟩
  have hmask := Plays.shift e.symm hx hy
  have h' : ∀ σ : Perm V, holes (act σ f) = σ '' holes f := by
    intro σ
    ext t
    obtain ⟨a,rfl⟩ := σ.surjective t
    rw [Set.mem_image_equiv, Equiv.symm_apply_apply]
    simp [holes, Set.mem_range]
  exact (congrArg holes heq).trans ((h' _).trans hmask.image)

def Confined (F : Set V) (r p : V) (B : Set V) :=
  p ∈ F ∧ (p = r → B ⊆ F)

lemma Gate.confine [DecidableEq V] (g : Gate G F Y r v w) (hp : Confined F r p B)
    (e : G.Adj x y) (hx : x ∈ B) (hpx : p ≠ x)
    (hw : G.Adj r p → r ∈ B → B ⊆ F) :
    Confined F r (swap x y p) (shift B x y) ∧ (p = y → x ∈ F) := by
  by_cases hpy : p = y
  · subst y
    have hx' : x ∈ F := by
      by_contra h'
      exact h' (hp.2 (g.exit _ hp.1 _ h' e.symm) hx)
    rw [swap_apply_right]
    refine ⟨⟨hx',?_⟩,fun _ => hx'⟩
    intro he
    subst x
    exact shift_sub (hw e hx) hp.1
  rw [swap_apply_of_ne_of_ne hpx hpy]
  refine ⟨⟨hp.1,?_⟩,fun he => (hpy he).elim⟩
  intro he
  have hs := hp.2 he
  apply shift_sub hs
  by_contra hy
  exact hpx (he.trans (g.exit _ (hs hx) _ hy e).symm)

lemma closedUnder (G : SimpleGraph V) (hc : G.Connected) (P : V → Prop)
    (hx : P x) (step : ∀ s t, G.Adj s t → P s → P t) (y : V) : P y :=
  (fullSpan hc _ (Set.mem_univ _) _ (Set.mem_univ _)).induct hx
    (fun s _ t _ e => step s t e)

def states (D : ℕ) := D*2^D

def gateCost (D N : ℕ) := (states D*(N+1)+N) + 6 + (states D*(N+1)+N)

variable [Fintype V] [DecidableEq V]

lemma Gate.exchange (gt : Gate G F Y r v w) (hF : F.ncard ≤ D) (hH : H ⊆ Y)
    (hl : H.ncard < Y.ncard) (hu : u ∈ F) (hu' : u ≠ r)
    (hc : H.ncard + n = Fintype.card V) (hpuz : (puzzle G n).Connected) :
    Loop G H (swap u v) (gateCost D (Fintype.card V)) := by
  classical
  have huH : u ∉ H := fun hh => gt.sep _ hu (hH hh)
  obtain ⟨f₀,h₀⟩ := fill hc
  obtain ⟨i,hi⟩ : u ∈ Set.range f₀ := by
    by_contra h
    exact huH (h₀ ▸ (show u ∈ holes f₀ from h))
  obtain ⟨m,hm,stable⟩ := replayStable G H F Y u v (Fintype.card V+1) hF
  let t := m*(Fintype.card V+1)
  let P (f : Fin n ↪ V) := Confined F r (f i) (holes f) ∧
    Replay G H F Y u v (f i) (holes f) t
  have hinit : P f₀ := by
    unfold P
    rw [h₀,hi]
    exact ⟨⟨hu,fun he => (hu' he).elim⟩,_,_,Plays.one.weaken (Nat.zero_le _),rfl,rfl,
      hH.trans Set.subset_union_right,fun _ _ => Iff.rfl⟩
  by_contra hwin
  have step : ∀ f g, (puzzle G n).Adj f g → P f → P g := by
    intro f g e h
    have heq : (holes f).ncard = H.ncard := by have := holes_count f; omega
    have stop : G.Adj r (f i) → r ∈ holes f → holes f ⊆ F := by
      intro e' hr
      by_contra h'
      apply hwin
      apply (gt.win h.2 h.1.1 heq hl e' hr h' huH).weaken
      have hm' : t ≤ states D * (Fintype.card V+1) := Nat.mul_le_mul_right _ hm
      unfold gateCost
      omega
    obtain ⟨x,hx,y,hy,exy,he,hg⟩ := actualStep e
    have hpx : f i ≠ x := fun h' => hx ⟨i,h'⟩
    obtain ⟨hs,ht⟩ := gt.confine h.1 exy hx hpx stop
    unfold P
    rw [hg,he,act_apply]
    refine ⟨hs,stable _ hs.1 _ ?_⟩
    rw [Nat.succ_mul]
    exact gt.replay h.2 h.1.1 heq hl exy hx hy hpx ht
  have ht := closedUnder _ hpuz P hinit step (act (swap u v) f₀)
  have hh := ht.1.1
  rw [act_apply,hi,swap_apply_left] at hh
  exact gt.hv (Or.inl hh)

end Project

section Promote
variable [Fintype V] {T S A X : Set V} {x y u v : V} {k D L : ℕ}

def accessCost (D L N : ℕ) :=
  (L+1)*(N+1) + D*N + gateCost D N + ((L+1)*(N+1) + D*N)

lemma Core.access [DecidableEq V] (B : Core G X D) (hX : 2*D+3 ≤ X.ncard)
    (hH : H ⊆ X) (he : H.Nonempty) (hc : H.ncard+n=Fintype.card V) (hd : H.ncard ≤ D)
    (hp : (puzzle G n).Connected) (hu : u ∉ X) (hv : v ∉ H)
    (r : Road G X L (B.root u) v) :
    Loop G H (swap u v) (accessCost D L (Fintype.card V)) := by
  obtain ⟨s,hs,w,Y,hY,hY',gt⟩ := B.gate (B.inside u) hX
  have hr : Road G X (L+1) v s := r.symm.extend gt.arm hs
  have hs' : s ∉ Y := fun h => gt.hv (Or.inr h)
  obtain ⟨σ,K,hσ,hf,hv',hK⟩ := Robust.prepare B.rob hr hH he hv hY hs' (by omega)
  have hne : u ≠ B.root u := fun h => hu (h.symm ▸ B.inside u)
  have hgate := gt.exchange (B.size _ (B.inside u)) hK (by rw [hσ.count]; omega)
    (show u ∈ B.fiber (B.root u) from rfl) hne (by rw [hσ.count]; exact hc) hp
  have hσ' := hσ.weaken (Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _)
  unfold accessCost
  apply hσ'.back
  rw [hv',hf _ hu]
  exact hgate

omit [Fintype V] in
lemma Flex.more (h : Flex G H S k a) (hs : H ⊆ K) :
    Flex G K (S \ K) k a := by
  intro I s u v hk hu hv he pu pv
  obtain ⟨σ,hσ,hf⟩ := h hk hu hv he (fun i hi => (pu i hi).1) (fun i hi => (pv i hi).1)
  refine ⟨_,hσ.restrict hs ?_,hf⟩
  exact fun z hz => hf.rest z (fun i hi he => (pu i hi).2 (he ▸ hz))
    (fun i hi he => (pv i hi).2 (he ▸ hz))

def Nearby [DecidableEq V] (G : SimpleGraph V) (H T S : Set V) (k a : ℕ) :=
  ∀ x ∈ T, x ∈ S ∨ 2*k < {y | y ∈ S ∧ Loop G H (swap x y) a}.ncard

lemma Nearby.place [DecidableEq V] (h : Nearby G H T S k a) (E : Finset V)
    (hE : E.card ≤ 2*k) (he : ∀ x ∈ E, x ∈ T) :
    ∃ σ, Loop G H σ (2*k*a) ∧ ∀ x ∈ E, σ x ∈ S := by
  have all : ∀ F : Finset V, F ⊆ E → ∃ σ, Loop G H σ (F.card*a) ∧
      (∀ x ∈ F, σ x ∈ S) ∧ (∀ x ∈ E, x ∉ F → σ x = x) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.card_empty,zero_mul]
      exact ⟨_,Plays.one,by simp,fun _ _ _ => rfl⟩
    | @insert x F hx ih =>
      intro hF
      have hxE := hF (Finset.mem_insert_self x F)
      have hFE : F ⊆ E := (Finset.subset_insert _ _).trans hF
      obtain ⟨σ,hσ,hp,hq⟩ := ih hFE
      have hx' := hq x hxE hx
      rw [Finset.card_insert_of_notMem hx,Nat.succ_mul]
      rcases h x (he x hxE) with hs|hs
      · refine ⟨_,hσ.weaken (Nat.le_add_right _ _),?_,fun t ht hn =>
          hq t ht (fun hh => hn (Finset.mem_insert_of_mem hh))⟩
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · rwa [hx']
        exact hp _ ht
      have hcard : (σ '' (↑E : Set V)).ncard ≤ 2*k := by
        rw [Set.ncard_image_of_injective _ σ.injective]
        simpa using hE
      obtain ⟨y,hy,hy'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (lt_of_le_of_lt hcard hs)
      have untouched : ∀ t ∈ E, t ≠ x → (swap x y * σ) t = σ t := by
        intro t ht ht'
        exact swap_apply_of_ne_of_ne (fun h' => ht' (σ.injective (h'.trans hx'.symm)))
          (fun h' => hy' ⟨t,ht,h'⟩)
      refine ⟨_,hσ.thenDo hy.2,?_,?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl|ht
        · rw [Perm.mul_apply,hx',swap_apply_left]
          exact hy.1
        rw [untouched _ (hFE ht) (fun h' => hx (h' ▸ ht))]
        exact hp t ht
      intro t ht hn
      rw [untouched _ ht (fun h' => hn (Finset.mem_insert.mpr (Or.inl h')))]
      exact hq t ht (fun hh => hn (Finset.mem_insert_of_mem hh))
  obtain ⟨σ,hσ,hp,_⟩ := all E (Finset.Subset.refl _)
  exact ⟨σ,hσ.weaken (Nat.mul_le_mul_right _ hE),hp⟩

lemma Flex.expand [DecidableEq V] (h : Flex G H S k b) (ha : Nearby G H T S k a) :
    Flex G H T k (2*k*a + b + 2*k*a) := by
  classical
  intro I s u v hs hu hv he pu pv
  let E := s.image u ∪ s.image v
  have hE : E.card ≤ 2*k :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add
      (Finset.card_image_le.trans hs) (Finset.card_image_le.trans hs)).trans (by omega))
  have ht : ∀ x ∈ E, x ∈ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact pu i hi
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact pv i hi
  obtain ⟨σ,hσ,hp⟩ := Nearby.place ha E hE ht
  have h' := h hs (inj_post σ hu) (inj_post σ hv) (he.post σ)
    (fun i hi => hp _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
    (fun i hi => hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  exact h'.back hσ (fun _ _ => rfl) (fun _ _ => rfl)

def pad (D k : ℕ) := D + 3*k + 2

lemma Span.ball (h : Span G X) (hx : x ∈ X) (hd : d ≤ X.ncard) :
    d ≤ (Near G X {x} d).ncard := by
  rcases Span.size h (Set.singleton_subset_iff.mpr hx) (Set.singleton_nonempty x) d with hh|hh
  · exact hd.trans (Set.ncard_le_ncard hh)
  omega

lemma ncard_omit (h : H.ncard ≤ D) (hs : D+k ≤ S.ncard) : k ≤ (S \ H).ncard := by
  have h₁ := Set.ncard_sdiff_add_ncard_of_subset (show S ∩ H ⊆ S from Set.inter_subset_left)
  have h₂ := (Set.ncard_le_ncard (show S ∩ H ⊆ H from Set.inter_subset_right)).trans h
  have he : S \ (S ∩ H) = S \ H := by ext; simp
  rw [he] at h₁
  omega

structure Run (G : SimpleGraph V) (X H : Set V) (D n k : ℕ) extends Core G X D where
  big : 2*D+3 + pad D k ≤ X.ncard
  mask : H ⊆ X
  some : H.Nonempty
  count : H.ncard+n = Fintype.card V
  few : H.ncard ≤ D
  feasible : (puzzle G n).Connected

lemma Run.span (R : Run G X H D n k) : Span G X := fun _ hx _ hy =>
  Robust.join R.rob (by have := R.big; omega) hx hy

lemma Run.near [DecidableEq V] (R : Run G X H D n k) (h : T ⊆ Hᶜ)
    (hS : ∀ z ∈ T, Near G X {R.root z} (pad D k) \ H ⊆ S) :
    Nearby G H T S k (accessCost D (pad D k) (Fintype.card V)) := by
  intro z hz
  by_cases hx : z ∈ X
  · left
    apply hS z hz
    rw [R.here z hx]
    exact ⟨⟨z,rfl,Road.refl hx⟩,h hz⟩
  right
  have hb := R.big
  have ht := Span.ball R.span (R.inside z) (show pad D k ≤ X.ncard from by omega)
  have hl := ncard_omit (k := 2*k+1) R.few (le_trans (by unfold pad; omega) ht)
  refine lt_of_lt_of_le hl (Set.ncard_le_ncard ?_)
  rintro w hw
  refine ⟨hS z hz hw,?_⟩
  obtain ⟨⟨p,hp,r⟩,hw⟩ := hw
  obtain rfl : p = R.root z := hp
  exact R.toCore.access (by omega) R.mask R.some R.count R.few R.feasible hx hw r

end Promote

-- Slow compares the diameter times k with a fixed multiple of the cube of the order.
-- Affordable sorting covers are incompatible with this lower bound.
section FullBound
open Finset
variable {J : Type} [Fintype J] [Fintype V] {k D m N : ℕ}

lemma Cover.fullDiameter (c : Cover G H J k d) (hk : 0 < k)
    (hc : G.Connected) (hn : H.ncard + n = Fintype.card V) :
    k * (puzzle G n).diam ≤ 2 * k * H.ncard * Fintype.card V + (n + k * limit J k) * (3*d) := by
  classical
  let bound := 2 * k * H.ncard * Fintype.card V + (n + k * limit J k) * (3*d)
  have h : (puzzle G n).ediam ≤ ((bound / k : ℕ) : ℕ∞) := by
    apply ediam_le_of_edist_le
    intro f g
    obtain ⟨f',hf,hf'⟩ := clearMask hc hn f
    obtain ⟨g',hg,hg'⟩ := clearMask hc hn g
    obtain ⟨m,hm,hk'⟩ := c.sort hk hf' hg'
    apply ((hf.trans hm).trans hg.symm).weaken
    apply (Nat.le_div_iff_mul_le hk).mpr
    have hw : (wrong f' g').card ≤ n := by simpa using card_le_univ (wrong f' g')
    have h₁ := Nat.add_le_add hw (Nat.mul_le_mul_left k (min_le_right (wrong f' g').card (limit J k)))
    have h₂ := hk'.trans (Nat.mul_le_mul_right _ h₁)
    unfold bound
    rw [show (H.ncard * Fintype.card V + m + H.ncard * Fintype.card V) * k =
      2 * k * H.ncard * Fintype.card V + k * m by ring]
    exact Nat.add_le_add_left h₂ _
  have hh := ENat.toNat_le_toNat h (by simp)
  rw [ENat.toNat_natCast] at hh
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hk).mp hh

def Slow (G : SimpleGraph V) (n k : ℕ) :=
  2500 * (Fintype.card V)^3 < k * (puzzle G n).diam

omit [Fintype J] in
lemma slow_of_cubic {N : ℕ} {G : SimpleGraph (Fin N)} {c : ℝ}
    (hkc : (2500 : ℝ) < k * c) (hN : 0 < N)
    (hc : c * (N : ℝ)^3 ≤ ((puzzle G n).diam : ℝ)) :
    Slow G n k := by
  have ht := mul_lt_mul_of_pos_right hkc (by positivity : 0 < (N : ℝ)^3)
  rw [mul_assoc] at ht
  have hh := ht.trans_le (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  unfold Slow
  rw [Fintype.card_fin]
  exact_mod_cast hh

lemma Slow.noCover (s : Slow G n k) (hg : G.Connected)
    (hn : H.ncard+n = Fintype.card V) (hk : 0 < k)
    (hb : k + k * overhead k ≤ Fintype.card V)
    (c : Cover G H J k d) (hj : Fintype.card J ≤ k+1)
    (hd : d ≤ 400 * (Fintype.card V)^2) : False := by
  have hlim : limit J k ≤ overhead k := by
    unfold limit overhead
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hj hj)
  have hm := Nat.mul_le_mul_left k hlim
  let N := Fintype.card V
  apply (not_le.mpr s)
  apply (c.fullDiameter hk hg hn).trans
  change 2 * k * H.ncard * N + (n + k * limit J k) * (3*d) ≤ 2500 * N^3
  calc
    _ ≤ 2*N*N*N + (2*N)*(3*(400*N^2)) := by
      exact Nat.add_le_add (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by unfold N; omega)) (by unfold N; omega)))
        (Nat.mul_le_mul (by unfold N; omega) (Nat.mul_le_mul_left _ hd))
    _ = 2402 * N^3 := by ring
    _ ≤ 2500 * N^3 := Nat.mul_le_mul_right _ (by decide)

end FullBound

section Rate
variable {D k t N : ℕ}

lemma routeRate (hN : floorSize k t ≤ N) :
    routeBound N k (radius N k t) ≤ 384 * N^2 := by
  unfold floorSize at hN
  have hpos : 1 ≤ N := by omega
  have hsmall : 14*N + 6 ≤ 20*N := by omega
  have hrad : k * radius N k t ≤ 3*N := by
    have h₁ := Nat.mul_div_le N k
    unfold radius
    calc
      _ = 2 * (k * (N / k)) + k * (t + (3*k+2)) := by ring
      _ ≤ 3*N := by omega
  have hspare : k * linkCost N (3*k) ≤ N * (20*N) := by
    unfold linkCost
    rw [← Nat.mul_assoc, Nat.mul_comm k]
    exact Nat.mul_le_mul (by omega) hsmall
  have hlink : k * linkCost N (radius N k t) ≤ (3*N) * (20*N) := by
    unfold linkCost
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul hrad hsmall
  unfold routeBound wheelBound
  calc
    _ ≤ 3 * (3 * (2*N*N + N*(20*N)) + (2*N*N + 3*N*(20*N))) := by gcongr
    _ = 384 * N^2 := by ring

def rate (D k : ℕ) := 4*(pad D k+1) + 2*D + 4*states D + 8

lemma accessRate (hn : 1 ≤ N) :
    accessCost D (pad D k) N ≤ rate D k * N := by
  have hs : N+1 ≤ 2*N := by omega
  have h₁ := Nat.mul_le_mul_left (pad D k+1) hs
  have h₂ := Nat.mul_le_mul_left (states D) hs
  have h₃ : 6 ≤ 6*N := by omega
  unfold accessCost gateCost rate
  calc
    _ ≤ ((pad D k+1)*(2*N)+D*N) +
        ((states D*(2*N)+N)+6*N+(states D*(2*N)+N)) + ((pad D k+1)*(2*N)+D*N) := by omega
    _ = _ := by ring

def budget (D k : ℕ) :=
  1 + k + k*overhead k + k*rate D k + k*(186*(3*k+2)) + floorSize k (6*k+2*pad D k)

lemma budget_access (h : budget D k ≤ N) :
    2*k*accessCost D (pad D k) N ≤ 2*N^2 := by
  unfold budget at h
  calc
    _ ≤ 2*k*(rate D k*N) := Nat.mul_le_mul_left _ (accessRate (by omega))
    _ = 2*(k*rate D k)*N := by ring
    _ ≤ 2*N*N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

lemma budget_short (h : budget D k ≤ N) : k*smallCost N k ≤ 384*N^2 := by
  unfold budget at h
  calc
    _ ≤ k*((186*(3*k+2))*N) := Nat.mul_le_mul_left _ (smallCost_le (by omega))
    _ = (k*(186*(3*k+2)))*N := by ring
    _ ≤ N*N := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 384*N^2 := by rw [sq]; omega

lemma budget_route (h : budget D k ≤ N) (hd : d ≤ radius N k (6*k) + 2*pad D k) :
    routeBound N k d ≤ 384*N^2 := by
  unfold budget at h
  refine le_trans ?_ (routeRate (k := k) (t := 6*k+2*pad D k) (by omega))
  have hd' : d ≤ radius N k (6*k+2*pad D k) := by unfold radius at *; omega
  unfold routeBound wheelBound linkCost
  gcongr

end Rate

section FullCover
variable [Fintype V] {X T S C : Set V} {x y : V} {D k t : ℕ}

structure Situation (G : SimpleGraph V) (X : Set V) (D n k : ℕ) extends Core G X D where
  big : 2*D+3 + pad D k ≤ X.ncard
  holes_lo : n+2 ≤ Fintype.card V
  holes_hi : Fintype.card V ≤ n+D
  feasible : (puzzle G n).Connected
  graph : G.Connected
  pos : 0 < k
  lower : Slow G n k
  paid : budget D k ≤ Fintype.card V

lemma Situation.start (B : Situation G X D n k) (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y) :
    ∃ H, ({x,y} : Set V) ⊆ H ∧ ∃ R : Run G X H D n k, R.toCore = B.toCore := by
  have h₁ := B.big
  have h₂ := B.holes_lo
  have h₃ := B.holes_hi
  obtain ⟨H,hH,hH',hc⟩ := Set.exists_subsuperset_card_eq (n := Fintype.card V - n)
    (show ({x,y} : Set V) ⊆ X from Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
    (by rw [Set.ncard_pair hn]; omega) (by omega)
  exact ⟨H,hH,⟨B.toCore,h₁,hH',⟨x,hH (Set.mem_insert _ _)⟩,by omega,by omega,B.feasible⟩,rfl⟩

lemma Run.promote (R : Run G X H D n k) (hN : budget D k ≤ Fintype.card V)
    (hxy : ({x,y} : Set V) ⊆ H)
    (h : Flex G {x,y} (S \ {x,y}) k d) (hd : d ≤ 384*(Fintype.card V)^2)
    (ht : T ⊆ Hᶜ) (hs : ∀ z ∈ T, Near G X {R.root z} (pad D k) ⊆ S) :
    Flex G H T k (400 * (Fintype.card V)^2) := by
  classical
  have h' : Flex G H (S \ H) k d :=
    Flex.mono (Flex.more h hxy) (fun _ hz => ⟨⟨hz.1,fun he => hz.2 (hxy he)⟩,hz.2⟩) le_rfl
  have ha := R.near ht (S := S \ H) (fun z hz _ hw => ⟨hs z hz hw.1,hw.2⟩)
  intro I s u v hk hu hv he pu pv
  exact Flex.mono (b := 400*(Fintype.card V)^2) (Flex.expand h' ha) Set.Subset.rfl (by have := budget_access hN; omega) hk hu hv he pu pv

lemma Situation.blocked (B : Situation G X D n k) (hx : x ∈ X) (hy : y ∈ X)
    (hn : x ≠ y) (h : Flex G {x,y} (X \ {x,y}) k d)
    (hd : d ≤ 384*(Fintype.card V)^2) : False := by
  obtain ⟨H,hH,R,_⟩ := B.start hx hy hn
  have hh : Flex G H Hᶜ k (400*(Fintype.card V)^2) := R.promote B.paid hH h hd (Set.Subset.rfl (s := Hᶜ)) (fun _ _ => near_sub)
  have hcard : 3*k ≤ Hᶜ.ncard := by
    have h₁ := R.few
    have h₂ := R.big
    unfold pad at h₂
    have h₃ := Set.ncard_le_ncard (Set.subset_univ X)
    have h₄ := Set.ncard_compl_add_ncard H
    rw [Set.ncard_univ] at h₃
    omega
  let c : Cover G H Unit k (400*(Fintype.card V)^2) :=
    { zone := fun _ => Hᶜ
      color := fun _ => ()
      mem := fun _ h => h
      flex := fun _ => hh
      common := fun _ _ => by rw [Set.inter_self]; exact hcard }
  have hb := B.paid
  unfold budget at hb
  exact B.lower.noCover B.graph R.count B.pos (by omega) c (by simp) le_rfl

lemma Situation.notWide (B : Situation G X D n k) (ht : t ≤ 6*k)
    (x y : V) : ¬ Wide G X x y k t := by
  intro hw
  classical
  have hb := B.big
  have hne : X.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨u,hu⟩ := hne
  obtain ⟨a,ha⟩ := hw _ hu
  obtain ⟨H,hH,R,_⟩ := B.start (a.inside a.hub.hx) (a.inside a.hub.hy) a.hub.diff
  obtain ⟨P⟩ := Wide.plan hw B.rob ⟨u,hu⟩ B.pos
  let r := radius (Fintype.card V) k t
  let m := r + pad D k
  let Z := fun j : P.centers => {p | p ∉ H ∧ R.root p ∈ Near G X (P.work j).ring m}
  have big : pad D k ≤ m := by unfold m; omega
  have overlap : 3*k ≤ (Near G X {x} m \ H).ncard := by
    have h₁ := Span.ball R.span (a.inside a.hub.hx) (show pad D k ≤ X.ncard by omega)
    have h₂ := h₁.trans (Set.ncard_le_ncard (near_mono big))
    exact ncard_omit R.few ((show D+3*k ≤ pad D k by unfold pad; omega).trans h₂)
  have common : ∀ j, Near G X {x} m \ H ⊆ Z j := by
    rintro j p ⟨hp,hp'⟩
    have hx : p ∈ X := near_sub hp
    refine ⟨hp',?_⟩
    rw [R.here _ hx]
    obtain ⟨v,hv,hv'⟩ := hp
    obtain rfl : v = x := hv
    exact ⟨_,(P.work j).hub.hx,hv'⟩
  have hcost : routeBound (Fintype.card V) k (m+pad D k) ≤ 384*(Fintype.card V)^2 := by
    apply budget_route B.paid
    unfold m r radius
    omega
  let c : Cover G H P.centers k (400*(Fintype.card V)^2) :=
    { zone := Z
      color := fun z => P.assign (R.root z)
      mem := fun z hz => ⟨hz,near_mono (show r ≤ m by unfold m; omega)
        (P.reach _ (R.inside z))⟩
      flex := fun j => R.promote B.paid hH
        ((P.work j).hub.radius R.rob (P.work j).inside (P.work j).long (P.work j).misses _)
        hcost (fun _ hp => hp.1) (fun _ hp _ hq => Near.cross hp.2 hq)
      common := fun i j => overlap.trans (Set.ncard_le_ncard (Set.subset_inter (common i) (common j))) }
  have hd := B.paid
  unfold budget at hd
  exact B.lower.noCover B.graph R.count B.pos (by omega) c
    (by rw [Fintype.card_coe]; exact P.count) le_rfl

end FullCover

section FullShort
variable {X : Set V} {x y z u v a b : V} {l : List V} {k D : ℕ}

lemma grow_triangle_in [Fintype V] (h : Robust G X) (hN : 4 ≤ X.ncard)
    (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (ex : G.Adj x y) (ey : G.Adj y z) (ez : G.Adj z x) :
    ∃ u v l, Circuit G u v l ∧ cells (u::v::l) ⊆ X := by
  classical
  let C : Set V := {x,y,z}
  have hn : 3 ≤ X.ncard := by omega
  have hspan : Span G X := fun _ hp _ hq => Robust.join h hn hp hq
  have hx : x ∈ C := Set.mem_insert _ _
  have hy : y ∈ C := by simp [C]
  have hz : z ∈ C := by simp [C]
  have hm : ¬ X ⊆ C := by
    intro hh
    have ht := (Set.ncard_le_ncard hh).trans (Set.ncard_insert_le x {y,z})
    rw [Set.ncard_pair ey.ne] at ht
    omega
  have sub : C ⊆ X := Set.insert_subset hxX (Set.insert_subset hyX (Set.singleton_subset_iff.mpr hzX))
  obtain ⟨u,hu,a,ha,ha',e⟩ := Span.grow hspan sub ⟨x,hx⟩ hm
  have hsize : 3 ≤ C.ncard := by
    unfold C
    rw [Set.ncard_insert_of_notMem (by simp [ex.ne,ez.ne.symm]), Set.ncard_pair ey.ne]
  obtain ⟨w,hw,hwu,_⟩ := third hsize u u
  obtain ⟨v,hv,hvu,s,hs,hs',ha'',hc⟩ := Robust.ear h sub hu ha ha' e hw hwu
  obtain ⟨b,hb,hbu,hbv⟩ := third hsize u v
  have hall : ∀ t ∈ C, ∀ r ∈ C, t ≠ r → G.Adj t r := by
    intro t ht r hr htr
    simp [C] at ht hr
    rcases ht with rfl|rfl|rfl <;> rcases hr with rfl|rfl|rfl <;>
      first | exact ex | exact ey | exact ez | exact ex.symm | exact ey.symm | exact ez.symm |
        exact (htr rfl).elim
  have ho : ∀ i ∈ C, i ∉ s := fun i hi h' => (hs' h').2 hi
  refine ⟨b,u,_,triangle_circuit hs (List.ne_nil_of_mem ha'') hc
    (hall _ hb _ hu hbu) (hall _ hb _ hv hbv) hvu.symm (ho _ hu) (ho _ hv) (ho _ hb),?_⟩
  intro t ht
  simp [cells] at ht
  rcases ht with rfl|rfl|ht|rfl
  · exact sub hb
  · exact sub hu
  · exact (hs' ht).1
  · exact sub hv

lemma Robust.circuit_in [Fintype V] (h : Robust G X) (hN : 4 ≤ X.ncard) :
    ∃ x y l, Circuit G x y l ∧ cells (x::y::l) ⊆ X := by
  classical
  obtain ⟨x,hx⟩ := Set.nonempty_of_ncard_ne_zero (show X.ncard ≠ 0 by omega)
  have hn : 3 ≤ X.ncard := by omega
  obtain ⟨y,hy,z,hz,hyz,e,e'⟩ := Robust.two h hn hx
  obtain ⟨l,c,hl⟩ := Robust.strand h hn e hx hy hz
  by_cases hlen : 4 ≤ l.length
  · obtain ⟨r,hr,_,he⟩ := c.circuit e hlen
    exact ⟨x,y,r,hr,he ▸ c.inside⟩
  obtain ⟨r,rfl⟩ := c.middle e.ne.symm
  have hh : z ∈ r := by simpa [hyz.symm,e'.ne.symm] using hl
  have h₁ : r.length = 1 := by
    simp at hlen
    have := List.length_pos_of_mem hh
    omega
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp h₁
  obtain rfl := List.mem_singleton.mp hh
  have ey := (List.isChain_cons_cons.mp c.chain).1
  exact grow_triangle_in h hN hx hy hz e ey e'.symm


variable [Fintype V] [DecidableEq V]

lemma smallFlex_in (h : Robust G X) (hk : 0 < k)
    (hshort : ∀ x y l, ¬ Long G X k x y l)
    (hN : 3*k+2 ≤ X.ncard) (c : Circuit G x y l) (hc : cells (x::y::l) ⊆ X) :
    Flex G {x,y} (X \ {x,y}) k (k*smallCost (Fintype.card V) k) := by
  let C := cells (x::y::l)
  have hs : l.length < 3*k :=
    lt_of_not_ge fun he => hshort x y l ⟨c,hc,he⟩
  have hn : 3 ≤ X.ncard := by omega
  have hspan : Span G X := fun _ hp _ hq => Robust.join h hn hp hq
  obtain ⟨r⟩ := c.hub
  have hmiss : ¬ X ⊆ C := by
    intro hh
    have h₁ := Set.ncard_le_ncard hh
    unfold C at h₁
    rw [cells_count c.distinct] at h₁
    simp only [List.length_cons] at h₁
    omega
  obtain ⟨v,hv,p,hpX,hp,e⟩ := Span.grow hspan hc ⟨x,r.hx⟩ hmiss
  have hset : C \ {x,y} = cells l := by
    ext t
    have h₁ := c.distinct.notMem
    have h₂ := c.distinct.tail.notMem
    simp [C,cells] at h₁ h₂ ⊢
    grind
  have hXV : X.ncard ≤ Fintype.card V := by simpa using Set.ncard_le_ncard (Set.subset_univ X)
  obtain ⟨w⟩ := c.wheel
  let w' : Wheel G {x,y} (C \ {x,y}) (Fintype.card V) (3*k+2) := by
    rw [hset]
    refine ⟨w.spin,w.run.weaken (by omega),w.fixed,?_⟩
    intro u hu v hv
    obtain ⟨j,hj,he⟩ := w.orbit _ hu _ hv
    exact ⟨j,by omega,he⟩
  have hh : ∀ z ∈ X \ ({x,y} : Set V), z ∈ C \ {x,y} ∨
      Link G {x,y} (C \ {x,y}) (linkCost (Fintype.card V) (3*k+2)) z := by
    intro z hz
    by_cases hz' : z ∈ C
    · exact Or.inl ⟨hz',hz.2⟩
    have hr := Robust.small h hn hk hshort (List.isChain_cons_cons.mp c.chain).1
      (hc r.hx) (hc r.hy) hz.1
    exact Or.inr (r.near h hc ⟨y,r.hy,hr⟩ hz')
  have hp' : p ∉ C \ {x,y} := fun h => hp h.1
  have hp'' : p ∉ ({x,y} : Set V) := fun hh => hp (hh.elim (fun h => h.symm ▸ r.hx)
    (fun h => (show p = y from h).symm ▸ r.hy))
  intro I s u v hs hu hv he pu pv
  have hlink := (hh _ ⟨hpX,hp''⟩).resolve_left hp'
  have hsingle : ∀ i ∈ s, Loop G {x,y} (swap (u i) (v i)) (smallCost (Fintype.card V) k) := by
    intro i hi
    have h₁ := w'.star hp' hlink (hh _ (pu _ hi))
    have h₂ := w'.star hp' hlink (hh _ (pv _ hi))
    unfold smallCost
    rcases eq_or_ne (v i) p with heq|heq
    · rw [heq]
      exact h₁.weaken (by omega)
    exact (h₁.via h₂ (he i hi i hi) heq).weaken (by omega)
  exact (offer_each hu hv he hsingle).weaken (Nat.mul_le_mul_right _ hs)

omit [DecidableEq V] in
lemma Situation.tight (B : Situation G X D n k) : ∃ l, Tight G X k l := by
  classical
  have hb := B.big
  unfold pad at hb
  have hk := B.pos
  have hlong : ∃ x y l, Long G X k x y l := by
    by_contra! h
    obtain ⟨x,y,l,c,hc⟩ := Robust.circuit_in B.rob (by omega)
    have hf : Flex G {x,y} (X \ {x,y}) k (k*smallCost (Fintype.card V) k) := smallFlex_in B.rob hk h (by omega) c hc
    exact B.blocked (hc (show x ∈ x::y::l from List.mem_cons_self))
      (hc (show y ∈ x::y::l by simp)) (List.isChain_cons_cons.mp c.chain).1.ne hf
      (budget_short B.paid)
  obtain ⟨x,y,l,h⟩ := hlong
  have hnear : ∃ l', NearFull G X k x y l' := by
    by_contra! hh
    exact B.notWide (t := 3*k+2) (by omega) x y (Robust.wide B.rob hk h hh)
  obtain ⟨l',h'⟩ := hnear
  exact exists_tight h'

end FullShort

section Mass
variable {X C S : Set V} {x y u v z : V} {k D : ℕ} {l : List V}

lemma Core.mass [Finite V] (B : Core G X D) (h : S ⊆ X) :
    (B.root ⁻¹' S).ncard ≤ S.ncard*D := by
  classical
  let _ := Fintype.ofFinite V
  have aux : ∀ s : Finset V, (↑s : Set V) ⊆ X → (B.root ⁻¹' (↑s : Set V)).ncard ≤ s.card*D := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      intro hs
      have ha' := hs (Finset.mem_insert_self a s)
      have hs' : (↑s : Set V) ⊆ X := fun _ ht => hs (Finset.mem_insert_of_mem ht)
      have he : B.root ⁻¹' (↑(insert a s : Finset V) : Set V) =
          (B.root ⁻¹' (↑s : Set V)) ∪ B.fiber a := by
        ext
        simp [Core.fiber,or_comm]
      rw [he, Finset.card_insert_of_notMem ha,Nat.succ_mul]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (ih hs') (B.size _ ha'))
  simpa only [Set.coe_toFinset, ← Set.ncard_eq_toFinset_card'] using aux S.toFinset (by simpa)

lemma Core.whole [Fintype V] (B : Core G X D) :
    Fintype.card V ≤ X.ncard*D := by
  have he : B.root ⁻¹' X = Set.univ := Set.eq_univ_of_forall B.inside
  have h := B.mass (Set.Subset.rfl (s := X))
  rwa [he,Set.ncard_univ,Nat.card_eq_fintype_card] at h

lemma Core.constant (B : Core G X D) (p : Join G Xᶜ u v) : B.root u = B.root v :=
  p.induct (P := fun t => B.root u = B.root t) rfl
    (fun _ hx _ _ e he => he.trans (B.outer _ hx _ e))

def fringe (G : SimpleGraph V) (C : Set V) := {z | z ∉ C ∧ ∃ t ∈ C, G.Adj t z}

lemma Core.reaches (B : Core G X D) (hg : G.Connected) (hc : C ⊆ X)
    (hz : z ∉ C) (hr : B.root z ∈ C) :
    B.root z ∈ B.root '' fringe G C := by
  have hx : z ∉ X := fun h => hz (B.here z h ▸ hr)
  obtain ⟨a,h,_,p,e⟩ := sees_some hg ⟨_,B.inside z⟩ hx
  have he := B.constant p
  have ha : B.root z = a := he.trans ((B.outer _ p.ends.2 _ e).trans (B.here _ h))
  exact ⟨_,⟨fun hh => p.ends.2 (hc hh),_,ha ▸ hr,e.symm⟩,he.symm⟩

lemma Core.defect [Finite V] (B : Core G X D) (hg : G.Connected) (hc : C ⊆ X)
    (h₁ : X.ncard < C.ncard + 3*k) (h₂ : (fringe G C).ncard < 3*k) :
    Cᶜ.ncard ≤ (6*k)*D := by
  let S := (X \ C) ∪ B.root '' fringe G C
  have hS : S ⊆ X := by
    rintro _ (hx|⟨z,_,rfl⟩)
    · exact hx.1
    exact B.inside z
  have hs : Cᶜ ⊆ B.root ⁻¹' S := by
    intro z hz
    by_cases hr : B.root z ∈ C
    · exact Or.inr (B.reaches hg hc hz hr)
    exact Or.inl ⟨B.inside _,hr⟩
  have hm : S.ncard ≤ 6*k := by
    refine (Set.ncard_union_le _ _).trans ?_
    have ht := Set.ncard_sdiff_add_ncard_of_subset hc
    have hh := Set.ncard_image_le (s := fringe G C) (f := B.root)
    omega
  exact (Set.ncard_le_ncard hs).trans ((B.mass hS).trans (Nat.mul_le_mul_right _ hm))

variable [Fintype V]

lemma Situation.fringe (B : Situation G X D n k) (h : Hub G x y C (Fintype.card V))
    (hi : C ⊆ X) (h₁ : 3*k+2 ≤ C.ncard) (h₂ : X.ncard < C.ncard + 3*k) :
    (PMP.fringe G C).ncard < 3*k := by
  classical
  by_contra! hb
  have hk := B.pos
  have hs : 3*k ≤ (C \ {x,y}).ncard := by
    have h₃ := Set.ncard_sdiff_add_ncard_of_subset (show ({x,y} : Set V) ⊆ C from
      Set.insert_subset h.hx (Set.singleton_subset_iff.mpr h.hy))
    rw [Set.ncard_pair h.diff] at h₃
    omega
  have hspan : Span G X := fun _ hx _ hy => Robust.join B.rob (by have := B.big; omega) hx hy
  have hn := Span.all_near hspan hi ⟨x,h.hx⟩ h₂
  apply B.blocked (hi h.hx) (hi h.hy) h.diff _ (budget_route B.paid (d := 3*k) (by unfold radius; omega))
  apply h.rot.flex hs hb
  · rintro z ⟨hz,p,hp,e⟩
    refine ⟨fun hh => hz hh.1,(h.direct hz hp e).weaken ?_⟩
    unfold linkCost
    have ht := Nat.mul_le_mul_right (14*Fintype.card V+6) (by omega : 1 ≤ 3*k)
    omega
  rintro z ⟨hz,hz'⟩
  by_cases hzc : z ∈ C
  · exact Or.inl ⟨hzc,hz'⟩
  exact Or.inr (h.near B.rob hi (hn hz) hzc)

def defect (D k : ℕ) := (6*k)*D + 3*k

lemma Situation.extra (B : Situation G X D n k) (h : Tight G X k l)
    (hl : 3*k+2 ≤ l.length) : (cells l)ᶜ.ncard ≤ defect D k := by
  classical
  have hm : X.ncard < (cells l).ncard + 3*k := by rw [cells_count h.1.nd]; exact h.2.2.1
  apply le_trans (B.toCore.defect B.graph h.2.1 hm _) (Nat.le_add_right _ _)
  have hk := B.pos
  rcases l with _|⟨x,_|⟨y,l⟩⟩
  · simp at hl
  · simp at hl
  simp only [List.length_cons] at hl
  obtain ⟨hub⟩ := (h.1.asCircuit (by omega)).hub
  exact B.fringe hub h.2.1 (by rw [cells_count h.1.nd]; exact hl) hm

end Mass

-- Project exterior paths to the core. No shortcut implies that contacts are close in cyclic
-- order. Rotate the indexing to start in a clean interval, so ordinary indices suffice.
section CoreShape
variable {X C : Set V} {u v z a b : V} {k D : ℕ} {l : List V}

lemma Core.shadow (B : Core G X D) (p : Join G Cᶜ a b) :
    B.root a = B.root b ∨ Join G (X \ C) (B.root a) (B.root b) := by
  apply p.induct (P := fun t => B.root a = B.root t ∨ Join G (X \ C) (B.root a) (B.root t))
    (Or.inl rfl)
  intro x hx y hy e h
  by_cases he : B.root x = B.root y
  · rwa [← he]
  have hx' : x ∈ X := by by_contra h'; exact he (B.outer _ h' _ e)
  have hy' : y ∈ X := by by_contra h'; exact he (B.outer _ h' _ e.symm).symm
  have hh : Join G (X \ C) (B.root x) (B.root y) := by
    rw [B.here _ hx',B.here _ hy']
    exact Join.edge e ⟨hx',hx⟩ ⟨hy',hy⟩
  exact Or.inr (h.elim (fun he => he.symm ▸ hh) (fun h' => h'.trans hh))

lemma Core.contact (B : Core G X D) (hC : C ⊆ X) (ha : a ∉ C) (hu : u ∈ C)
    (e : G.Adj a u) : B.root a = u ∨ B.root a ∈ X \ C ∧ G.Adj (B.root a) u := by
  by_cases h : a ∈ X
  · right
    rw [B.here _ h]
    exact ⟨⟨h,ha⟩,e⟩
  exact Or.inl ((B.outer a h u e).trans (B.here _ (hC hu)))

lemma Core.ear (B : Core G X D) (hC : C ⊆ X) (hu : Sees G C z u) (hv : Sees G C z v)
    (hne : u ≠ v) :
    ∃ s, s.Nodup ∧ cells s ⊆ X \ C ∧ (u::(s ++ [v])).IsChain G.Adj := by
  obtain ⟨hu,a,pa,ea⟩ := hu
  obtain ⟨hv,b,pb,eb⟩ := hv
  have hj : Join G (X \ C) (B.root a) (B.root b) := by
    rcases B.shadow (pa.symm.trans pb) with h|h
    · rw [← h]
      apply Join.self
      rcases B.contact hC pa.ends.2 hu ea with ha|ha
      · rcases B.contact hC pb.ends.2 hv eb with hb|hb
        · exact (hne (ha.symm.trans (h.trans hb))).elim
        exact h.symm ▸ hb.1
      exact ha.1
    exact h
  have e₁ := (B.contact hC pa.ends.2 hu ea).resolve_left (fun he => hj.ends.1.2 (he.symm ▸ hu))
  have e₂ := (B.contact hC pb.ends.2 hv eb).resolve_left (fun he => hj.ends.2.2 (he.symm ▸ hv))
  obtain ⟨s,hs,hq,-,hc⟩ := hj.between e₁.2.symm e₂.2
  exact ⟨_,hs,hq,hc⟩

variable [DecidableEq V] [Fintype V]

lemma Tight.closeIn (h : Tight G X k l) (hk : 0 < k) (hr : Robust G X)
    (hN : 10*k+2 ≤ X.ncard) (hw : ∀ a b, ¬ Wide G X a b k (6*k))
    (hu : u ∈ l) (hv : v ∈ l) (hlt : l.idxOf u < l.idxOf v)
    {s : List V} (hs : s.Nodup) (ho : cells s ⊆ X \ cells l)
    (hc : (u::(s ++ [v])).IsChain G.Adj) :
    Close l.length (s.length+1) (l.idxOf u) (l.idxOf v) := by
  obtain ⟨p,q,r,rfl⟩ := idx_order h.1.nd hu hv hlt
  have hb : Belt G (u::(q ++ v::(r ++ p))) := by
    simpa using h.1.turn
  have he : cells (u::(q ++ v::(r ++ p))) = cells (p ++ u::(q ++ v::r)) := by
    ext
    simp [cells]
    tauto
  have h' := h.same hb he
  have hsep : ∀ a ∈ s, a ∉ u::(q ++ v::(r ++ p)) := by
    intro a ha ht
    exact (ho ha).2 (he ▸ (show a ∈ cells (u::(q ++ v::(r ++ p))) from ht))
  have hcut := h'.no_cut hk hr hN hw hs (fun _ ha => (ho ha).1) hsep hc
  obtain ⟨hu',hv'⟩ := indices h.1.nd
  unfold Close
  rw [hu',hv']
  simp only [List.length_append,List.length_cons] at hcut ⊢
  omega


lemma Situation.spaced (B : Situation G X D n k) (h : Tight G X k l)
    (hN : 10*k+2 ≤ X.ncard) : Spaced G l (defect D k) := by
  have hm := h.2.2.1
  have hw : ∀ a b, ¬ Wide G X a b k (6*k) := B.notWide le_rfl
  have ht := B.extra h (by omega)
  refine ⟨h.1,ht,?_,?_⟩
  · intro u hu v hv e hlt
    exact h.closeIn B.pos B.rob hN hw hu hv hlt (s := []) (by simp)
      (by simp [cells]) (List.isChain_pair.mpr e)
  intro z i j hi hj hlt
  obtain ⟨u,hu,rfl⟩ := hi
  obtain ⟨v,hv,rfl⟩ := hj
  have hne : u ≠ v := by rintro rfl; omega
  obtain ⟨s,hs,hq,hc⟩ := B.toCore.ear h.2.1 hu hv hne
  have hl := Set.ncard_le_ncard hq
  have hh := Set.ncard_sdiff_add_ncard_of_subset h.2.1
  rw [cells_count h.1.nd] at hh
  rw [cells_count hs] at hl
  have h' := h.closeIn B.pos B.rob hN hw hu.1 hv.1 hlt hs hq hc
  unfold Close at h' ⊢
  unfold defect
  omega

lemma Situation.linear (B : Situation G X D n k) (h : Tight G X k l)
    (hN : 10*k+2 ≤ X.ncard) (hl : margin (defect D k) ≤ l.length) :
    ∃ r : List V, Linear G r (defect D k) ∧ l.length = r.length := by
  obtain ⟨t,ht,hclean⟩ := clean_start B.graph (B.spaced h hN) hl
  let p := l.take t
  let q := l.drop t
  have he : p ++ q = l := List.take_append_drop _ _
  have hb : Belt G (p ++ q) := he.symm ▸ h.1
  have hs : cells (q ++ p) = cells l := by
    rw [← he]
    ext
    simp [cells,or_comm]
  have hp : p.length = t := by simp [p,Nat.min_eq_left (by omega : t ≤ l.length)]
  have hq : q.length = l.length-t := List.length_drop
  have hlen : l.length = (q ++ p).length := by rw [List.length_append,hp,hq]; omega
  have h' := B.spaced (h.same hb.turn hs) hN
  refine ⟨_,⟨h',?_⟩,hlen⟩
  intro z i j hi hj
  by_cases hij : i < j
  · have hw' := h'.ports z i j hi hj hij
    unfold Close at hw'
    rcases hw' with hj'|hwrap
    · exact hj'
    have hj' := hj.lt
    have hi' : i ≤ defect D k := by omega
    obtain ⟨u,hu,hui⟩ := hi
    have huq : u ∈ q := by
      by_contra! hnot
      rw [List.idxOf_append_of_notMem hnot] at hui
      omega
    rw [List.idxOf_append_of_mem huq] at hui
    have hup : u ∉ p := fun hmem =>
      (List.nodup_append.mp hb.nd).2.2 _ hmem _ huq rfl
    have hui' : l.idxOf u = t+i := by
      rw [← he,List.idxOf_append_of_notMem hup,hui,hp]
    have hu' : Sees G (cells l) z u := hs ▸ hu
    exact (hclean z (t+i) ⟨u,hu',hui'⟩ (by omega) (by omega)).elim
  omega

end CoreShape

section CoreResult
variable {N D k : ℕ} {G : SimpleGraph (Fin N)} {X : Set (Fin N)}

def baseSize (D k : ℕ) := 2*D+3 + pad D k + 10*k+2 + 3*k + margin (defect D k)

def enough (D k : ℕ) := budget D k + baseSize D k * D + 1

lemma coreFinite (B : Core G X D) (hk : 0 < k) (hN : enough D k ≤ N)
    (hn : n+2 ≤ N) (hh : N ≤ n+D) (hg : G.Connected) (hp : (puzzle G n).Connected)
    (hs : Slow G n k) : Assembled G (defect D k + cap (defect D k)) := by
  have hsize : baseSize D k ≤ X.ncard := by
    by_contra! h
    have ht := B.whole.trans (Nat.mul_le_mul_right D h.le)
    rw [Fintype.card_fin] at ht
    unfold enough at hN
    omega
  unfold enough at hN
  unfold baseSize at hsize
  let Q : Situation G X D n k :=
    ⟨B,by omega,by simpa using hn,by simpa using hh,hp,hg,hk,hs,by rw [Fintype.card_fin]; omega⟩
  obtain ⟨l,hl⟩ := Q.tight
  have hm := hl.2.2.1
  obtain ⟨s,h,he⟩ := Q.linear hl (by omega) (by omega)
  exact assemble hg h (by omega)

end CoreResult

-- An exposure order has a single top position. Every chosen position below the top can
-- advance strictly, and all moved positions except the top advance. This property survives
-- inserting a child order below its gate.
section Rotor
variable {U W A : Set V} {p q y z x : V} {i j : V → ℕ}

structure Rising (U : Set V) (p z : V) (i : V → ℕ) (σ : Perm V) : Prop where
  fix : FixOff U σ
  progress : z ≠ p → σ z ≠ z
  up : ∀ t ∈ U, t ≠ p → σ t ≠ t → i t < i (σ t)

def Turn (G : SimpleGraph V) (H U : Set V) (p z : V) (i : V → ℕ) (d : ℕ) :=
  ∃ σ, Loop G H σ d ∧ Rising U p z i σ

lemma Turn.top : Turn G H U p p i d :=
  ⟨1,Plays.one.weaken (Nat.zero_le _),fun _ _ => rfl,fun hn => (hn rfl).elim,
    fun _ _ _ hn => (hn rfl).elim⟩

lemma Turn.weaken (h : Turn G H U p z i a) (hd : a ≤ b) : Turn G H U p z i b := by
  obtain ⟨σ,hσ,hs⟩ := h
  exact ⟨_,hσ.weaken hd,hs⟩

lemma Turn.back (h : Turn G K U p z i b) (hp : Plays G H K σ a)
    (fix : ∀ x ∈ U, σ x = x) : Turn G H U p z i (a+b+a) := by
  obtain ⟨τ,hτ,hs⟩ := h
  have he : σ⁻¹ * (τ * σ) = τ := by
    ext x
    by_cases hx : x ∈ U
    · rw [Perm.mul_apply,Perm.mul_apply,fix x hx]
      exact σ.injective (by simp [fix _ (hs.fix.mem hx)])
    have hx' : σ x ∉ U := fun hh => hx ((σ.injective (fix _ hh)) ▸ hh)
    simp [hs.fix _ hx',hs.fix _ hx]
  have ht := (hp.thenDo hτ).thenDo hp.inv
  rw [he] at ht
  exact ⟨τ,ht,hs⟩

structure Ranked (U : Set V) (p : V) (i : V → ℕ) : Prop where
  top : p ∈ U
  inj : Set.InjOn i U
  max : ∀ x ∈ U, i x ≤ i p

structure Rotor (G : SimpleGraph V) (H U : Set V) (p : V) (d : ℕ) where
  rank : V → ℕ
  order : Ranked U p rank
  turn : ∀ z ∈ U, Turn G H U p z rank d

structure Inlay (U W : Set V) (y : V) (i j r : V → ℕ) : Prop where
  old : ∀ x ∈ U, ∀ t ∈ U, i x < i t → r x < r t
  new : ∀ x ∈ W, ∀ t ∈ W, j x < j t → r x < r t
  below : ∀ x ∈ W, r x < r y
  above : ∀ x ∈ W, ∀ t ∈ U, i t < i y → r t < r x

lemma Ranked.lt (h : Ranked U p i) (hx : x ∈ U) (hne : x ≠ p) : i x < i p :=
  lt_of_le_of_ne (h.max _ hx) (fun he => hne (h.inj hx h.top he))

lemma Ranked.inlay [Fintype V] (h : Ranked U p i) (h' : Ranked W q j)
    (hy : y ∈ U) (hd : Disjoint U W) :
    ∃ r, Inlay U W y i j r ∧ Ranked (U ∪ W) p r := by
  classical
  let M := j q + 1
  let r := fun x => if x ∈ W then i y + j x else if i x < i y then i x else i x + M
  have old : ∀ x ∈ U, r x = if i x < i y then i x else i x+M :=
    fun _ hx => if_neg (Set.disjoint_left.mp hd hx)
  have child : ∀ x ∈ W, r x = i y + j x := fun _ hx => if_pos hx
  have hmix : ∀ x ∈ U, ∀ t ∈ W, r x ≠ r t := by
    intro x hx t ht
    rw [old _ hx,child _ ht]
    have := h'.max _ ht
    unfold M
    split <;> omega
  have he : Inlay U W y i j r := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx t ht hxt
      rw [old _ hx,old _ ht]
      split_ifs <;> omega
    · intro x hx t ht hxt
      rw [child _ hx,child _ ht]
      omega
    · intro x hx
      rw [child _ hx,old _ hy,if_neg (lt_irrefl _)]
      have := h'.max _ hx
      unfold M
      omega
    intro x hx t ht ht'
    rw [old _ ht,if_pos ht',child _ hx]
    omega
  refine ⟨r,he,Or.inl h.top,?_,?_⟩
  · intro x hx t ht eq
    rcases hx with hx|hx <;> rcases ht with ht|ht
    · apply h.inj hx ht
      rcases lt_trichotomy (i x) (i t) with hl|heq|hg
      · exact ((he.old _ hx _ ht hl).ne eq).elim
      · exact heq
      exact ((he.old _ ht _ hx hg).ne eq.symm).elim
    · exact (hmix _ hx _ ht eq).elim
    · exact (hmix _ ht _ hx eq.symm).elim
    apply h'.inj hx ht
    rw [child _ hx,child _ ht] at eq
    omega
  have mx : ∀ x ∈ U, r x ≤ r p := by
    intro x hx
    rcases eq_or_ne x p with rfl|hne
    · exact le_rfl
    exact (he.old _ hx _ h.top (h.lt hx hne)).le
  rintro x (hx|hx)
  · exact mx _ hx
  exact (he.below _ hx).le.trans (mx _ hy)

variable {r : V → ℕ}

lemma Turn.keep (h : Turn G H U p z i a) (hd : Disjoint U W) (he : Inlay U W y i j r) :
    Turn G H (U ∪ W) p z r a := by
  obtain ⟨σ,hσ,hs⟩ := h
  refine ⟨_,hσ,hs.fix.mono Set.subset_union_left,hs.progress,?_⟩
  rintro t (ht|ht) hn hm
  · exact he.old _ ht _ (hs.fix.mem ht) (hs.up _ ht hn hm)
  exact (hm (hs.fix _ (Set.disjoint_right.mp hd ht))).elim

lemma Turn.graft [DecidableEq V] (hy : y ∈ U) (hq : q ∈ W) (hz : z ∈ W)
    (_hp : p ∈ U) (hd : Disjoint U W) (he : Inlay U W y i j r)
    (h : Turn G H U p y i a) (h' : Turn G H W q z j b)
    (hs : Loop G H (swap y q) d) :
    Turn G H (U ∪ W) p z r (a+d+b) := by
  obtain ⟨σ,hσ,u⟩ := h
  obtain ⟨τ,hτ,v⟩ := h'
  let ρ := τ * (swap y q * σ)
  have ht : Loop G H ρ (a+d+b) := (hσ.thenDo hs).thenDo hτ
  have child : ∀ x ∈ W, ρ x = if x = q then y else τ x := by
    intro x hx
    have hx' := Set.disjoint_right.mp hd hx
    unfold ρ
    rw [Perm.mul_apply,Perm.mul_apply,u.fix _ hx']
    split
    · rename_i h
      rw [h,swap_apply_right,v.fix _ (Set.disjoint_left.mp hd hy)]
    · rename_i h
      rw [swap_apply_of_ne_of_ne (fun hh : x = y => hx' (hh.symm ▸ hy)) h]
  have moved : ρ z ≠ z := by
    rw [child _ hz]
    split
    · exact fun hh => Set.disjoint_left.mp hd hy (hh.symm ▸ hz)
    exact v.progress (by assumption)
  refine ⟨ρ,ht,?_,fun _ => moved,?_⟩
  · exact (v.fix.mono Set.subset_union_right).mul
      ((FixOff.swap (X := U ∪ W) (x := y) (y := q) (Or.inl hy) (Or.inr hq)).mul (u.fix.mono Set.subset_union_left))
  rintro t (ht|ht) htp hm
  · have hsu := u.fix.mem ht
    have hs' := Set.disjoint_left.mp hd hsu
    unfold ρ at hm ⊢
    rw [Perm.mul_apply,Perm.mul_apply] at hm ⊢
    by_cases hty : σ t = y
    · have hne : σ t ≠ t := by
        intro hh
        have hty' := hh.symm.trans hty
        subst t
        exact u.progress htp hty
      rw [hty,swap_apply_left]
      exact he.above _ (v.fix.mem hq) _ ht (hty ▸ u.up _ ht htp hne)
    rw [swap_apply_of_ne_of_ne hty (fun hh => hs' (hh.symm ▸ hq)),v.fix _ hs'] at hm ⊢
    exact he.old _ ht _ hsu (u.up _ ht htp hm)
  rw [child _ ht] at hm ⊢
  by_cases hq' : t = q
  · rw [if_pos hq']
    exact he.below _ ht
  rw [if_neg hq'] at hm ⊢
  exact he.new _ ht _ (v.fix.mem ht) (v.up _ ht hq' hm)

end Rotor

section Single
variable {S T U X : Set V} {x y z p q u v : V}

lemma Plays.agrees (p : Plays G H K σ a)
    (h : ∀ x ∉ H, σ x = τ x) (hm : ∀ x, τ x ∈ K ↔ x ∈ H) :
    Plays G H K τ a := by
  refine ⟨hm,?_⟩
  intro n f hf
  have he : act σ f = act τ f := by ext i; exact h _ (hf i)
  rw [← he]
  exact p.moves f hf

lemma Plays.add (p : Plays G H K σ a) (hf : ∀ x ∈ S, σ x = x) :
    Plays G (H ∪ S) (K ∪ S) σ a := by
  refine ⟨?_,fun f hf => p.moves _ (fun i hi => hf i (Or.inl hi))⟩
  intro x
  have h : σ x ∈ S ↔ x ∈ S := by
    constructor
    · intro hx
      rwa [← σ.injective (hf _ hx)]
    · intro hx
      rwa [hf x hx]
  simp only [Set.mem_union,p.mask,h]

lemma Join.shiftShort [Finite V] (h : Join G S x y) (hx : x ∈ H) (hy : y ∉ H) :
    ∃ σ, Plays G H (PMP.shift H x y) σ S.ncard ∧ FixOff S σ := by
  classical
  obtain ⟨hx',hy',h⟩ := h
  obtain ⟨w,hw⟩ := h.exists_isPath
  obtain ⟨σ,hσ,hf⟩ := shiftWalk w hx hy
  let _ := Fintype.ofFinite V
  have hc : w.length ≤ S.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact hw.length_lt.le
  exact ⟨σ,hσ.weaken hc,hf⟩

variable [DecidableEq V]

lemma tokenWalk [Finite V] (h : Join G S x y) (hx : x ∉ H) (hy : y ∈ H)
    (hs : ∀ z ∈ S, z ≠ x → z ∈ H) :
    Plays G H (shift H y x) (swap y x) S.ncard := by
  obtain ⟨σ,hσ,hf⟩ := h.symm.shiftShort hy hx
  have hne : y ≠ x := fun he => hx (he ▸ hy)
  apply hσ.agrees
  · intro t ht
    rcases eq_or_ne t x with rfl|htx
    · rw [swap_apply_right]
      have hu := hf.mem h.ends.1
      have huv : σ t ∉ shift H y t := fun h' => ht ((hσ.mask _).mp h')
      have ht' : σ t ≠ t := fun he => huv (Or.inl he)
      by_contra hn
      exact huv (Or.inr ⟨hs _ hu ht',hn⟩)
    have hto : t ∉ S := fun hh => ht (hs _ hh htx)
    rw [hf _ hto,swap_apply_of_ne_of_ne (fun h' : t = y => ht (h'.symm ▸ hy)) htx]
  intro t
  rcases eq_or_ne t y with rfl|ht
  · simp [shift,hy]
  rcases eq_or_ne t x with rfl|ht'
  · simp [shift,hne,hx]
  simp [swap_apply_of_ne_of_ne ht ht',shift,ht,ht']

lemma enter [Finite V] (h : Span G H) (e : G.Adj x u) (hu : u ∈ H) (hx : x ∉ H) (hy : y ∈ H) :
    Plays G H (shift H y x) (swap y x) (H.ncard+1) := by
  have hp : Join G (insert x H) x y :=
    (Join.edge e (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hu)).trans
      ((h _ hu _ hy).mono (Set.subset_insert _ _))
  rw [← Set.ncard_insert_of_notMem hx]
  exact tokenWalk hp hx hy (fun _ ht hn => ht.resolve_left hn)

lemma slideOne {l : List V} (h : (u :: (l ++ [x])).IsChain G.Adj) :
    Plays G {x} {u} (u :: (l ++ [x])).formPerm (l.length+1) := by
  induction l generalizing u with
  | nil =>
    have e : G.Adj u x := List.isChain_pair.mp h
    have ht := Plays.transfer (H := ∅) e.symm (by simp) (by simp)
    simpa [swap_comm x u] using ht
  | cons v l ih =>
    rw [List.cons_append, List.isChain_cons_cons] at h
    have ht : Plays G {v} {u} (swap u v) 1 := by
      simpa [swap_comm v u] using Plays.transfer (H := ∅) h.1.symm (by simp) (by simp)
    rw [List.cons_append,List.formPerm_cons_cons]
    exact (ih h.2).thenDo ht

lemma rollPath [Finite V] {l : List V} (h : Span G H) (hx : x ∈ H)
    (e : G.Adj u y) (hy : y ∈ H) (hc : (u::(l++[x])).IsChain G.Adj)
    (hn : (u::l).Nodup) (ho : ∀ z ∈ u::l, z ∉ H) :
    Loop G H (u::l).formPerm ((u::l).length + (H.ncard+1)) := by
  have hx' : x ∉ u::l := fun h' => ho x h' hx
  have hn' := List.nodup_cons.mpr ⟨hx',hn⟩
  have hs := slideOne hc
  have hp : (u :: (l ++ [x])).formPerm = swap x u * (u :: l).formPerm := by
    simpa only [List.rotate_cons_succ,List.rotate_zero,List.cons_append,
      List.formPerm_cons_cons] using List.formPerm_rotate_one _ hn'
  rw [hp] at hs
  have hf : ∀ t ∈ H \ {x}, (swap x u * (u::l).formPerm) t = t := by
    rintro t ⟨ht,ht'⟩
    have ht'' : t ∉ u::l := fun hh => ho t hh ht
    rw [Perm.mul_apply,List.formPerm_apply_of_notMem ht'',
      swap_apply_of_ne_of_ne ht' (fun hh => ht'' (by simp [hh]))]
  have ht := hs.add hf
  have he : ({x} : Set V) ∪ (H \ {x}) = H := by ext; simp; grind
  rw [he,Set.singleton_union] at ht
  have h' := ht.thenDo (enter h e hy (ho _ List.mem_cons_self) hx).inv
  rw [swap_inv,← mul_assoc,swap_mul_self,one_mul] at h'
  exact h'

end Single

section Climb
variable {U A S : Set V} {i : V → ℕ} {x y z t p q u v : V} {l : List V}

def Touch (G : SimpleGraph V) (H : Set V) (x : V) := ∃ y ∈ H, G.Adj x y

structure Climb (G : SimpleGraph V) (H U : Set V) (p : V) (i : V → ℕ) : Prop extends Ranked U p i where
  start : Touch G H p
  down : ∀ x ∈ U, Touch G H x ∨ ∃ y ∈ U, G.Adj x y ∧ i y < i x
  higher : ∀ x ∈ U, x ≠ p → ∃ y ∈ U, G.Adj x y ∧ i x < i y

lemma Climb.single (h : Touch G H p) : Climb G H {p} p (fun _ => 0) := by
  refine ⟨⟨rfl,Set.injOn_singleton _ _,fun _ _ => le_rfl⟩,h,?_,?_⟩
  · intro x hx
    obtain rfl : x = p := hx
    exact Or.inl h
  exact fun _ hx hne => (hne hx).elim

def Rise (G : SimpleGraph V) (i : V → ℕ) (x y : V) := G.Adj x y ∧ i x < i y

lemma Climb.path (h : Climb G H U p i) (hz : z ∈ U) :
    ∃ u l, Touch G H u ∧ z ∈ u::l ∧ cells (u::l) ⊆ U ∧
      (u::l).IsChain (Rise G i) ∧ (u::l).getLast? = some p := by
  have first : ∀ a ∈ U, ∃ l, cells l ⊆ U ∧ (a::l).IsChain (Rise G i) ∧
      (a::l).getLast? = some p := by
    intro a ha
    generalize hk : i p - i a = k
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      by_cases he : a = p
      · subst a
        exact ⟨[],by simp [cells],by simp,by simp⟩
      obtain ⟨b,hb,e,hi⟩ := h.higher _ ha he
      have hh := h.max _ hb
      obtain ⟨l,hl,hc,hp⟩ := ih (i p - i b) (by omega) b hb rfl
      refine ⟨b::l,?_,List.isChain_cons_cons.mpr ⟨⟨e,hi⟩,hc⟩,?_⟩
      · intro x hx
        exact (List.mem_cons.mp hx).elim (fun h => h.symm ▸ hb) (fun hh => hl hh)
      simpa using hp
  obtain ⟨s,hs,hs',hs''⟩ := first _ hz
  suffices ∀ a l, a ∈ U → cells l ⊆ U → z ∈ a::l →
      (a::l).IsChain (Rise G i) → (a::l).getLast? = some p →
      ∃ u l, Touch G H u ∧ z ∈ u::l ∧ cells (u::l) ⊆ U ∧
        (u::l).IsChain (Rise G i) ∧ (u::l).getLast? = some p from
    this _ _ hz hs List.mem_cons_self hs' hs''
  intro a
  generalize hk : i a = k
  induction k using Nat.strong_induction_on generalizing a with
  | h k ih =>
    intro l ha hl hz hc hp
    have ht : cells (a::l) ⊆ U := fun _ h' => (List.mem_cons.mp h').elim
      (fun h => h.symm ▸ ha) (fun hh => hl hh)
    rcases h.down _ ha with hb|⟨b,hb,e,hi⟩
    · exact ⟨a,l,hb,hz,ht,hc,hp⟩
    exact ih (i b) (by omega) b rfl _ hb ht (List.mem_cons_of_mem _ hz)
      (List.isChain_cons_cons.mpr ⟨⟨e.symm,hi⟩,hc⟩) (by simpa using hp)

lemma rising_nd (hc : l.IsChain (Rise G i)) : l.Nodup := by
  have h : l.Pairwise (fun x y => i x < i y) :=
    List.isChain_iff_pairwise.mp (hc.imp fun _ _ h => h.2)
  exact h.imp fun h he => (ne_of_lt h) (congrArg i he)

lemma rising_step [DecidableEq V] (hc : l.IsChain (Rise G i)) (hp : l.getLast? = some p)
    (hx : x ∈ l) (hx' : x ≠ p) : i x < i (l.formPerm x) := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  have hlt : j+1 < l.length := by
    by_contra! he
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    rw [List.getLast?_eq_some_getLast hne,List.getLast_eq_getElem] at hp
    exact hx' (by simpa [show j = l.length-1 by omega] using Option.some.inj hp)
  have hh := List.isChain_iff_getElem.mp hc j hlt
  rw [List.formPerm_apply_getElem _ (rising_nd hc)]
  simpa [Nat.mod_eq_of_lt hlt] using hh.2

noncomputable def plainCost (U H : Set V) := U.ncard + (H.ncard+1)

lemma Climb.turn [Finite V] (h : Climb G H U p i) (hh : Span G H)
    (ho : Disjoint U H) (hz : z ∈ U) : Turn G H U p z i (plainCost U H) := by
  classical
  obtain ⟨u,l,⟨y,hy,e⟩,hz',ht,hc,hp⟩ := h.path hz
  have hn := rising_nd hc
  obtain ⟨x,hx,e'⟩ := h.start
  have hchain : (u::(l++[x])).IsChain G.Adj := by
    rw [← List.cons_append,List.isChain_append]
    refine ⟨hc.imp (fun _ _ h => h.1),by simp,?_⟩
    intro a ha b hb
    obtain rfl : p = a := Option.some.inj (hp.symm.trans ha)
    obtain rfl : x = b := Option.some.inj hb
    exact e'
  have hrot := rollPath hh hx e hy hchain hn (fun _ h' => Set.disjoint_left.mp ho (ht h'))
  have hs := Set.ncard_le_ncard ht
  rw [cells_count hn] at hs
  refine ⟨_,hrot.weaken (Nat.add_le_add_right hs _),?_,?_,?_⟩
  · exact fun _ hn => List.formPerm_apply_of_notMem (fun h' => hn (ht h'))
  · exact fun h' he => (rising_step hc hp hz' h').ne (congrArg _ he.symm)
  intro t _ hn he
  by_cases ht : t ∈ u::l
  · exact rising_step hc hp ht hn
  exact (he (List.formPerm_apply_of_notMem ht)).elim

end Climb

section Grow
variable {H U W T : Set V} {u v z p q x y t : V} {i : V → ℕ} {l : List V}

lemma endsInside [DecidableEq V] (hc : (x::(l++[y])).IsChain G.Adj)
    (hn : l.Nodup) (hz : z ∈ l) :
    (G.Adj z x ∨ ∃ u ∈ l, G.Adj z u ∧ l.idxOf u < l.idxOf z) ∧
    (G.Adj z y ∨ ∃ v ∈ l, G.Adj z v ∧ l.idxOf z < l.idxOf v) := by
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hz
  have hl := first_idx hn
  rw [List.append_assoc,List.cons_append] at hc
  obtain ⟨ha,hb⟩ := List.isChain_cons_split.mp hc
  constructor
  · cases a using List.reverseRecOn with
    | nil => exact Or.inl (List.isChain_pair.mp ha).symm
    | append_singleton a u =>
      rw [List.append_assoc,List.singleton_append] at ha
      have hu := (List.isChain_cons_split.mp ha).2
      refine Or.inr ⟨u,List.mem_append_left _ List.mem_concat_self,(List.isChain_pair.mp hu).symm,?_⟩
      rw [hl]
      have hu' : (a ++ [u] ++ z::b).idxOf u = a.length := by
        rw [List.append_assoc,List.singleton_append] at hn ⊢
        exact first_idx hn
      rw [hu']
      simp
  cases b with
  | nil => exact Or.inl (List.isChain_pair.mp hb)
  | cons v b =>
    have hv := (List.isChain_cons_cons.mp hb).1
    refine Or.inr ⟨v,List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),hv,?_⟩
    rw [hl]
    have ht := (indices (p := a) (q := []) (r := b) (u := z) (v := v) hn).2
    simp at ht
    omega

lemma Climb.insertPath [Fintype V] (h : Climb G H T p i) (hy : y ∈ T)
    (hx : x ∈ H ∨ x ∈ T ∧ i x < i y)
    (hc : (x::(l++[y])).IsChain G.Adj) (hn : l.Nodup) (hne : l ≠ [])
    (hd : Disjoint T (cells l)) :
    ∃ r, Climb G H (T ∪ cells l) p r := by
  classical
  have hj : Ranked (cells l) (l.getLast hne) l.idxOf := by
    refine ⟨List.getLast_mem _,?_,?_⟩
    · intro a ha b hb he
      have hs := List.idxOf_lt_length_of_mem (show a ∈ l from ha)
      have ht := List.idxOf_lt_length_of_mem (show b ∈ l from hb)
      have h' : l[l.idxOf a] = l[l.idxOf b] := by simp only [he]
      rwa [List.getElem_idxOf,List.getElem_idxOf] at h'
    intro t ht
    have hh := List.idxOf_lt_length_of_mem (show t ∈ l from ht)
    rw [List.getLast_eq_getElem,hn.idxOf_getElem]
    omega
  obtain ⟨r,hr,hr'⟩ := h.toRanked.inlay hj hy hd
  refine ⟨r,hr',h.start,?_,?_⟩
  · rintro a (ha|ha)
    · rcases h.down _ ha with ht|⟨b,hb,e,hi⟩
      · exact Or.inl ht
      exact Or.inr ⟨_,Or.inl hb,e,hr.old _ hb _ ha hi⟩
    rcases (endsInside hc hn ha).1 with ht|⟨b,hb,e,hi⟩
    · rcases hx with hx|⟨hx,hi⟩
      · exact Or.inl ⟨_,hx,ht⟩
      exact Or.inr ⟨_,Or.inl hx,ht,hr.above _ ha _ hx hi⟩
    exact Or.inr ⟨b,Or.inr hb,e,hr.new _ hb _ ha hi⟩
  rintro a (ha|ha) hap
  · obtain ⟨b,hb,e,hi⟩ := h.higher _ ha hap
    exact ⟨_,Or.inl hb,e,hr.old _ ha _ hb hi⟩
  rcases (endsInside hc hn ha).2 with ht|⟨b,hb,e,hi⟩
  · exact ⟨_,Or.inl hy,ht,hr.below _ ha⟩
  exact ⟨b,Or.inr hb,e,hr.new _ ha _ hb hi⟩

structure Body (G : SimpleGraph V) (H U T : Set V) (p : V) (i : V → ℕ) : Prop where
  sub : T ⊆ U
  ranked : Climb G H T p i
  max : ∀ S ⊆ U, ∀ j, Climb G H S p j → T.ncard ≥ S.ncard

lemma body_exists [Fintype V] (hp : p ∈ U) (ht : Touch G H p) :
    ∃ T i, Body G H U T p i := by
  classical
  let options := (Finset.univ : Finset (Set V)).filter
    (fun S => S ⊆ U ∧ ∃ i, Climb G H S p i)
  have ho : {p} ∈ options :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.singleton_subset_iff.mpr hp,_,Climb.single ht⟩
  obtain ⟨T,hT,hm⟩ := Finset.exists_max_image options Set.ncard ⟨_,ho⟩
  obtain ⟨hs,j,hj⟩ := (Finset.mem_filter.mp hT).2
  exact ⟨_,_,hs,hj,fun S hS k hk => hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS,k,hk⟩)⟩

lemma Body.attach [Fintype V] (B : Body G H U T p i)
    (hx : x ∈ T) (hy : y ∈ H ∨ y ∈ T) (hxy : x ≠ y) {a b : V}
    (e : G.Adj x a) (e' : G.Adj b y) (h : Join G (U \ T) a b) : False := by
  have cannot : ∀ x y, y ∈ T → (x ∈ H ∨ x ∈ T ∧ i x < i y) →
      ∀ a b, G.Adj x a → G.Adj b y → Join G (U \ T) a b → False := by
    intro x y hy hx a b e e' h
    obtain ⟨l,hn,hc,ha,hp⟩ := h.between e e'
    have hd : Disjoint T (cells l) := Set.disjoint_left.mpr (fun _ ht hl => (hc hl).2 ht)
    obtain ⟨r,hr⟩ := B.ranked.insertPath hy hx hp hn (List.ne_nil_of_mem ha) hd
    have hs : T ⊂ T ∪ cells l := ⟨Set.subset_union_left,
      fun hh => h.ends.1.2 (hh (Or.inr ha))⟩
    exact (not_le.mpr (Set.ncard_lt_ncard hs))
      (B.max _ (Set.union_subset B.sub (fun _ hh => (hc hh).1)) r hr)
  rcases hy with hy|hy
  · exact cannot y x hx (Or.inl hy) _ _ e'.symm e.symm h.symm
  rcases lt_or_gt_of_ne (show i x ≠ i y from fun he => hxy (B.ranked.inj hx hy he)) with hlt|hgt
  · exact cannot x y hy (Or.inr ⟨hx,hlt⟩) _ _ e e' h
  exact cannot y x hx (Or.inr ⟨hy,hgt⟩) _ _ e'.symm e.symm h.symm

end Grow

section Local
variable {X T S U : Set V} {x y z p q u v w t : V} [Fintype V]

lemma Span.shortPort {m : ℕ} (h : Span G X) (hH : H ⊆ X) (hK : K ⊆ X) (hc : H.ncard = K.ncard)
    (hm : (K \ H).ncard ≤ m) :
    ∃ σ, Plays G H K σ (m * X.ncard) ∧ FixOff X σ := by
  induction m generalizing H with
  | zero =>
    have he := ((Set.ncard_eq_zero (s := K \ H)).mp (Nat.eq_zero_of_le_zero hm))
    have hh := Set.eq_of_subset_of_ncard_le (Set.sdiff_eq_empty.mp he) hc.le
    subst H
    exact ⟨_,Plays.one.weaken (Nat.zero_le _),fun _ _ => rfl⟩
  | succ m ih =>
    by_cases he : H = K
    · subst H
      exact ⟨_,Plays.one.weaken (Nat.zero_le _),fun _ _ => rfl⟩
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp
      (show ¬ H ⊆ K from fun hs => he (Set.eq_of_subset_of_ncard_le hs hc.ge))
    obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp
      (show ¬ K ⊆ H from fun hs => he (Set.eq_of_subset_of_ncard_le hs hc.le).symm)
    obtain ⟨σ,hσ,hf⟩ := (h _ (hH hx) _ (hK hy)).shiftShort hx hy'
    have hdrop : (K \ shift H x y).ncard < (K \ H).ncard := by
      refine Set.ncard_lt_ncard ?_
      constructor
      · rintro z ⟨hz,hz'⟩
        exact ⟨hz,fun hu => hz' (Or.inr ⟨hu,fun e => hx' (e ▸ hz)⟩)⟩
      · exact fun hh => (hh (show y ∈ K \ H from ⟨hy,hy'⟩)).2 (Or.inl rfl)
    obtain ⟨τ,hτ,hg⟩ := ih (shift_sub hH (hK hy)) (hσ.count.trans hc) (by omega)
    rw [Nat.succ_mul, Nat.add_comm]
    exact ⟨_,hσ.thenDo hτ,hg.mul hf⟩

lemma Span.shortMasks (h : Span G X) (hH : H ⊆ X) (hK : K ⊆ X) (hc : H.ncard = K.ncard) :
    ∃ σ, Plays G H K σ (H.ncard * X.ncard) ∧ FixOff X σ := by
  exact Span.shortPort h hH hK hc ((Set.ncard_le_ncard Set.sdiff_subset).trans hc.ge)

lemma Span.plant (h : Span G X) (hH : H ⊆ X) (ht : T ⊆ X) (hs : T.ncard ≤ H.ncard) :
    ∃ K σ, T ⊆ K ∧ K ⊆ X ∧ Plays G H K σ (H.ncard*X.ncard) ∧ FixOff X σ := by
  obtain ⟨K,h₁,h₂,h₃⟩ := Set.exists_subsuperset_card_eq ht hs (Set.ncard_le_ncard hH)
  obtain ⟨σ,hσ,hf⟩ := Span.shortMasks h hH h₂ h₃.symm
  exact ⟨K,σ,h₁,h₂,hσ,hf⟩

lemma Span.plantTwo (h : Span G X) (hH : H ⊆ X) (hx : x ∈ X) (hy : y ∈ X)
    (hs : 2 ≤ H.ncard) :
    ∃ K σ, x ∈ K ∧ y ∈ K ∧ K ⊆ X ∧ Plays G H K σ (2 * X.ncard) ∧ FixOff X σ := by
  classical
  have help : ∀ H : Set V, H ⊆ X → 2 ≤ H.ncard → ∀ x ∈ X, ∀ t,
      ∃ K σ, x ∈ K ∧ K ⊆ X ∧ (t ∈ H → t ∈ K) ∧ Plays G H K σ X.ncard ∧ FixOff X σ := by
    intro H hH hs x hx t
    by_cases ht : x ∈ H
    · exact ⟨H,1,ht,hH,id,Plays.one.weaken (Nat.zero_le _),fun _ _ => rfl⟩
    obtain ⟨z,hz,hzt⟩ := Set.exists_ne_of_one_lt_ncard hs t
    obtain ⟨σ,hσ,hf⟩ := (h _ (hH hz) _ hx).shiftShort hz ht
    exact ⟨_,_,Or.inl rfl,shift_sub hH hx,fun hh => Or.inr ⟨hh,hzt.symm⟩,hσ,hf⟩
  obtain ⟨K,σ,hxK,hK,_,hσ,hf⟩ := help H hH hs x hx x
  obtain ⟨L,τ,hyL,hL,hxL,hτ,hg⟩ := help K hK (by rw [hσ.count]; exact hs) y hy x
  rw [two_mul]
  exact ⟨_,_,hxL hxK,hyL,hL,hσ.thenDo hτ,hg.mul hf⟩

omit [Fintype V] in
lemma Span.addOne (h : Span G X) (e : G.Adj x y) (hy : y ∈ X) : Span G (insert x X) := by
  have hs : ∀ z ∈ insert x X, Join G (insert x X) z y := by
    rintro z (rfl|hz)
    · exact Join.edge e (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hy)
    exact (h _ hz _ hy).mono (Set.subset_insert _ _)
  exact fun _ hu _ hv => (hs _ hu).trans (hs _ hv).symm

lemma Span.connect [DecidableEq V] (h : Span G X) (hH : H ⊆ X) (hs : 2 ≤ H.ncard)
    (hx : x ∉ X) (hy : y ∉ X) (e : G.Adj x y) (hz : z ∈ X) (ht : t ∈ X)
    (ez : G.Adj x z) (et : G.Adj x t) (hne : z ≠ t) :
    Loop G H (swap x y) (2 * X.ncard + 8 + 2 * X.ncard) := by
  obtain ⟨K,σ,hzK,htK,hK,hσ,hf⟩ := Span.plantTwo h hH hz ht hs
  apply hσ.back
  rw [hf _ hx,hf _ hy]
  have hstep := Plays.shift ez.symm hzK (fun hh => hx (hK hh))
  have hyt : y ≠ t := fun he => hy (he.symm ▸ ht)
  have hyz : y ≠ z := fun he => hy (he.symm ▸ hz)
  have hy' : y ∉ shift K z x := fun hh => hy (hK ((hh.resolve_left e.ne.symm).1))
  have h₁ := Plays.exchangeAt ez e et hyz.symm hne hyt
  have h₂ := h₁.swapMore (K := shift K z x)
    (Set.insert_subset (Or.inl rfl) (Set.singleton_subset_iff.mpr (Or.inr ⟨htK,hne.symm⟩)))
    (by simp [shift,ez.ne.symm]) hy'
  have h₃ : Loop G (shift K z x) (swap (swap z x x) (swap z x y)) 6 := by
    rw [swap_apply_right,swap_apply_of_ne_of_ne hyz e.ne.symm]
    exact h₂
  exact hstep.back h₃

end Local

section Root
variable {H U W T : Set V} {u v z p q x y t : V} {i : V → ℕ}

structure Limb (G : SimpleGraph V) (H U : Set V) : Prop where
  dis : Disjoint U H
  span : Span G U
  out : ∀ x ∈ U, ∀ y ∉ U, G.Adj x y → y ∈ H

lemma Climb.join (h : Climb G H T p i) (hh : Span G H) (ht : t ∈ H) (hu : u ∈ T) :
    Join G (H ∪ T) u t := by
  generalize he : i u = m
  induction m using Nat.strong_induction_on generalizing u with
  | h m ih =>
    rcases h.down _ hu with ⟨v,hv,e⟩|⟨v,hv,e,hvu⟩
    · exact (Join.edge e (show u ∈ H ∪ T from Or.inr hu) (Or.inl hv)).trans
        ((hh _ hv _ ht).mono Set.subset_union_left)
    exact (Join.edge e (show u ∈ H ∪ T from Or.inr hu) (Or.inr hv)).trans
      (ih (i v) (by omega) hv rfl)

lemma Climb.span (h : Climb G H T p i) (hh : Span G H) : Span G (H ∪ T) := by
  obtain ⟨t,ht,_⟩ := h.start
  have aux : ∀ x ∈ H ∪ T, Join G (H ∪ T) x t := by
    rintro x (hx|hx)
    · exact (hh _ hx _ ht).mono Set.subset_union_left
    exact h.join hh ht hx
  exact fun _ hx _ hy => (aux _ hx).trans (aux _ hy).symm

lemma Climb.rob (h : Climb G H T p i) (hh : Span G H) (hy : y ∈ T) :
    Span G (H ∪ (T \ {y})) := by
  obtain ⟨t,ht,e⟩ := h.start
  let S := H ∪ (T \ {y})
  have base : ∀ x ∈ H, Join G S x t := fun _ hx => (hh _ hx _ ht).mono Set.subset_union_left
  have lower : ∀ x ∈ T, i x < i y → Join G S x t := by
    intro x hx
    generalize he : i x = m
    induction m using Nat.strong_induction_on generalizing x with
    | h m ih =>
      intro hl
      have hxS : x ∈ S := Or.inr ⟨hx,fun he' => (by omega : i x < i y).ne
        (congrArg i (show x = y from he'))⟩
      rcases h.down _ hx with ⟨z,hz,ez⟩|⟨z,hz,ez,hz'⟩
      · exact (Join.edge ez hxS (Or.inl hz)).trans (base _ hz)
      have hj := ih (i z) (by omega) z hz rfl (by omega)
      exact (Join.edge ez hxS hj.ends.1).trans hj
  have higher : ∀ x ∈ T, i y < i x → Join G S x t := by
    intro x hx
    generalize he : i p - i x = m
    induction m using Nat.strong_induction_on generalizing x with
    | h m ih =>
      intro hl
      have hxS : x ∈ S := Or.inr ⟨hx,fun he' => hl.ne
        (congrArg i (Eq.symm (show x = y from he')))⟩
      rcases eq_or_ne x p with rfl|hp
      · exact Join.edge e hxS (Or.inl ht)
      obtain ⟨z,hz,ez,hz'⟩ := h.higher _ hx hp
      have hmax := h.max _ hz
      have hj := ih (i p - i z) (by omega) z hz rfl (by omega)
      exact (Join.edge ez hxS hj.ends.1).trans hj
  have aux : ∀ x ∈ S, Join G S x t := by
    rintro x (hx|⟨hx,hxy⟩)
    · exact base _ hx
    rcases lt_or_gt_of_ne (show i x ≠ i y from fun he => hxy (h.inj hx hy he)) with hl|hg
    · exact lower _ hx hl
    exact higher _ hx hg
  exact fun _ hx _ hz => (aux _ hx).trans (aux _ hz).symm

lemma Climb.arms [Fintype V] (h : Climb G H T p i) (hd : Disjoint T H) (hy : y ∈ T)
    (hh : ∃ z ∈ T, z ≠ y) :
    ∃ a ∈ H ∪ (T \ {y}), ∃ b ∈ H ∪ (T \ {y}), G.Adj y a ∧ G.Adj y b ∧ a ≠ b := by
  classical
  by_cases hpy : y = p
  · subst y
    obtain ⟨a,ha,ea⟩ := h.start
    obtain ⟨z,hz,hzp⟩ := hh
    obtain ⟨b,hb,hm⟩ := Finset.exists_max_image (T \ {p}).toFinset i
      ⟨z,Set.mem_toFinset.mpr ⟨hz,hzp⟩⟩
    have hb' := Set.mem_toFinset.mp hb
    obtain ⟨c,hc,e,hbc⟩ := h.higher _ hb'.1 hb'.2
    have hcp : c = p := by
      by_contra hn
      exact hbc.not_ge (hm _ (Set.mem_toFinset.mpr ⟨hc,hn⟩))
    subst c
    exact ⟨a,Or.inl ha,b,Or.inr hb',ea,e.symm,fun he =>
      Set.disjoint_left.mp hd hb'.1 (he ▸ ha)⟩
  obtain ⟨b,hb,e,hb'⟩ := h.higher _ hy hpy
  have hb'' : b ∈ T \ {y} := ⟨hb,e.ne.symm⟩
  rcases h.down _ hy with ⟨a,ha,ea⟩|⟨a,ha,ea,ha'⟩
  · exact ⟨_,Or.inl ha,_,Or.inr hb'',ea,e,fun he => Set.disjoint_left.mp hd hb (he ▸ ha)⟩
  exact ⟨_,Or.inr ⟨ha,ea.ne.symm⟩,_,Or.inr hb'',ea,e,fun he => (ha'.trans hb').ne (congrArg i he)⟩

lemma Body.gate [Fintype V] (B : Body G H U T p i) (L : Limb G H U) (hz : z ∈ U \ T) :
    ∃ y ∈ T, ∃ q ∈ Domain G (U \ T) z, G.Adj y q ∧
      ∀ a ∈ Domain G (U \ T) z, ∀ b ∉ Domain G (U \ T) z, G.Adj a b → b = y := by
  obtain ⟨q,hq,y,hy,hzq,e⟩ :=
    reach_boundary (L.span _ hz.1 _ (B.sub B.ranked.top)) hz.2 B.ranked.top
  refine ⟨y,hy.1,q,hzq,e.symm,?_⟩
  intro a ha b hb e'
  have hza : Join G (U \ T) z a := ha
  have hbt : b ∈ H ∨ b ∈ T := by
    by_cases hbu : b ∈ U
    · right
      by_contra ht
      exact hb (hza.trans (.edge e' hza.ends.2 ⟨hbu,ht⟩))
    exact Or.inl (L.out _ hza.ends.2.1 _ hbu e')
  by_contra hn
  exact B.attach hy.1 hbt (Ne.symm hn) e.symm e' (hzq.symm.trans hza)

end Root

-- A long line of separating vertices obstructs feasibility. Starting at level zero, a
-- marked label always has at least its current level in blanks strictly to its left.
section Level
variable {m : ℕ} {r : V → ℕ} {u v x y z : V} {B : Set V}

structure Levels (G : SimpleGraph V) (r : V → ℕ) (m : ℕ) : Prop where
  adj : ∀ a b, G.Adj a b → r a ≤ r b + 1
  unique : ∀ a b, 0 < r a → r a ≤ m → r a = r b → a = b

def leftSide (r : V → ℕ) (u : V) (B : Set V) := {z | z ∈ B ∧ r z < r u}

variable [Fintype V] [DecidableEq V]

lemma Levels.advance (h : Levels G r m) (he : G.Adj x y) (hx : x ∈ B) (hyB : y ∉ B)
    (hu : u ∉ B) (hm : B.ncard ≤ m) (hl : r u ≤ (leftSide r u B).ncard) :
    r (swap x y u) ≤ (leftSide r (swap x y u) (shift B x y)).ncard := by
  have hu' : r u ≤ m := hl.trans ((Set.ncard_le_ncard
    (show leftSide r u B ⊆ B from fun _ ht => ht.1)).trans hm)
  have hux : u ≠ x := fun hh => hu (hh.symm ▸ hx)
  have ex := h.adj _ _ he
  have ey := h.adj _ _ he.symm
  by_cases hy : u = y
  · subst y
    rw [swap_apply_right]
    rcases lt_trichotomy (r u) (r x) with ha|ha|ha
    · have ht : insert u (leftSide r u B) ⊆ leftSide r x (shift B x u) := by
        rintro t (rfl|⟨ht,hlt⟩)
        · exact ⟨Or.inl rfl,ha⟩
        exact ⟨Or.inr ⟨ht,fun h' => (hlt.trans ha).ne (congrArg r h')⟩,hlt.trans ha⟩
      have hh := Set.ncard_le_ncard ht
      rw [Set.ncard_insert_of_notMem (fun h => hu h.1)] at hh
      omega
    · by_cases h0 : 0 < r u
      · exact (hux (h.unique _ _ h0 hu' ha)).elim
      omega
    by_cases h0 : 0 < r x
    · have ht : leftSide r u B ⊆ insert x (leftSide r x (shift B x u)) := by
        rintro t ⟨ht,hlt⟩
        by_cases heq : r x = r t
        · exact Or.inl (h.unique _ _ h0 (by omega) heq).symm
        exact Or.inr ⟨Or.inr ⟨ht,fun h' => heq (congrArg r h'.symm)⟩,by omega⟩
      have hh := (Set.ncard_le_ncard ht).trans (Set.ncard_insert_le _ _)
      omega
    omega
  rw [swap_apply_of_ne_of_ne hux hy]
  refine hl.trans (Set.ncard_le_ncard_of_injOn (swap x y) ?_ (swap x y).injective.injOn)
  rintro t ⟨ht,hlt⟩
  rcases eq_or_ne t x with rfl|htx
  · rw [swap_apply_left]
    refine ⟨Or.inl rfl,?_⟩
    by_contra! hh
    exact hy (h.unique _ _ (by omega) hu' (by omega))
  have hty : t ≠ y := fun h' => hyB (h' ▸ ht)
  rw [swap_apply_of_ne_of_ne htx hty]
  exact ⟨Or.inr ⟨ht,htx⟩,hlt⟩

lemma Levels.impossible (h : Levels G r m) (hc : (puzzle G n).Connected)
    (hm : Fintype.card V ≤ m+n) (hn : 0 < n) (hu : r u = 0) (hv : m < r v) : False := by
  obtain ⟨f⟩ := hc.nonempty
  let i : Fin n := ⟨0,hn⟩
  let f₀ := act (swap (f i) u) f
  let P (f : Fin n ↪ V) := r (f i) ≤ (leftSide r (f i) (holes f)).ncard
  have h₀ : P f₀ := by simp [P,f₀,hu]
  have step : ∀ f g, (puzzle G n).Adj f g → P f → P g := by
    intro f g e hp
    obtain ⟨x,hx,y,hy,ex,he,he'⟩ := actualStep e
    unfold P
    rw [he',he,act_apply]
    exact h.advance ex hx hy (holes_clear f i) (by have := holes_count f; omega) hp
  let g := act (swap (f i) v) f
  have he := closedUnder _ hc P h₀ step g
  have hl := he.trans (Set.ncard_le_ncard (show leftSide r (g i) (holes g) ⊆ holes g from
    fun _ ht => ht.1))
  have hg : g i = v := by simp [g]
  rw [hg] at hl
  have hh := holes_count g
  omega

end Level

section Fork
variable [Fintype V] {x y z p q t a b c v w : V} {S T : Set V}

def Fork (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
    G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

def forkCost (m : ℕ) := 2*(m+2)+6+2*(m+2)

lemma Fork.swap [DecidableEq V] (h : Fork G (insert p (insert q H)))
    (hh : Span G H) (hp : p ∉ H) (hq : q ∉ H) (hpq : p ≠ q)
    (ep : Touch G H p) (eq : Touch G H q) :
    Loop G H (Equiv.swap p q) (forkCost H.ncard) := by
  let S := insert p (insert q H)
  obtain ⟨v,hv,a,ha,b,hb,c,hc,ea,eb,ec,hab,hac,hbc⟩ := h
  obtain ⟨x,hx,ex⟩ := ep
  obtain ⟨y,hy,ey⟩ := eq
  have hs : Span G S := Span.addOne (Span.addOne hh ey hy) ex (Set.mem_insert_of_mem _ hx)
  have hsub : H ⊆ S := fun _ ht => Or.inr (Or.inr ht)
  have hS : S.ncard = H.ncard + 2 := by
    unfold S
    rw [Set.ncard_insert_of_notMem (by simp [hp,hpq]),Set.ncard_insert_of_notMem hq]
  let K := S \ {a,b}
  have hK : K.ncard = H.ncard := by
    have ht := Set.ncard_sdiff_add_ncard_of_subset (show ({a,b} : Set V) ⊆ S from
      Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))
    rw [Set.ncard_pair hab,hS] at ht
    unfold K
    omega
  have hmiss : (K \ H).ncard ≤ 2 := by
    have ht := Set.ncard_sdiff_add_ncard_of_subset hsub
    have hh := Set.ncard_le_ncard (show K \ H ⊆ S \ H from fun _ h => ⟨h.1.1,h.2⟩)
    omega
  obtain ⟨σ,hσ,hf⟩ := Span.shortPort hs hsub Set.sdiff_subset hK.symm hmiss
  rw [hS] at hσ
  unfold forkCost
  apply hσ.back
  have pair : ∀ t ∈ S, t ∉ H → σ t = a ∨ σ t = b := by
    intro t ht h
    by_contra hh
    exact h ((hσ.mask t).mp ⟨hf.mem ht,hh⟩)
  have hs' := (Plays.exchangeAt ea eb ec hab hac hbc).swapMore (K := K)
    (Set.insert_subset ⟨hv,by simp [ea.ne,eb.ne]⟩ (Set.singleton_subset_iff.mpr
      ⟨hc,by simp [hac.symm,hbc.symm]⟩)) (by simp [K]) (by simp [K])
  have hne := σ.injective.ne hpq
  rcases pair p (Or.inl rfl) hp with he|he <;>
    rcases pair q (Or.inr (Or.inl rfl)) hq with he'|he' <;> rw [he,he'] at hne ⊢
  · exact (hne rfl).elim
  · exact hs'
  · rwa [swap_comm]
  · exact (hne rfl).elim

def localCost (m : ℕ) := 3*forkCost m

lemma joint [DecidableEq V] (hh : Span G H) (hH : 2 ≤ H.ncard) (hp : p ∉ H)
    (hq : q ∉ H) (ep : G.Adj p x) (eq : G.Adj q x) (hx : x ∈ H) :
    Loop G H (swap p q) (forkCost H.ncard) := by
  rcases eq_or_ne p q with rfl|hpq
  · rw [swap_self]
    exact Plays.one.weaken (Nat.zero_le _)
  obtain ⟨y,hy,hyx⟩ := Set.exists_ne_of_one_lt_ncard hH x
  obtain ⟨z,hz,ez⟩ := (hh _ hx _ hy).neighbor hyx.symm
  apply Fork.swap _ hh hp hq hpq ⟨_,hx,ep⟩ ⟨_,hx,eq⟩
  exact ⟨x,Or.inr (Or.inr hx),p,Or.inl rfl,q,Or.inr (Or.inl rfl),z,Or.inr (Or.inr hz),
    ep.symm,eq.symm,ez,hpq,fun he => hp (he.symm ▸ hz),fun he => hq (he.symm ▸ hz)⟩

lemma viaFork [DecidableEq V] (hh : Span G H)
    (hp : p ∉ H) (hq : q ∉ H) (ep : Touch G H p) (eq : Touch G H q)
    (hx : x ∈ H) (ha : a ∈ H) (hb : b ∈ H) (e : G.Adj x a) (f : G.Adj x b) (hab : a ≠ b)
    (g : G.Adj x t) (hta : t ≠ a) (htb : t ≠ b) :
    Loop G H (swap p q) (localCost H.ncard) := by
  rcases eq_or_ne p q with rfl|hpq
  · rw [swap_self]
    exact Plays.one.weaken (Nat.zero_le _)
  have fork : ∀ S : Set V, H ⊆ S → t ∈ S → Fork G S := fun _ hs ht =>
    ⟨_,hs hx,_,hs ha,_,hs hb,t,ht,e,f,g,hab,hta.symm,htb.symm⟩
  unfold localCost
  by_cases ht : t ∈ insert p (insert q H)
  · exact (Fork.swap (fork _ (fun _ h => Or.inr (Or.inr h)) ht) hh hp hq hpq ep eq).weaken (by omega)
  have ht' : t ∉ H := fun h => ht (Or.inr (Or.inr h))
  have get : ∀ z ∉ H, z ≠ t → Touch G H z → Loop G H (swap z t) (forkCost H.ncard) :=
    fun z hz hzt ez => Fork.swap (fork (insert z (insert t H))
      (fun _ h => Or.inr (Or.inr h)) (Or.inr (Or.inl rfl))) hh hz ht' hzt ez ⟨_,hx,g.symm⟩
  have hpt : p ≠ t := fun h => ht (Or.inl h.symm)
  have hqt : q ≠ t := fun h => ht (Or.inr (Or.inl h.symm))
  exact ((get p hp hpt ep).via (get q hq hqt eq) hpq hqt).weaken (by omega)

end Fork

section Line
variable {p q x y u v z : V} {l : List V} {X : Set V}

lemma Join.strand (p : Join G X x y) : ∃ l, Strand G X x y l := by
  classical
  obtain ⟨hx,hy,p⟩ := p
  obtain ⟨w,hw⟩ := p.exists_isPath
  let s := w.support.map Subtype.val
  have hc : s.IsChain G.Adj :=
    List.isChain_map_of_isChain (S := G.Adj) (Subtype.val : X → V) (fun _ _ e => e) w.isChain_adj_support
  have hf : s.head? = some x := by
    unfold s
    rw [List.head?_map,List.head?_eq_some_head w.support_ne_nil,Walk.head_support]; rfl
  have hl : s.getLast? = some y := by
    unfold s
    rw [List.getLast?_map,List.getLast?_eq_some_getLast w.support_ne_nil,Walk.getLast_support]; rfl
  refine ⟨s,hw.support_nodup.map Subtype.val_injective,hf,hl,hc,?_⟩
  intro t ht
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
  exact t.property

variable [DecidableEq V]

lemma idx_same (hu : u ∈ l) (hv : v ∈ l) (h : l.idxOf u = l.idxOf v) : u = v := by
  have h₁ := List.idxOf_lt_length_of_mem hu
  have h₂ := List.idxOf_lt_length_of_mem hv
  have h' : l[l.idxOf u] = l[l.idxOf v] := by simp only [h]
  rwa [List.getElem_idxOf,List.getElem_idxOf] at h'

lemma Strand.zero_last (s : Strand G X x y l) (hne : x ≠ y) :
    l.idxOf x = 0 ∧ l.idxOf y + 1 = l.length := by
  obtain ⟨r,rfl⟩ := s.middle hne
  have he := indices (p := []) (q := r) (r := []) (u := x) (v := y) s.nd
  simp at he ⊢
  omega

lemma Strand.prev (s : Strand G X x y l) (hne : x ≠ y) (hu : u ∈ l) (hux : u ≠ x) :
    ∃ a ∈ l, G.Adj u a ∧ l.idxOf a + 1 = l.idxOf u := by
  have h₀ := (s.zero_last hne).1
  have h₁ := List.idxOf_lt_length_of_mem hu
  have h₂ : l.idxOf u ≠ 0 := fun he => hux (idx_same hu s.start (he.trans h₀.symm))
  let j := l.idxOf u - 1
  have hj : j+1 = l.idxOf u := by unfold j; omega
  have hh := List.isChain_iff_getElem.mp s.chain j (by omega)
  have ht : j < l.length := by omega
  refine ⟨l[j],List.getElem_mem _,?_,by rw [s.nd.idxOf_getElem]; exact hj⟩
  have he : l[j+1] = u := by simp only [hj,List.getElem_idxOf]
  exact he ▸ hh.symm

lemma Strand.next (s : Strand G X x y l) (hne : x ≠ y) (hu : u ∈ l) (huy : u ≠ y) :
    ∃ a ∈ l, G.Adj u a ∧ l.idxOf u + 1 = l.idxOf a := by
  have h₀ := (s.zero_last hne).2
  have h₁ := List.idxOf_lt_length_of_mem hu
  have h₂ : l.idxOf u ≠ l.idxOf y := fun he => huy (idx_same hu s.finish he)
  have ht : l.idxOf u + 1 < l.length := by omega
  have hh := List.isChain_iff_getElem.mp s.chain (l.idxOf u) ht
  rw [List.getElem_idxOf] at hh
  exact ⟨_,List.getElem_mem _,hh,by rw [s.nd.idxOf_getElem]⟩

def Thin (G : SimpleGraph V) (H : Set V) :=
  ∀ x ∈ H, ∀ a ∈ H, ∀ b ∈ H, G.Adj x a → G.Adj x b → a ≠ b →
    ∀ t, G.Adj x t → t = a ∨ t = b

lemma Strand.line (s : Strand G H x y l) (hne : x ≠ y) (ht : Thin G H)
    (ex : Touch G Hᶜ x) (ey : Touch G Hᶜ y) (hu : u ∈ l) (e : G.Adj u v) :
    (v ∈ l ∧ l.idxOf u ≤ l.idxOf v+1 ∧ l.idxOf v ≤ l.idxOf u+1) ∨
    v ∉ H ∧ (u = x ∨ u = y) := by
  have leaf : ∀ x ∈ H, Touch G Hᶜ x → ∀ a ∈ H, G.Adj x a → G.Adj x v → v ≠ a → v ∉ H := by
    rintro t ht' ⟨p,hp,ep⟩ a ha ea ev hn hv
    rcases ht _ ht' _ hv _ ha ev ea hn _ ep with h|h
    · exact hp (h.symm ▸ hv)
    exact hp (h.symm ▸ ha)
  by_cases hux : u = x
  · subst u
    obtain ⟨a,ha,ea,hi⟩ := s.next hne hu hne
    rcases eq_or_ne v a with rfl|hv
    · exact Or.inl ⟨ha,by omega,by omega⟩
    exact Or.inr ⟨leaf _ (s.inside hu) ex _ (s.inside ha) ea e hv,Or.inl rfl⟩
  obtain ⟨a,ha,ea,hi⟩ := s.prev hne hu hux
  by_cases huy : u = y
  · subst u
    rcases eq_or_ne v a with rfl|hv
    · exact Or.inl ⟨ha,by omega,by omega⟩
    exact Or.inr ⟨leaf _ (s.inside hu) ey _ (s.inside ha) ea e hv,Or.inr rfl⟩
  obtain ⟨b,hb,eb,hj⟩ := s.next hne hu huy
  have hab : a ≠ b := by rintro rfl; omega
  rcases ht _ (s.inside hu) _ (s.inside ha) _ (s.inside hb) ea eb hab _ e with rfl|rfl
  · exact Or.inl ⟨ha,by omega,by omega⟩
  exact Or.inl ⟨hb,by omega,by omega⟩

variable [Fintype V]

lemma thin_bypass (hp : (puzzle G n).Connected) (hn : 0 < n)
    (hm : Fintype.card V ≤ H.ncard + n) (hh : Span G H) (ht : Thin G H)
    (hx : x ∈ H) (hy : y ∈ H) (ex : G.Adj p x) (ey : G.Adj q y)
    (ph : p ∉ H) (qh : q ∉ H) (hne : x ≠ y) :
    ∃ a, Sees G H a x ∧ Sees G H a y := by
  classical
  by_contra! hc
  obtain ⟨l,s⟩ := (hh _ hx _ hy).strand
  have step := fun u (hu : u ∈ l) v (e : G.Adj u v) =>
    s.line hne ht ⟨_,ph,ex.symm⟩ ⟨_,qh,ey.symm⟩ hu e
  have covers : H ⊆ cells l := fun z hz =>
    (hh _ hx _ hz).induct (P := fun u => u ∈ l) s.start
      (fun u _ v hv e hu => ((step u hu v e).resolve_right (fun h => h.1 hv)).1)
  have hl : l.length = H.ncard := by rw [← cells_count s.nd, Set.Subset.antisymm s.inside covers]
  let r := fun z => if z ∈ H then l.idxOf z+1 else if Sees G H z x then 0 else H.ncard+1
  have inside : ∀ z ∈ H, r z = l.idxOf z + 1 := fun _ h => if_pos h
  have low : ∀ z ∉ H, G.Adj z x → r z = 0 :=
    fun z hz ez => by simp [r,hz,Sees.direct hz hx ez]
  have high : ∀ z ∉ H, G.Adj z y → r z = H.ncard+1 := by
    intro z hz ez
    have h : ¬ Sees G H z x := fun h => hc z h (Sees.direct hz hy ez)
    simp [r,hz,h]
  obtain ⟨h₁,h₂⟩ := s.zero_last hne
  have edge : ∀ a ∈ H, ∀ b, G.Adj a b → r a ≤ r b + 1 ∧ r b ≤ r a + 1 := by
    intro a ha b e
    rw [inside _ ha]
    rcases step a (covers ha) b e with ⟨hb,hab,hba⟩|⟨hb,rfl|rfl⟩
    · rw [inside _ (s.inside hb)]
      omega
    · rw [low _ hb e.symm]
      omega
    rw [high _ hb e.symm]
    omega
  have lr : Levels G r H.ncard := by
    constructor
    · intro a b e
      by_cases ha : a ∈ H
      · exact (edge _ ha _ e).1
      by_cases hb : b ∈ H
      · exact (edge _ hb _ e.symm).2
      have h : Sees G H a x ↔ Sees G H b x :=
        ⟨fun h => h.along (Join.edge e.symm hb ha),fun h => h.along (Join.edge e ha hb)⟩
      simp [r,ha,hb,h]
    · intro a b hl' hh' he
      have pos : ∀ z, 0 < r z → r z ≤ H.ncard → z ∈ H := by
        intro z hz hz'
        by_contra ho
        simp only [r,if_neg ho] at hz hz'
        split at hz <;> split at hz' <;> first | contradiction | omega
      have ha := pos a hl' hh'
      have hb := pos b (by omega) (by omega)
      rw [inside _ ha,inside _ hb] at he
      exact idx_same (covers ha) (covers hb) (by omega)
  exact lr.impossible hp hm hn (low _ ph ex) (by rw [high _ qh ey]; omega : H.ncard < r q)

end Line

section Access
variable [Fintype V] [DecidableEq V] {x y p q t u v a b : V} {U T S : Set V}

def Prepared (G : SimpleGraph V) (n : ℕ) (H : Set V) : Prop :=
  Span G H ∧ 2 ≤ H.ncard ∧ H.ncard+n = Fintype.card V ∧
  (puzzle G n).Connected ∧ 0 < n

lemma local_or_bypass (P : Prepared G n H) (hp : p ∉ H) (hq : q ∉ H)
    (hx : x ∈ H) (hy : y ∈ H) (ep : G.Adj p x) (eq : G.Adj q y) :
    Loop G H (swap p q) (localCost H.ncard) ∨
    (∃ a, Sees G H a x ∧ Sees G H a y) := by
  rcases eq_or_ne x y with rfl|hne
  · exact Or.inl ((joint P.1 P.2.1 hp hq ep eq hx).weaken (by unfold localCost; omega))
  by_cases ht : Thin G H
  · exact Or.inr (thin_bypass P.2.2.2.1 P.2.2.2.2 P.2.2.1.ge P.1 ht hx hy ep eq hp hq hne)
  unfold Thin at ht
  push Not at ht
  obtain ⟨z,hz,a,ha,b,hb,e,f,hne,t,g,h₁,h₂⟩ := ht
  exact Or.inl (viaFork P.1 hp hq ⟨_,hx,ep⟩ ⟨_,hy,eq⟩ hz ha hb e f hne g h₁ h₂)

def acrossCost (m N : ℕ) := 2*(N+(m+1)) + 3*forkCost m

lemma sees_swap (P : Prepared G n H) (hp : p ∉ H) (hq : q ∉ H) (hx : x ∈ H) (hy : y ∈ H)
    (ep : G.Adj p x) (eq : G.Adj q y) (h : Sees G H p y) (hn : ¬ Join G Hᶜ p q) :
    Loop G H (swap p q) (2*(Fintype.card V+(H.ncard+1)) + forkCost H.ncard) := by
  obtain ⟨_,b,hb,eb⟩ := h
  let S := Domain G Hᶜ p
  have hs : Span G S := domainSpan
  obtain ⟨l,hl⟩ := (hs p (Join.self hp) b hb).strand
  cases l with
  | nil => simpa using hl.start
  | cons z l =>
    obtain rfl : z = p := Option.some.inj hl.first
    have hq' : q ∉ z::l := fun hh => hn (hl.inside hh)
    have hc : (z::(l++[y])).IsChain G.Adj := by
      rw [←List.cons_append,List.isChain_append]
      refine ⟨hl.chain,by simp,?_⟩
      intro a ha t ht
      obtain rfl : b = a := Option.some.inj (hl.last.symm.trans ha)
      obtain rfl : y = t := Option.some.inj ht
      exact eb
    have ho : ∀ t ∈ z::l, t ∉ H := fun t ht =>
      (show Join G Hᶜ z t from hl.inside ht).ends.2
    have hrot := rollPath P.1 hy ep hx hc hl.nd ho
    have hσ : (z::l).formPerm b = z := by
      have he : (z::l).getLast (by simp) = b := Option.some.inj
        ((List.getLast?_eq_some_getLast (by simp : z::l ≠ [])).symm.trans hl.last)
      rw [← he,List.formPerm_apply_getLast]
    have hswap := hrot.conj (joint P.1 P.2.1 hb.ends.2 hq eb eq hy)
    rw [hσ,List.formPerm_apply_of_notMem hq'] at hswap
    have ht := Set.ncard_le_ncard (Set.subset_univ (cells (z::l)))
    rw [cells_count hl.nd,Set.ncard_univ,Nat.card_eq_fintype_card] at ht
    exact hswap.weaken (by omega)

lemma across_swap (P : Prepared G n H) (hp : p ∉ H) (hq : q ∉ H)
    (ep : Touch G H p) (eq : Touch G H q) (hn : ¬ Join G Hᶜ p q) :
    Loop G H (swap p q) (acrossCost H.ncard (Fintype.card V)) := by
  obtain ⟨x,hx,ep⟩ := ep
  obtain ⟨y,hy,eq⟩ := eq
  unfold acrossCost
  rcases local_or_bypass P hp hq hx hy ep eq with h|⟨z,hx',hy'⟩
  · exact h.weaken (by unfold localCost; omega)
  by_cases hz : Join G Hᶜ q z
  · rw [swap_comm]
    exact (sees_swap P hq hp hy hx eq ep (hx'.along hz) (fun h' => hn h'.symm)).weaken (by omega)
  obtain ⟨_,a,ha,ea⟩ := hx'
  have haq : ¬ Join G Hᶜ a q := fun hh => hz (hh.symm.trans ha.symm)
  have h₁ := sees_swap P ha.ends.2 hq hx hy ea eq (hy'.along ha.symm) haq
  have h₂ := joint P.1 P.2.1 hp ha.ends.2 ep ea hx
  have hpq : p ≠ q := fun h => hn (h ▸ Join.self hp)
  have hqa : q ≠ a := fun h => haq (h ▸ Join.self hq)
  rw [swap_comm a q] at h₁
  exact (h₂.via h₁ hpq hqa).weaken (by omega)

end Access

section Seed
variable [Fintype V] {C U X T S : Set V} {p q x y u v t a b z : V} {m : ℕ} {i : V → ℕ}

lemma Span.seed (h : Span G X) (hx : x ∈ X) (hm : 0 < m) (hX : m ≤ X.ncard) :
    ∃ S ⊆ X, Span G S ∧ x ∈ S ∧ S.ncard = m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl|hm'
    · exact ⟨{x},Set.singleton_subset_iff.mpr hx,by
        intro u hu v hv
        obtain rfl : u = x := hu
        obtain rfl : v = u := hv
        exact .self rfl,rfl,Set.ncard_singleton _⟩
    obtain ⟨S,hS,hs,hxS,hc⟩ := ih (by omega) (by omega)
    have hn : ¬ X ⊆ S := fun hh => by have := Set.ncard_le_ncard hh; omega
    obtain ⟨a,ha,b,hb,hb',e⟩ := Span.grow h hS ⟨_,hxS⟩ hn
    exact ⟨_,Set.insert_subset hb hS,Span.addOne hs e.symm ha,Set.mem_insert_of_mem _ hxS,
      by rw [Set.ncard_insert_of_notMem hb',hc]⟩

lemma Body.alone (B : Body G H U T p i) (L : Limb G H U) (hs : ∀ z ∈ T, z = p)
    (hu : u ∈ U) (e : Touch G H u) : u = p := by
  by_contra hn
  obtain ⟨x,hx,ex⟩ := e
  obtain ⟨a,_,b,hb,hj,ea⟩ := reach_boundary (L.span _ hu _ (B.sub B.ranked.top))
    (show u ∉ T from fun hh => hn (hs _ hh)) B.ranked.top
  have hbx : b ≠ x := fun he => L.dis.le_bot ⟨hb.2,he.symm ▸ hx⟩
  exact B.attach hb.1 (Or.inl hx) hbx ea.symm ex hj.symm

lemma Span.shrink (h : Span G H) (hH : 2 ≤ H.ncard) (hp : p ∉ H) (he : Touch G H p) :
    ∃ a ∈ H, Span G (shift H a p) ∧ Touch G (shift H a p) a := by
  obtain ⟨x,hx,e⟩ := he
  have hs := Span.addOne h e hx
  obtain ⟨K,hK,hk,hpk,hc⟩ := Span.seed hs (Set.mem_insert p H)
    (show 0 < H.ncard by omega) (by rw [Set.ncard_insert_of_notMem hp]; omega)
  have ht : K.ncard < (insert p H).ncard := by rw [hc,Set.ncard_insert_of_notMem hp]; omega
  have hmiss : ¬ insert p H ⊆ K := fun hh => ht.not_ge (Set.ncard_le_ncard hh)
  obtain ⟨a,ha,b,hb,hb',e'⟩ := Span.grow hs hK ⟨_,hpk⟩ hmiss
  have hbp : b ≠ p := fun hh => hb' (hh.symm ▸ hpk)
  have eq : insert b K = insert p H := Set.eq_of_subset_of_ncard_le (Set.insert_subset hb hK)
    (by rw [Set.ncard_insert_of_notMem hb',Set.ncard_insert_of_notMem hp,hc])
  have heq : shift H b p = K := by
    ext z
    rw [shift_mem]
    constructor
    · rintro (rfl|⟨hz,hn⟩)
      · exact hpk
      have h' : z ∈ insert b K := by rw [eq]; exact Or.inr hz
      exact h'.resolve_left hn
    · intro hz
      rcases hK hz with h'|h'
      · exact Or.inl h'
      exact Or.inr ⟨h',fun hh => hb' (hh ▸ hz)⟩
  refine ⟨b,hb.resolve_left hbp,?_⟩
  rw [heq]
  exact ⟨hk,_,ha,e'.symm⟩

omit [Fintype V] in
lemma soleBarrier (L : Limb G H U) (h : ∀ u ∈ U, Touch G H u → u = p)
    (hu : p ∈ U) (_hx : x ∈ H) (h₀ : ∀ v ∈ H, G.Adj p v → v = x)
    (hpK : p ∈ K) (hxK : x ∈ K) (hy : y ∈ H)
    (he : Sees G K z p) (hf : Sees G K z y) : False := by
  obtain ⟨_,a,ha,ea⟩ := he
  obtain ⟨_,b,hb,eb⟩ := hf
  have haU : a ∈ U := by
    by_contra hn
    exact ha.ends.2 ((h₀ a (L.out _ hu _ hn ea.symm) ea.symm).symm ▸ hxK)
  have out : ∀ t ∈ U, t ∉ K → ∀ v, G.Adj t v → v ∈ U := by
    intro t ht ht' v e
    by_contra hv
    have he := h t ht ⟨v,L.out _ ht _ hv e,e⟩
    exact ht' (he.symm ▸ hpK)
  have hbU : b ∈ U := (ha.symm.trans hb).induct (P := fun v => v ∈ U)
    haU (fun _ hh _ _ e ht => out _ ht hh _ e)
  exact hb.ends.2 ((h _ hbU ⟨y,hy,eb⟩).symm ▸ hpK)

end Seed

section Parent
variable [Fintype V] {U X T S W : Set V} {p q x y u v t a b z : V} {i : V → ℕ}

def joinCost (h m : ℕ) := 4*(h+m)+8 + (h+1+localCost h+(h+1))

lemma Body.swap [DecidableEq V] (B : Body G H U T p i) (L : Limb G H U) (P : Prepared G n H)
    (hy : y ∈ T) (hq : q ∈ U \ T) (eq : G.Adj y q) :
    Loop G H (Equiv.swap y q) (joinCost H.ncard T.ncard) := by
  have hd : Disjoint T H := L.dis.mono_left B.sub
  have hy' := Set.disjoint_left.mp hd hy
  have hq' := Set.disjoint_left.mp L.dis hq.1
  have good : ∀ a ∈ H ∪ (T \ {y}), ∀ b ∈ H ∪ (T \ {y}), G.Adj y a → G.Adj y b → a ≠ b →
      Loop G H (Equiv.swap y q) (joinCost H.ncard T.ncard) := by
    intro a ha b hb ea eb hne
    have h₁ : y ∉ H ∪ (T \ {y}) := by simp [hy']
    have h₂ : q ∉ H ∪ (T \ {y}) := fun h => h.elim hq' (fun hh => hq.2 hh.1)
    have hs := (Set.ncard_union_le H (T \ {y})).trans (Nat.add_le_add_left
      (Set.ncard_le_ncard (Set.sdiff_subset (s := T) (t := {y}))) _)
    exact (Span.connect (B.ranked.rob P.1 hy) Set.subset_union_left P.2.1
      h₁ h₂ eq ha hb ea eb hne).weaken (by unfold joinCost; omega)
  by_cases ht : ∃ t ∈ T, t ≠ y
  · obtain ⟨a,ha,b,hb,ea,eb,hab⟩ := B.ranked.arms hd hy ht
    exact good _ ha _ hb ea eb hab
  push Not at ht
  obtain rfl : p = y := ht _ B.ranked.top
  obtain ⟨x,hx,ex⟩ := B.ranked.start
  by_cases h₀ : ∀ v ∈ H, G.Adj p v → v = x
  · obtain ⟨a,ha,hA,⟨w,hw,ew⟩⟩ := Span.shrink P.1 P.2.1 hy' B.ranked.start
    let K := shift H a p
    have hstep := enter P.1 ex hx hy' ha
    have hk : K.ncard = H.ncard := hstep.count
    have pk : Prepared G n K :=
      ⟨hA,hk.symm ▸ P.2.1,by rw [hk]; exact P.2.2.1,P.2.2.2⟩
    have hpK : p ∈ K := Or.inl rfl
    have hxK : x ∈ K := by
      obtain ⟨z,hz,hzp⟩ := Set.exists_ne_of_one_lt_ncard pk.2.1 p
      obtain ⟨u,hu,eu⟩ := (hA p hpK z hz).neighbor hzp.symm
      have hu' := (hu.resolve_left eu.ne.symm).1
      exact h₀ u hu' eu ▸ hu
    have hqa : q ≠ a := fun h => hq' (h.symm ▸ ha)
    have haq : a ∉ K := by simp [K,shift,show a ≠ p from fun he => hy' (he ▸ ha)]
    have hqK : q ∉ K := fun hh => hq' ((hh.resolve_left eq.ne.symm).1)
    have hw' : w ≠ p := by
      intro h
      subst w
      have ha' := h₀ _ ha ew.symm
      exact haq (ha'.symm ▸ hxK)
    have hwH := (hw.resolve_left hw').1
    have hl := (local_or_bypass pk hqK haq hpK hw eq.symm ew).resolve_right (by
      rintro ⟨z,h₁,h₂⟩
      exact soleBarrier L (fun _ hu e => B.alone L ht hu e) (B.sub hy) hx h₀ hpK hxK hwH h₁ h₂)
    rw [hk,swap_comm q a] at hl
    have ht' : Loop G K (Equiv.swap (Equiv.swap a p p) (Equiv.swap a p q)) (localCost H.ncard) := by
      rw [swap_apply_right,swap_apply_of_ne_of_ne hqa eq.ne.symm]
      exact hl
    exact (hstep.back ht').weaken (by unfold joinCost; omega)
  push Not at h₀
  obtain ⟨v,hv,ev,hn⟩ := h₀
  exact good _ (Or.inl hv) _ (Or.inl hx) ev ex hn

end Parent

-- Induct on the component size. Enlarge the ranked body by inserting the order of each
-- component beyond a single gate. The per-turn bound is linear in the size for fixed blank
-- count.
section Tree
variable [Fintype V] {A U X T S W : Set V} {p q x y u v t a b z : V} {i j : V → ℕ}

omit [Fintype V] in
lemma domain_in (h : v ∈ Domain G X u) : v ∈ X := (show Join G X u v from h).ends.2

omit [Fintype V] in
lemma domain_same (h : v ∈ Domain G X u) : Domain G X v = Domain G X u := by
  have hh : Join G X u v := h
  ext t
  exact ⟨fun ht => hh.trans ht, fun ht => hh.symm.trans ht⟩

def expense (h m : ℕ) := m + (h+1) + joinCost h m + 2*(h*(h+m))

def tariff (h : ℕ) := expense h 1 + 5 + 2*h

lemma expense_le {h m : ℕ} (hm : 0 < m) : expense h m ≤ tariff h * m := by
  have hg : expense h 1 ≤ expense h 1 * m := Nat.le_mul_of_pos_right _ hm
  rw [tariff,add_mul,add_mul]
  have he : expense h m + (5+2*h) = expense h 1 + (5*m + 2*h*m) := by
    unfold expense joinCost
    ring
  omega

lemma graft_bound {h m a b c : ℕ} (hm : 0 < m) (hc : c ≤ h+m) (ha : m+b ≤ a) :
    m + (h+1) + joinCost h m + (h*c + tariff h * b + h*c) ≤ tariff h * a := by
  have hu := Nat.mul_le_mul_left h hc
  have h₁ := expense_le (h := h) hm
  have h₂ := Nat.mul_le_mul_left (tariff h) ha
  rw [Nat.mul_add] at h₂
  unfold expense at h₁
  omega

structure Built (G : SimpleGraph V) (H U T A : Set V) (p : V) (j : V → ℕ) : Prop where
  body : T ⊆ A
  sub : A ⊆ U
  closed : ∀ z ∈ A \ T, Domain G (U \ T) z ⊆ A
  ranked : Ranked A p j
  easy : ∀ z ∈ T, Turn G H A p z j (plainCost T H)
  all : ∀ z ∈ A, Turn G H A p z j (tariff H.ncard * U.ncard)

lemma Body.built (B : Body G H U T p i) (L : Limb G H U) (P : Prepared G n H) :
    Built G H U T T p i := by
  have ht := fun z (hz : z ∈ T) => B.ranked.turn P.1 (L.dis.mono_left B.sub) hz
  refine ⟨Set.Subset.rfl,B.sub,fun _ hz => (hz.2 hz.1).elim,B.ranked.toRanked,ht,?_⟩
  intro z hz
  have hm : 0 < T.ncard := (Set.ncard_pos (s := T)).mpr ⟨z,hz⟩
  have hb := (expense_le (h := H.ncard) hm).trans (Nat.mul_le_mul_left _ (Set.ncard_le_ncard B.sub))
  exact (ht _ hz).weaken (by unfold expense at hb; unfold plainCost; omega)

lemma Built.more (B : Body G H U T p i) (L : Limb G H U) (P : Prepared G n H)
    (R : Built G H U T A p j) (hz : z ∈ U) (hz' : z ∉ A)
    (ih : ∀ (K W : Set V) (q : V), W.ncard < U.ncard → Prepared G n K → Limb G K W →
      q ∈ W → Touch G K q → Nonempty (Rotor G K W q (tariff K.ncard * W.ncard))) :
    ∃ A' j', Built G H U T A' p j' ∧ A ⊂ A' := by
  classical
  have hzt : z ∈ U \ T := ⟨hz,fun h => hz' (R.body h)⟩
  let W := Domain G (U \ T) z
  obtain ⟨y,hy,q,hq,eq,ho⟩ := B.gate L hzt
  have hW : W ⊆ U \ T := fun _ hw => domain_in hw
  have hd : Disjoint A W := by
    apply Set.disjoint_left.mpr
    intro v hv hw
    exact hz' (R.closed _ ⟨hv,(hW hw).2⟩ (show Join G (U \ T) v z from
      (show Join G (U \ T) z v from hw).symm))
  have hdis : Disjoint T W := hd.mono_left R.body
  have hcount := Set.ncard_le_ncard (Set.union_subset B.sub (hW.trans Set.sdiff_subset))
  rw [Set.ncard_union_eq hdis] at hcount
  have hpos : 0 < T.ncard := (Set.ncard_pos (s := T)).mpr ⟨y,hy⟩
  let S := H ∪ T
  have hSW : Disjoint S W := Disjoint.union_left (L.dis.symm.mono_right
    (hW.trans Set.sdiff_subset)) hdis
  have hspan := B.ranked.span P.1
  have hs : H ⊆ S := Set.subset_union_left
  obtain ⟨K,hK,hspan',hyK,hcard⟩ := Span.seed hspan (show y ∈ S from Or.inr hy)
    (show 0 < H.ncard from lt_of_lt_of_le (by decide : 0 < 2) P.2.1) (Set.ncard_le_ncard hs)
  have hh : Prepared G n K := ⟨hspan',by rw [hcard]; exact P.2.1,
    by rw [hcard]; exact P.2.2.1,P.2.2.2⟩
  have hlimb : Limb G K W := ⟨(hSW.mono_left hK).symm,domainSpan,fun a ha b hb e =>
    (ho a ha b hb e).symm ▸ hyK⟩
  obtain ⟨C⟩ := ih K W q (by omega) hh hlimb hq ⟨_,hyK,eq.symm⟩
  obtain ⟨r,he,hr⟩ := R.ranked.inlay C.order (R.body hy) hd
  obtain ⟨σ,hσ,hf⟩ := Span.shortMasks hspan hs hK hcard.symm
  have fix : ∀ t ∈ W, σ t = t := fun _ ht => hf _ (Set.disjoint_right.mp hSW ht)
  have swap := B.swap L P hy (hW hq) eq
  have hzW : z ∈ W := Join.self hzt
  refine ⟨A ∪ W,r,⟨R.body.trans Set.subset_union_left,Set.union_subset R.sub
    (hW.trans Set.sdiff_subset),?_,hr,?_,?_⟩,
    Set.subset_union_left,fun hh => hz' (hh (Or.inr hzW))⟩
  · rintro v ⟨hv,ht⟩
    rcases hv with hv|hv
    · exact (R.closed _ ⟨hv,ht⟩).trans Set.subset_union_left
    rw [domain_same (show v ∈ Domain G (U \ T) z from hv)]
    exact Set.subset_union_right
  · exact fun _ ht => (R.easy _ ht).keep hd he
  rintro t (ht|ht)
  · exact (R.all _ ht).keep hd he
  have t' := (C.turn _ ht).back hσ fix
  have hh' := Turn.graft (R.body hy) hq ht R.ranked.top hd he (R.easy _ hy) t' swap
  apply hh'.weaken
  rw [hcard]
  exact graft_bound hpos (Set.ncard_union_le _ _) hcount

lemma rotor_exists (P : Prepared G n H) (L : Limb G H U) (hp : p ∈ U) (he : Touch G H p) :
    Nonempty (Rotor G H U p (tariff H.ncard * U.ncard)) := by
  classical
  generalize hsize : U.ncard = m
  induction m using Nat.strong_induction_on generalizing U H p with
  | h m ih =>
    obtain ⟨T,i,B⟩ := body_exists hp he
    let options := (Finset.univ : Finset (Set V)).filter
      (fun A => ∃ j, Built G H U T A p j)
    have ht : T ∈ options := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,B.built L P⟩
    obtain ⟨A,hA,hm⟩ := Finset.exists_max_image options Set.ncard ⟨_,ht⟩
    obtain ⟨j,R⟩ := (Finset.mem_filter.mp hA).2
    have ha : A = U := by
      apply Set.Subset.antisymm R.sub
      intro z hz
      by_contra hn
      obtain ⟨A',j',R',hh⟩ := R.more B L P hz hn (by
        intro K W q hc P' L' hq he'
        exact ih W.ncard (by omega) P' L' hq he' rfl)
      exact (Set.ncard_lt_ncard hh).not_ge (hm _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,j',R'⟩))
    subst A
    rw [← hsize]
    exact ⟨j,R.ranked,R.all⟩

end Tree

section Forest
variable {U A W : Set V} {p q x y z : V}

def ClosedSide (G : SimpleGraph V) (H A : Set V) : Prop :=
  A ⊆ Hᶜ ∧ ∀ x ∈ A, ∀ y ∉ H, G.Adj x y → y ∈ A

lemma ClosedSide.along (h : ClosedSide G H A) (hx : x ∈ A) (hj : Join G Hᶜ x y) : y ∈ A :=
  hj.induct (P := fun t => t ∈ A) hx (fun _ _ _ hv e hu => h.2 _ hu _ hv e)

lemma ClosedSide.union (h : ClosedSide G H A) (h' : ClosedSide G H W) :
    ClosedSide G H (A ∪ W) :=
  ⟨Set.union_subset h.1 h'.1,fun _ hx _ hy e => hx.imp (fun hx => h.2 _ hx _ hy e)
    (fun hx => h'.2 _ hx _ hy e)⟩

lemma ClosedSide.limb (h : ClosedSide G H A) (hx : x ∈ A) :
    Limb G H (Domain G Hᶜ x) ∧ Domain G Hᶜ x ⊆ A := by
  have sub : Domain G Hᶜ x ⊆ A := fun _ hu => h.along hx hu
  refine ⟨⟨Set.disjoint_left.mpr (fun _ hu => h.1 (sub hu)),domainSpan,?_⟩,sub⟩
  intro u hu v hv e
  by_contra hh
  have hj : Join G Hᶜ x u := hu
  exact hv (hj.trans (.edge e hj.ends.2 hh))

lemma Limb.closed (h : Limb G H A) : ClosedSide G H A :=
  ⟨fun _ hx => Set.disjoint_left.mp h.dis hx,fun _ hx _ hy e => by
    by_contra hh
    exact hy (h.out _ hx _ hh e)⟩

lemma ClosedSide.front (h : ClosedSide G H A) (hc : G.Connected) (he : H.Nonempty)
    (ha : A.Nonempty) : ∃ x ∈ A, Touch G H x := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨q,hq,x,p,e⟩ := sees_some hc he (h.1 ha)
  exact ⟨x,h.along ha p,_, hq,e⟩

variable [Fintype V]

omit [Fintype V] in
lemma Rotor.weaken (R : Rotor G H U p a) (hd : a ≤ b) :
    Nonempty (Rotor G H U p b) :=
  ⟨R.rank,R.order,fun _ hz => (R.turn _ hz).weaken hd⟩

lemma Rotor.merge [DecidableEq V] (R : Rotor G H U p a) (S : Rotor G H W q b)
    (hd : Disjoint U W) (hp : Loop G H (swap p q) d) (hc : d+b ≤ a) :
    Nonempty (Rotor G H (U ∪ W) p a) := by
  obtain ⟨i,hi,hr⟩ := R.order.inlay S.order R.order.top hd
  refine ⟨i,hr,?_⟩
  rintro z (hz|hz)
  · exact (R.turn _ hz).keep hd hi
  exact (Turn.graft R.order.top S.order.top hz R.order.top hd hi (Turn.top (d := 0))
    (S.turn _ hz) hp).weaken (by omega)

def phase (h N : ℕ) := acrossCost h N + tariff h*N

lemma forest (P : Prepared G n H) (hg : G.Connected) (h : ClosedSide G H A)
    (hp : p ∈ A) (he : Touch G H p) :
    Nonempty (Rotor G H A p (phase H.ncard (Fintype.card V))) := by
  classical
  let ok := fun U : Set V => U ⊆ A ∧ ClosedSide G H U ∧
    Nonempty (Rotor G H U p (phase H.ncard (Fintype.card V)))
  let F := (Finset.univ : Finset (Set V)).filter ok
  have bound : ∀ U : Set V, tariff H.ncard * U.ncard ≤ tariff H.ncard * Fintype.card V :=
    fun U => Nat.mul_le_mul_left _ (by simpa using Set.ncard_le_ncard (Set.subset_univ U))
  have hf : F.Nonempty := by
    obtain ⟨l,sub⟩ := h.limb hp
    obtain ⟨R⟩ := rotor_exists P l (Join.self (h.1 hp)) he
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub,l.closed,
      R.weaken ((bound _).trans (Nat.le_add_left _ _))⟩⟩
  obtain ⟨U,hu,hm⟩ := Finset.exists_max_image F Set.ncard hf
  obtain ⟨hU,hc,⟨R⟩⟩ := (Finset.mem_filter.mp hu).2
  have hA : A ⊆ U := by
    intro z hz
    by_contra hz'
    obtain ⟨l,sub⟩ := h.limb hz
    let W := Domain G Hᶜ z
    have hzw : z ∈ W := Join.self (h.1 hz)
    have hd : Disjoint U W := Set.disjoint_left.mpr (fun v hv h' =>
      hz' (hc.along hv (show Join G Hᶜ z v from h').symm))
    have hne := Set.nonempty_of_ncard_ne_zero (show H.ncard ≠ 0 by have := P.2.1; omega)
    obtain ⟨q,hq,eq⟩ := l.closed.front hg hne ⟨z,hzw⟩
    obtain ⟨S⟩ := rotor_exists P l hq eq
    have hs := across_swap P (h.1 hp) (h.1 (sub hq)) he eq (fun hh =>
      Set.disjoint_right.mp hd hq (hc.along R.order.top hh))
    have hnew := R.merge S hd hs (Nat.add_le_add_left (bound _) _)
    have hin : U ∪ W ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Set.union_subset hU sub,hc.union l.closed,hnew⟩
    exact (Set.ncard_lt_ncard (show U ⊂ U ∪ W from
      ⟨Set.subset_union_left,fun ht => hz' (ht (Or.inr hzw))⟩)).not_ge (hm _ hin)
  rw [Set.Subset.antisymm hA hU]
  exact ⟨R⟩

end Forest

-- Advance the lowest marked label that has not been served. The set of ranks above some
-- unserved label shrinks strictly. The entire exposure costs at most one turn per position.
section Exposure
open Finset
variable [Fintype V] {U W A : Set V} {p q x y z : V} {i : V → ℕ}
  {I : Type} {s t : Finset I} {u v : I → V} {k m : ℕ}

def cone (i : V → ℕ) (U : Set V) (s : Finset I) (u : I → V) :=
  {z | z ∈ U ∧ ∃ j ∈ s, i (u j) ≤ i z}

lemma Rotor.advance (R : Rotor G H U p a) (ht : t ⊆ s) (hne : t.Nonempty)
    (pu : ∀ j ∈ t, u j ∈ U) (ho : ∀ j ∈ t, u j ≠ p) :
    ∃ σ, Loop G H σ a ∧ FixOff U σ ∧
      (cone R.rank U t (σ ∘ u)).ncard < (cone R.rank U s u).ncard := by
  classical
  obtain ⟨j,hj,hmin⟩ := exists_min_image t (R.rank ∘ u) hne
  obtain ⟨σ,hσ,h⟩ := R.turn _ (pu _ hj)
  have strict : ∀ l ∈ t, R.rank (u j) < R.rank (σ (u l)) := by
    intro l hl
    have h₁ : R.rank (u j) ≤ R.rank (u l) := hmin _ hl
    by_cases eq : σ (u l) = u l
    · rw [eq]
      refine lt_of_le_of_ne h₁ ?_
      intro he
      have hjl := R.order.inj (pu _ hj) (pu _ hl) he
      exact h.progress (ho _ hj) (by rw [hjl,eq])
    exact h₁.trans_lt (h.up _ (pu _ hl) (ho _ hl) eq)
  refine ⟨_,hσ,h.fix,Set.ncard_lt_ncard ⟨?_,?_⟩⟩
  · rintro z ⟨hz,l,hl,hz'⟩
    exact ⟨hz,j,ht hj,(strict l hl).le.trans hz'⟩
  · intro hs
    obtain ⟨_,l,hl,hz⟩ := hs (show u j ∈ cone R.rank U s u from ⟨pu j hj,_,ht hj,le_rfl⟩)
    exact (strict _ hl).not_ge hz

variable [DecidableEq V]

lemma Rotor.expose (R : Rotor G H U p a) (hu : Set.InjOn u ↑s) (hv : Set.InjOn v ↑s)
    (he : Sep s u v) (pu : ∀ j ∈ s, u j ∈ U) (pv : ∀ j ∈ s, v j ∉ U)
    (hs : ∀ j ∈ s, Loop G H (swap p (v j)) b)
    (hm : (cone R.rank U s u).ncard ≤ m) :
    Offer G H s u v (2*m*a+s.card*b) := by
  classical
  induction m using Nat.strong_induction_on generalizing u v s with
  | h m ih =>
    let t := s.filter (fun j => u j = p)
    let r := s \ t
    have ht : t ⊆ s := filter_subset _ _
    have hr : r ⊆ s := sdiff_subset
    have ht' : Offer G H t u v (t.card*b) := by
      apply offer_each (hu.mono ht) (hv.mono ht) (he.sub ht)
      intro j hj
      rw [(mem_filter.mp hj).2]
      exact hs _ (ht hj)
    have heq : t ∪ r = s := union_sdiff_of_subset ht
    rcases r.eq_empty_or_nonempty with h|h
    · rw [h,union_empty] at heq
      rw [heq] at ht'
      exact ht'.weaken (Nat.le_add_left _ _)
    have hn : ∀ j ∈ r, u j ≠ p :=
      fun j hj he => (Finset.mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hr hj,he⟩)
    obtain ⟨σ,hσ,hf,hlt⟩ := R.advance hr h (fun _ hj => pu _ (hr hj)) hn
    have hlt' : (cone R.rank U r (σ ∘ u)).ncard < m := hlt.trans_le hm
    have ps : ∀ j ∈ r, Loop G H (swap p ((σ ∘ v) j)) b := by
      intro j hj
      rw [Function.comp_apply,hf _ (pv j (hr hj))]
      exact hs _ (hr hj)
    have pv' : ∀ j ∈ r, (σ ∘ v) j ∉ U := by
      intro j hj
      rw [Function.comp_apply,hf _ (pv j (hr hj))]
      exact pv _ (hr hj)
    have h' := ih (m-1) (by omega) (inj_post σ (hu.mono hr)) (inj_post σ (hv.mono hr))
      ((he.sub hr).post σ) (fun j hj => hf.mem (pu j (hr hj))) pv' ps (by omega)
    have hr' := h'.back (u := u) (v := v) hσ (fun _ _ => rfl) (fun _ _ => rfl)
    have hd : Disjoint t r := disjoint_sdiff
    have hc : t.card + r.card = s.card := by rw [← card_union_of_disjoint hd,heq]
    have all := ht'.union hr' hd (by rwa [heq]) (by rwa [heq]) (by rwa [heq])
    rw [heq] at all
    refine all.weaken ?_
    rw [← hc,show m = m-1+1 by omega]
    simp only [Nat.add_sub_cancel]
    exact le_of_eq (by ring)

lemma Rotor.sweep (R : Rotor G H U p a) (hu : Set.InjOn u ↑s) (hv : Set.InjOn v ↑s)
    (he : Sep s u v) (pu : ∀ j ∈ s, u j ∈ U) (pv : ∀ j ∈ s, v j ∉ U)
    (hs : ∀ j ∈ s, Loop G H (swap p (v j)) b) :
    Offer G H s u v (2*U.ncard*a+s.card*b) :=
  R.expose hu hv he pu pv hs (Set.ncard_le_ncard (fun _ hh => hh.1))

lemma Rotor.buffers (R : Rotor G H U p a) (k : ℕ) (hk : k ≤ U.ncard) :
    ∃ S ⊆ U, k ≤ S.ncard ∧ ∀ q ∈ S, ∃ σ, Loop G H σ (k*a) ∧ FixOff U σ ∧ σ p = q := by
  classical
  let S (m : ℕ) := {q | q ∈ U ∧ ∃ σ, Loop G H σ (m*a) ∧ FixOff U σ ∧ σ p = q}
  have h₀ : ∀ m, p ∈ S m := fun m => ⟨R.order.top,_,Plays.one.weaken (Nat.zero_le _),
    fun _ _ => rfl,rfl⟩
  have ha : ∀ m, S m ⊆ S (m+1) := by
    rintro m z ⟨hz,σ,hσ,hf,hp⟩
    exact ⟨hz,σ,hσ.weaken (Nat.mul_le_mul_right _ (Nat.le_succ _)),hf,hp⟩
  have hl : ∀ m, m ≤ U.ncard → m ≤ (S m).ncard := by
    intro m
    induction m with
    | zero => exact fun _ => Nat.zero_le _
    | succ m ih =>
      intro hm
      by_cases h : U ⊆ S m
      · exact hm.trans (Set.ncard_le_ncard (h.trans (ha m)))
      have hne : (U \ S m).Nonempty := Set.not_subset.mp h
      obtain ⟨x,hx,hmax⟩ := exists_max_image (U \ S m).toFinset R.rank (by obtain ⟨z,hz⟩ := hne; exact ⟨z,Set.mem_toFinset.mpr hz⟩)
      have hx' := Set.mem_toFinset.mp hx
      obtain ⟨σ,hσ,hp⟩ := R.turn _ hx'.1
      have hxp : x ≠ p := fun he => hx'.2 (he.symm ▸ h₀ m)
      have ht : σ x ∈ S m := by
        by_contra hn
        exact (hp.up _ hx'.1 hxp (hp.progress hxp)).not_ge
          (hmax _ (Set.mem_toFinset.mpr ⟨hp.fix.mem hx'.1,hn⟩))
      obtain ⟨_,τ,hτ,hf,hp'⟩ := ht
      have ht' : x ∈ S (m+1) := by
        rw [show S (m+1) = {q | q ∈ U ∧ ∃ σ, Loop G H σ (m*a+a) ∧ FixOff U σ ∧ σ p = q}
          by unfold S; rw [Nat.succ_mul]]
        exact ⟨hx'.1,_,hτ.thenDo hσ.inv,hp.fix.inv.mul hf,by simp [hp']⟩
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Set.ncard_lt_ncard (show S m ⊂ S (m+1) from ⟨ha m,fun hh => hx'.2 (hh ht')⟩)))
  exact ⟨S k,fun _ h => h.1,hl k hk,fun _ h => h.2⟩

end Exposure

section SpanCover
variable [Fintype V] [DecidableEq V] {U W S T : Set V} {p q x y : V} {k m : ℕ}

lemma Rotor.area (R : Rotor G H U p a) (hs : 3*k ≤ S.ncard)
    (hn : Disjoint U S) (h : ∀ x ∈ S, Loop G H (swap p x) b) :
    Flex G H U k (3*(2*U.ncard*a + k*b)) := by
  intro I s u v hk hu hv he pu pv
  obtain ⟨w,hw,pw,huw,hvw⟩ := spare (T := S) s u v (by omega)
  have h₁ := fun i hi => Set.disjoint_right.mp hn (pw i hi)
  have h₂ := fun i hi => h _ (pw i hi)
  have p₁ := R.sweep hu hw huw pu h₁ h₂
  have p₂ := R.sweep hv hw hvw pv h₁ h₂
  exact (p₁.via p₂ he hvw).weaken (by have := Nat.mul_le_mul_right b hk; omega)

def meetCost (k a b : ℕ) := 3*k*a + (3*k*a + b + 3*k*a) + 3*k*a

lemma Rotor.meet (R : Rotor G H U p a) (S : Rotor G H W q a) (hd : Disjoint U W)
    (hu : 3*k ≤ U.ncard) (hw : 3*k ≤ W.ncard)
    (hs : Loop G H (swap p q) b) :
    ∃ A ⊆ U, 3*k ≤ A.ncard ∧ ∃ B ⊆ W, 3*k ≤ B.ncard ∧
      (∀ x ∈ A, Loop G H (swap q x) (meetCost k a b)) ∧
      (∀ y ∈ B, Loop G H (swap p y) (meetCost k a b)) ∧
      (∀ x ∈ A, ∀ y ∈ B, Loop G H (swap x y) (meetCost k a b)) := by
  obtain ⟨A,hA,ha,fa⟩ := R.buffers _ hu
  obtain ⟨B,hB,hb,fb⟩ := S.buffers _ hw
  have get : ∀ x ∈ A, Loop G H (swap x q) (3*k*a + b + 3*k*a) := by
    intro x hx
    obtain ⟨σ,hσ,hf,he⟩ := fa _ hx
    have ht := hσ.conj hs
    rwa [he,hf _ (Set.disjoint_right.mp hd S.order.top)] at ht
  refine ⟨A,hA,ha,B,hB,hb,?_,?_,?_⟩
  · intro x hx
    rw [swap_comm]
    exact (get x hx).weaken (by unfold meetCost; omega)
  · intro y hy
    obtain ⟨σ,hσ,hf,he⟩ := fb _ hy
    have ht := hσ.conj hs
    rw [he,hf _ (Set.disjoint_left.mp hd R.order.top)] at ht
    exact ht.weaken (by unfold meetCost; omega)
  intro x hx y hy
  obtain ⟨σ,hσ,hf,he⟩ := fb _ hy
  have ht := hσ.conj (get x hx)
  rwa [he,hf _ (Set.disjoint_left.mp hd (hA hx))] at ht

def splitCost (N k a b : ℕ) := 2*k*meetCost k a b + 3*(2*N*a + k*meetCost k a b) +
  2*k*meetCost k a b

lemma Rotor.cover (R : Rotor G H U p a) (S : Rotor G H W q a) (hd : Disjoint U W)
    (hu : 3*k ≤ U.ncard) (hw : 3*k ≤ W.ncard)
    (hs : Loop G H (swap p q) b) (hh : Hᶜ ⊆ U ∪ W) (hk : 0 < k) :
    Nonempty (Cover G H Bool k (splitCost (Fintype.card V) k a b)) := by
  classical
  obtain ⟨A,hA,ha,B,hB,hb,hqa,hpb,hab⟩ := R.meet S hd hu hw hs
  let c := meetCost k a b
  let d := splitCost (Fintype.card V) k a b
  have hu' : U.ncard ≤ Fintype.card V := by simpa using Set.ncard_le_ncard (Set.subset_univ U)
  have hw' : W.ncard ≤ Fintype.card V := by simpa using Set.ncard_le_ncard (Set.subset_univ W)
  have f₁ : Flex G H U k d := by
    intro I s u v hk hu hv he pu pv
    have ht := R.area hb (hd.mono_right hB) hpb hk hu hv he pu pv
    exact ht.weaken (by unfold d splitCost; have := Nat.mul_le_mul_right a hu'; rw [Nat.mul_assoc 2 U.ncard,Nat.mul_assoc 2 (Fintype.card V)]; omega)
  have hn : Nearby G H (W ∪ A) W k c := by
    rintro x (hx|hx)
    · exact Or.inl hx
    right
    have hB' : B ⊆ {y | y ∈ W ∧ Loop G H (swap x y) c} := fun _ hy => ⟨hB hy,hab _ hx _ hy⟩
    exact lt_of_lt_of_le (by omega : 2*k < B.ncard) (Set.ncard_le_ncard hB')
  have f₂ : Flex G H (W ∪ A) k d := by
    intro I s u v hk hu hv he pu pv
    have ht := Flex.expand (S.area ha (hd.symm.mono_right hA) hqa) hn hk hu hv he pu pv
    exact ht.weaken (by unfold d splitCost c; have := Nat.mul_le_mul_right a hw'; rw [Nat.mul_assoc 2 W.ncard,Nat.mul_assoc 2 (Fintype.card V)]; omega)
  let zone := fun j : Bool => if j then U else W ∪ A
  have sub : ∀ j, A ⊆ zone j := by
    intro j
    cases j
    · exact Set.subset_union_right
    exact hA
  refine ⟨zone,fun z => decide (z ∈ U),?_,?_,fun i j =>
    ha.trans (Set.ncard_le_ncard (Set.subset_inter (sub i) (sub j)))⟩
  · intro z hz
    by_cases hu : z ∈ U
    · simp [zone,hu]
    simpa [zone,hu] using (show z ∈ W ∪ A from Or.inl ((hh hz).resolve_left hu))
  intro i
  cases i
  · exact f₂
  exact f₁

end SpanCover

section SplitBound
variable {D k m N R : ℕ} [Fintype V] {U W : Set V}

def ratio (D : ℕ) := 1 + 2*(D+2) + 3*forkCost D + tariff D

lemma phase_le (h : m ≤ D) (hn : 1 ≤ N) : phase m N ≤ ratio D * N := by
  have hm : m+1 ≤ (D+1)*N := le_trans (by omega : m+1 ≤ D+1)
    (Nat.le_mul_of_pos_right _ hn)
  have hf : forkCost m ≤ forkCost D * N := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ hn)
    unfold forkCost
    gcongr
  have ht : tariff m ≤ tariff D := by
    unfold tariff expense joinCost localCost forkCost
    gcongr
  have hu := Nat.mul_le_mul_right N ht
  unfold phase acrossCost
  calc
    _ ≤ 2*(N+(D+1)*N) + 3*(forkCost D*N) + tariff D*N := by omega
    _ ≤ ratio D * N := by unfold ratio; nlinarith

omit [Fintype V] in
lemma split_le (h : H.ncard ≤ D) (hn : 1 ≤ N) (hk : 50*m*m + 7*m ≤ N) :
    splitCost N m (phase H.ncard N) (acrossCost H.ncard N) ≤ 400*ratio D*N^2 := by
  have h₁ := phase_le h hn
  have h₂ : acrossCost H.ncard N ≤ ratio D * N :=
    le_trans (Nat.le_add_right _ (tariff H.ncard*N)) h₁
  unfold splitCost meetCost
  calc
    _ ≤ 2*m*(3*m*(ratio D*N)+(3*m*(ratio D*N)+ratio D*N+3*m*(ratio D*N))+3*m*(ratio D*N))
        + 3*(2*N*(ratio D*N)+m*(3*m*(ratio D*N)+(3*m*(ratio D*N)+ratio D*N+3*m*(ratio D*N))+3*m*(ratio D*N)))
        + 2*m*(3*m*(ratio D*N)+(3*m*(ratio D*N)+ratio D*N+3*m*(ratio D*N))+3*m*(ratio D*N)) := by
      gcongr
    _ = (6*N + 84*m*m + 7*m)*(ratio D*N) := by ring
    _ ≤ (400*N)*(ratio D*N) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

lemma Slow.split (s : Slow G n k) (hg : G.Connected)
    (hn : H.ncard+n = Fintype.card V) (hk : 0 < k) (hR : 0 < R)
    (hm : m = k*R) (hb : m + m * overhead m ≤ Fintype.card V)
    (c : Cover G H Bool m d) (hd : d ≤ 400 * R * (Fintype.card V)^2) : False := by
  have hp : 0 < m := hm.symm ▸ Nat.mul_pos hk hR
  have hlim : limit Bool m ≤ overhead m := by
    unfold limit overhead
    rw [Fintype.card_prod,Fintype.card_bool]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have hh := Nat.mul_le_mul_left m hlim
  let N := Fintype.card V
  have hlow : 2500*R*N^3 < m*(puzzle G n).diam := by
    rw [hm,show 2500*R*N^3 = R*(2500*N^3) by ring,Nat.mul_comm k,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left s hR
  apply hlow.not_ge
  apply (c.fullDiameter hp hg hn).trans
  change 2 * m * H.ncard * N + (n + m * limit Bool m) * (3*d) ≤ 2500 * R * N^3
  calc
    _ ≤ 2*N*N*N + (2*N)*(3*(400*R*N^2)) := by
      exact Nat.add_le_add (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by unfold N; omega)) (by unfold N; omega)))
        (Nat.mul_le_mul (by unfold N; omega) (Nat.mul_le_mul_left _ hd))
    _ = (2 + 2400*R)*N^3 := by ring
    _ ≤ 2500*R*N^3 := Nat.mul_le_mul_right _ (by omega)

def batch (D k : ℕ) := k*ratio D

def largeSize (D k : ℕ) :=
  let m := batch D k
  1 + m + m * overhead m + 50*m*m + 7*m

lemma Slow.noSplit (s : Slow G n k) (hg : G.Connected) (hk : 0 < k)
    (hp : Prepared G n H) (h : H.ncard ≤ D) (hN : largeSize D k ≤ Fintype.card V)
    (hu : ClosedSide G H U) (hw : ClosedSide G H W) (hd : Disjoint U W)
    (hall : Hᶜ ⊆ U ∪ W) (h₁ : 3 * batch D k ≤ U.ncard) (h₂ : 3 * batch D k ≤ W.ncard) :
    False := by
  classical
  have hr : 0 < ratio D := by unfold ratio; omega
  have hm : 0 < batch D k := Nat.mul_pos hk hr
  have he : H.Nonempty := Set.nonempty_of_ncard_ne_zero (by have := hp.2.1; omega)
  obtain ⟨p,hp',ep⟩ := hu.front hg he (Set.nonempty_of_ncard_ne_zero (by omega))
  obtain ⟨q,hq,eq⟩ := hw.front hg he (Set.nonempty_of_ncard_ne_zero (by omega))
  obtain ⟨R⟩ := forest hp hg hu hp' ep
  obtain ⟨S⟩ := forest hp hg hw hq eq
  have hs := across_swap hp (hu.1 hp') (hw.1 hq) ep eq
    (fun he => Set.disjoint_right.mp hd hq (hu.along hp' he))
  obtain ⟨c⟩ := R.cover S hd h₁ h₂ hs hall hm
  simp only [largeSize] at hN
  exact s.split hg hp.2.2.1 hk hr (m := batch D k) rfl (by omega) c
    (split_le h (by omega) (by omega))

end SplitBound

-- If a cut separated two large sets, they would act as storage for each other. Excluding
-- this forces a robust core with bounded fibers, obtained from maximal small sets with one
-- gate.
section Trunk
variable {D k b : ℕ} {x y z r t : V} {S T X : Set V}

structure Room (G : SimpleGraph V) (r : V) (S : Set V) : Prop where
  base : r ∈ S
  close : ∀ x ∈ S, x ≠ r → ∀ y, G.Adj x y → y ∈ S

def Gap (G : SimpleGraph V) (b : ℕ) :=
  ∀ r S, Room G r S → b ≤ Sᶜ.ncard → S.ncard ≤ b

def Trunk (G : SimpleGraph V) (b : ℕ) :=
  {x | ∀ r S, Room G r S → S.ncard ≤ b → x ∈ S → x = r}

lemma closed_full (hg : G.Connected) (hx : x ∈ S)
    (h : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) : S = Set.univ :=
  Set.eq_univ_of_forall (closedUnder _ hg (fun u => u ∈ S) hx (fun u v e hu => h u hu v e))

lemma Room.all (R : Room G r S) (Q : Room G t T) (hr : r ∈ T) (ht : t ∈ S)
    (hne : r ≠ t) (hg : G.Connected) : S ∪ T = Set.univ := by
  refine closed_full hg (show r ∈ S ∪ T from Or.inl R.base) ?_
  intro u hu v e
  rcases eq_or_ne u r with rfl|hur
  · exact Or.inr (Q.close _ hr hne _ e)
  rcases eq_or_ne u t with rfl|hut
  · exact Or.inl (R.close _ ht hur _ e)
  exact hu.imp (fun hh => R.close _ hh hur _ e) (fun hh => Q.close _ hh hut _ e)

lemma Room.join (R : Room G r S) (Q : Room G t T) (hr : r ∈ T) : Room G t (S ∪ T) := by
  refine ⟨Or.inr Q.base,?_⟩
  intro x hx hn y e
  rcases hx with hx|hx
  · rcases eq_or_ne x r with rfl|hxr
    · exact Or.inr (Q.close _ hr hn _ e)
    exact Or.inl (R.close _ hx hxr _ e)
  exact Or.inr (Q.close _ hx hn _ e)

variable [Fintype V]

structure MainRoom (G : SimpleGraph V) (b : ℕ) (r : V) (S : Set V) : Prop where
  room : Room G r S
  size : S.ncard ≤ b
  trunk : r ∈ Trunk G b

lemma mainRoom (hg : G.Connected) (gap : Gap G b) (hb : 0 < b) (hN : 3*b < Fintype.card V)
    (x : V) : ∃ r S, MainRoom G b r S ∧ x ∈ S := by
  classical
  let choices := (Finset.univ : Finset (Set V)).filter (fun S => x ∈ S ∧ S.ncard ≤ b ∧
    ∃ r, Room G r S)
  have h : {x} ∈ choices := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,by rw [Set.ncard_singleton]; omega,x,rfl,
      fun _ hx hn => (hn hx).elim⟩
  obtain ⟨S,hS,hm⟩ := Finset.exists_max_image choices Set.ncard ⟨_,h⟩
  obtain ⟨hx,hs,r,R⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨r,S,⟨R,hs,?_⟩,hx⟩
  intro t T Q ht hr
  by_contra hn
  have h₁ := Set.ncard_union_le S T
  have hh := Set.ncard_compl_add_ncard (S ∪ T)
  rw [Nat.card_eq_fintype_card] at hh
  have h₂ : (S ∪ T).ncard ≤ b := gap t _ (R.join Q hr) (by omega)
  have h₃ := hm _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl hx,h₂,t,R.join Q hr⟩ :
    S ∪ T ∈ choices)
  have he : S = S ∪ T := Set.eq_of_subset_of_ncard_le Set.subset_union_left h₃
  have hts : t ∈ S := by rw [he]; exact Or.inr Q.base
  rw [R.all Q hr hts hn hg,Set.ncard_univ,Nat.card_eq_fintype_card] at h₂
  omega

lemma MainRoom.unique (hg : G.Connected) (hN : 3*b < Fintype.card V)
    (R : MainRoom G b r S) (Q : MainRoom G b t T) (hx : x ∈ S) (hx' : x ∈ T) : r = t := by
  by_contra hn
  have hr : r ∉ T := fun h => hn (R.trunk _ _ Q.room Q.size h)
  have ht : t ∉ S := fun h => hn (Q.trunk _ _ R.room R.size h).symm
  have he := closed_full hg (show x ∈ S ∩ T from ⟨hx,hx'⟩) (fun u hu v e =>
    ⟨R.room.close _ hu.1 (fun h => hr (h ▸ hu.2)) _ e,Q.room.close _ hu.2
      (fun h => ht (h ▸ hu.1)) _ e⟩)
  have hh := (Set.ncard_le_ncard (show S ∩ T ⊆ S from Set.inter_subset_left)).trans R.size
  rw [he,Set.ncard_univ,Nat.card_eq_fintype_card] at hh
  omega

lemma Gap.core (gap : Gap G b) (hg : G.Connected) (hb : 0 < b)
    (hN : 3*b < Fintype.card V) : Nonempty (Core G (Trunk G b) b) := by
  classical
  choose f A h using mainRoom hg gap hb hN
  have mem : ∀ z, f z ∈ Trunk G b := fun z => (h z).1.trunk
  have fixed : ∀ z ∈ Trunk G b, f z = z :=
    fun z hz => (hz _ _ (h z).1.room (h z).1.size (h z).2).symm
  have outer : ∀ x ∉ Trunk G b, ∀ y, G.Adj x y → f x = f y := by
    intro x hx y e
    have hne : x ≠ f x := fun he => hx (he.symm ▸ mem x)
    exact MainRoom.unique hg hN (h x).1 (h y).1
      ((h x).1.room.close _ (h x).2 hne y e) (h y).2
  have size : ∀ r ∈ Trunk G b, {z | f z = r}.ncard ≤ b := by
    intro r hr
    let B := {z | f z = r}
    have rB : r ∈ B := fixed r hr
    have combine : ∀ W : Finset V, (↑W : Set V) ⊆ B →
        ∃ S, Room G r S ∧ S.ncard ≤ b ∧ (↑W : Set V) ⊆ S := by
      intro W
      induction W using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨{r},⟨rfl,fun _ hx hn => (hn hx).elim⟩,by rw [Set.ncard_singleton]; omega,by simp⟩
      | @insert a W ha ih =>
        intro hw
        obtain ⟨S,R,hs,hw'⟩ := ih (fun _ ht => hw (Finset.mem_insert_of_mem ht))
        have he : f a = r := hw (Finset.mem_insert_self _ _)
        have Q : Room G r (A a) := he ▸ (h a).1.room
        have hu := R.join Q Q.base
        have hsize := (Set.ncard_union_le S (A a)).trans (Nat.add_le_add hs (h a).1.size)
        have hh := Set.ncard_compl_add_ncard (S ∪ A a)
        rw [Nat.card_eq_fintype_card] at hh
        refine ⟨_,hu,gap _ _ hu (by omega),?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact Or.inr (h z).2
        exact Or.inl (hw' hz)
    obtain ⟨S,_,hs,hB⟩ := combine B.toFinset (by simp)
    rw [Set.coe_toFinset] at hB
    exact (Set.ncard_le_ncard hB).trans hs
  refine ⟨⟨?_,f,mem,fixed,size,outer⟩⟩
  intro t x hx y hy hxt hyt
  have travel : Join G {t}ᶜ x y ∨ t ∉ Trunk G b := by
    by_cases ht : t ∈ Trunk G b
    · left
      by_contra he
      let S := Domain G {t}ᶜ x
      have hxS : x ∈ S := Join.self hxt
      have hyS : y ∈ Sᶜ := he
      have htS : t ∈ Sᶜ := fun hh => domain_in hh rfl
      have R : Room G t (insert t S) := by
        refine ⟨Set.mem_insert _ _,?_⟩
        intro a ha hn c e
        have hj : Join G {t}ᶜ x a := ha.resolve_left hn
        rcases eq_or_ne c t with rfl|hct
        · exact Or.inl rfl
        exact Or.inr (hj.trans (.edge e hn hct))
      have Q : Room G t Sᶜ := by
        refine ⟨htS,?_⟩
        intro a ha hn c e hc
        exact ha (show Join G {t}ᶜ x a from (show Join G {t}ᶜ x c from hc).trans
          (.edge e.symm (domain_in hc) hn))
      have hS : b < Sᶜ.ncard := by
        by_contra! hs
        have h₁ := Set.ncard_compl_add_ncard Sᶜ
        rw [Nat.card_eq_fintype_card] at h₁
        exact hyt (hy t _ Q (gap _ _ Q (by omega)) hyS)
      have hm := Set.ncard_insert_le t S
      have h₁ := Set.ncard_compl_add_ncard S
      have h₂ := Set.ncard_compl_add_ncard (insert t S)
      rw [Nat.card_eq_fintype_card] at h₁ h₂
      exact hxt (hx t _ R (gap _ _ R (by omega)) (Or.inr hxS))
    exact Or.inr ht
  obtain ⟨Y,hj,hY⟩ : ∃ Y, Join G Y x y ∧ ∀ a ∈ Y, a ∈ Trunk G b → a ≠ t := by
    rcases travel with h|ht
    · exact ⟨_,h,fun _ h _ => h⟩
    exact ⟨_,fullSpan hg _ (Set.mem_univ _) _ (Set.mem_univ _),
      fun _ _ ha e => ht (e ▸ ha)⟩
  let P := fun u => Join G (Trunk G b \ {t}) x (f u)
  have start : P x := by
    unfold P
    rw [fixed _ hx]
    exact .self ⟨hx,hxt⟩
  have last : P y := by
    apply hj.induct start
    intro a _ c hc e hu
    by_cases hac : f a = f c
    · unfold P at *
      rwa [← hac]
    have haX : a ∈ Trunk G b := by by_contra h'; exact hac (outer a h' c e)
    have hcX : c ∈ Trunk G b := by by_contra h'; exact hac (outer c h' a e.symm).symm
    unfold P at hu ⊢
    rw [fixed _ haX] at hu
    rw [fixed _ hcX]
    exact hu.trans (Join.edge e hu.ends.2 ⟨hcX,hY _ hc hcX⟩)
  unfold P at last
  rwa [fixed _ hy] at last

end Trunk

section Bounded
variable [Fintype V] {D k : ℕ} {U W : Set V}

def cutSize (D k : ℕ) := D + 3*batch D k

lemma Slow.gap (s : Slow G n k) (hg : G.Connected) (hk : 0 < k)
    (hn : n+2 ≤ Fintype.card V) (hh : Fintype.card V ≤ n+D) (hn' : 0 < n)
    (hp : (puzzle G n).Connected) (hN : largeSize D k ≤ Fintype.card V) :
    Gap G (cutSize D k) := by
  intro r S R hc
  by_contra! hs
  have hsize : Fintype.card V - n ≤ (Set.univ : Set V).ncard := by
    rw [Set.ncard_univ,Nat.card_eq_fintype_card]
    omega
  obtain ⟨H,_,hH,hr,he⟩ := Span.seed (fullSpan hg) (Set.mem_univ r) (by omega) hsize
  have hD : H.ncard ≤ D := by omega
  have hpre : Prepared G n H := ⟨hH,by omega,by omega,hp,hn'⟩
  have hu : ClosedSide G H (S \ H) := by
    refine ⟨fun _ h => h.2,?_⟩
    intro x hx y hy e
    exact ⟨R.close _ hx.1 (fun he => hx.2 (he.symm ▸ hr)) _ e,hy⟩
  have hw : ClosedSide G H (Sᶜ \ H) := by
    refine ⟨fun _ h => h.2,?_⟩
    intro x hx y hy e
    exact ⟨fun hy' => hx.1 (R.close _ hy' (fun he => hy (he.symm ▸ hr)) _ e.symm),hy⟩
  have hd : Disjoint (S \ H) (Sᶜ \ H) := Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx.1)
  have hall : Hᶜ ⊆ (S \ H) ∪ (Sᶜ \ H) := by
    intro z hz
    by_cases h : z ∈ S
    · exact Or.inl ⟨h,hz⟩
    exact Or.inr ⟨h,hz⟩
  exact s.noSplit hg hk hpre hD hN hu hw hd hall (ncard_omit hD hs.le) (ncard_omit hD hc)

def boundedSize (D k : ℕ) :=
  largeSize D k + 3*cutSize D k + 1 + D + enough (cutSize D k) k

lemma boundedFinite {N : ℕ} {G : SimpleGraph (Fin N)} (s : Slow G n k) (hg : G.Connected)
    (hk : 0 < k) (hn : n+2 ≤ N) (hh : N ≤ n+D) (hp : (puzzle G n).Connected)
    (hN : boundedSize D k ≤ N) :
    Assembled G (defect (cutSize D k) k + cap (defect (cutSize D k) k)) := by
  unfold boundedSize at hN
  have hD : D ≤ cutSize D k := Nat.le_add_right _ _
  have hgap := s.gap hg hk (D := D) (by simpa using hn) (by simpa using hh) (by omega)
    hp (by rw [Fintype.card_fin]; omega)
  obtain ⟨B⟩ := hgap.core hg (by omega) (by rw [Fintype.card_fin]; omega)
  exact coreFinite B hk (by omega) hn (by omega) hg hp s

end Bounded

-- Many blanks. Transfer all marked positions to the overlap with the next region by a
-- single matching. The recursive cost for the remainder of the tour occurs just once.
section Port
variable {S T A B X U W Y : Set V} {x y z : V} {k m r h c : ℕ} [Fintype V]
lemma Span.port (h : Span G X) (hH : H ⊆ X) (hK : K ⊆ X) (hc : H.ncard = K.ncard)
    (hm0 : X.ncard ≤ H.ncard+m) :
    ∃ σ, Plays G H K σ (m * Fintype.card V) ∧ FixOff X σ := by
  have hm : (K \ H).ncard ≤ m := by
    have hr := Set.ncard_sdiff_add_ncard_of_subset hH
    have he := Set.ncard_le_ncard (show K \ H ⊆ X \ H from fun _ h => ⟨hK h.1,h.2⟩)
    omega
  obtain ⟨σ,hσ,hf⟩ := Span.shortPort h hH hK hc hm
  have hh := Set.ncard_le_ncard (Set.subset_univ X)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at hh
  exact ⟨σ,hσ.weaken (Nat.mul_le_mul_left _ hh),hf⟩

def Spacious (G : SimpleGraph V) (S : Set V) (h k d : ℕ) :=
  ∀ H ⊆ S, H.ncard = h → Flex G H (S \ H) k d

lemma Span.spacious (hs : Span G S) (hh : H ⊆ S) (hc : H.ncard = h)
    (hm : S.ncard ≤ h+m) (hf : Flex G H (S \ H) k d)
    (hd : m*Fintype.card V + d + m*Fintype.card V ≤ a) :
    Spacious G S h k a := by
  intro K hK hk I s u v hl hu hv he pu pv
  obtain ⟨σ,hσ,ho⟩ := Span.port hs hK hh (hk.trans hc.symm) (m := m) (by omega)
  have step : ∀ x ∈ S \ K, σ x ∈ S \ H :=
    fun _ hx => ⟨ho.mem hx.1,fun t => hx.2 ((hσ.mask _).mp t)⟩
  have p := hf hl (inj_post σ hu) (inj_post σ hv) (he.post σ)
    (fun i hi => step _ (pu i hi)) (fun i hi => step _ (pv i hi))
  exact (p.back hσ (fun _ _ => rfl) (fun _ _ => rfl)).weaken hd

lemma Flex.bring (f : Flex G H S (2*k) a) (hT : T ⊆ S) (hU : T ⊆ U)
    (ht : 6*k ≤ T.ncard) (E : Finset V) (hE : E.card ≤ 2*k)
    (he : ∀ x ∈ E, x ∈ S ∪ U) :
    ∃ σ, Loop G H σ a ∧ ∀ x ∈ E, σ x ∈ U := by
  classical
  obtain ⟨w,hw,pw,hew,_⟩ := spare (T := T) E id id (by omega)
  let F := E.filter fun x => x ∉ U
  have hF : F ⊆ E := Finset.filter_subset _ _
  have hp : ∀ x ∈ F, id x ∈ S := fun x hx =>
    (he x (hF hx)).resolve_right (Finset.mem_filter.mp hx).2
  obtain ⟨σ,hσ,hp'⟩ := f ((Finset.card_le_card hF).trans hE) Function.injective_id.injOn
    (hw.mono hF) (hew.sub hF) hp (fun x hx => hT (pw x (hF hx)))
  refine ⟨σ,hσ,?_⟩
  intro x hx
  by_cases hu : x ∈ U
  · rw [hp'.rest x (fun i hi h => (Finset.mem_filter.mp hi).2 ((show x = i from h) ▸ hu))
      (fun i hi => hew x hx i (hF hi))]
    exact hu
  rw [show σ x = w x from hp'.fst _ (Finset.mem_filter.mpr ⟨hx,hu⟩)]
  exact hU (pw _ hx)

lemma Flex.combine (f : Flex G H S (2*k) a) (g : Flex G H U k b)
    (hT : T ⊆ S) (hU : T ⊆ U) (ht : 6*k ≤ T.ncard) :
    Flex G H (S ∪ U) k (a+b+a) := by
  classical
  intro I s u v hs hu hv he pu pv
  let E := s.image u ∪ s.image v
  have hE : E.card ≤ 2*k :=
    (Finset.card_union_le _ _).trans ((Nat.add_le_add
      (Finset.card_image_le.trans hs) (Finset.card_image_le.trans hs)).trans (by omega))
  have hh : ∀ x ∈ E, x ∈ S ∪ U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact pu i hi
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact pv i hi
  obtain ⟨σ,hσ,ht'⟩ := f.bring hT hU ht E hE hh
  have p := g hs (inj_post σ hu) (inj_post σ hv) (he.post σ)
    (fun i hi => ht' _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
    (fun i hi => ht' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  exact p.back hσ (fun _ _ => rfl) (fun _ _ => rfl)

def TrailFlex (G : SimpleGraph V) (S U : Set V) (h k d : ℕ) :=
  ∀ H ⊆ S, H.ncard = h → Flex G H ((S ∪ U) \ H) k d

lemma TrailFlex.extend (f : Spacious G S h (2*k) a) (hs : Span G S)
    (g : TrailFlex G T U h k b) (hT : T ⊆ S) (ht : h + 6*k ≤ T.ncard)
    (hm : S.ncard ≤ h+m) (hd : m*Fintype.card V+(a+b+a)+m*Fintype.card V ≤ d) :
    TrailFlex G S U h k d := by
  intro H hH hc I s u v hl hu hv he pu pv
  obtain ⟨K,hK,hk⟩ := Set.exists_subset_card_eq (show h ≤ T.ncard by omega)
  obtain ⟨σ,hσ,ho⟩ := Span.port hs hH (hK.trans hT) (hc.trans hk.symm) (m := m) (by omega)
  have ht' := Set.ncard_sdiff_add_ncard_of_subset hK
  have c : Flex G K ((S \ K) ∪ ((T ∪ U) \ K)) k (a+b+a) := Flex.combine (@f _ (hK.trans hT) hk) (@g _ hK hk)
    (T := T \ K) (Set.sdiff_subset_sdiff hT (Set.Subset.refl _))
    (Set.sdiff_subset_sdiff Set.subset_union_left (Set.Subset.refl _)) (by omega)
  have step : ∀ x ∈ (S ∪ U) \ H, σ x ∈ (S \ K) ∪ ((T ∪ U) \ K) := by
    intro x hx
    have hk' : σ x ∉ K := fun t => hx.2 ((hσ.mask _).mp t)
    by_cases hl : x ∈ S
    · exact Or.inl ⟨ho.mem hl,hk'⟩
    exact Or.inr ⟨Or.inr (by rw [ho _ hl]; exact hx.1.resolve_left hl),hk'⟩
  have p := c hl (inj_post σ hu) (inj_post σ hv) (he.post σ)
    (fun i hi => step _ (pu i hi)) (fun i hi => step _ (pv i hi))
  exact (p.back hσ (fun _ _ => rfl) (fun _ _ => rfl)).weaken hd

end Port

-- Use a closed walk of length at most twice the board order. Begin with h blanks and room
-- for six times the batch size in pieces. Flush a region after k steps as soon as a
-- branching vertex is present. Extra steps pay for a longer narrow region.
section Tour
variable {S T U X : Set V} {k h m c : ℕ} {x y z r p q : V} {l : List V}

def Branch (G : SimpleGraph V) (x : V) : Prop :=
  ∃ a b c, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

lemma narrow (h : ¬ Branch G x) (e : G.Adj x y) (f : G.Adj x z) (hn : y ≠ z)
    (g : G.Adj x r) : r = y ∨ r = z := by
  by_contra! ht
  exact h ⟨_,_,_,e,f,g,hn,ht.1.symm,ht.2.symm⟩

def NarrowEnd (G : SimpleGraph V) (S : Set V) :=
  ∃ x T, S = insert x T ∧ Span G T ∧ ∀ y ∈ T, ¬ Branch G y

lemma detour (hc : (x::l).IsChain G.Adj) (hl : (x::l).getLast? = some r)
    (hy : y ∈ x::l) (e : G.Adj y z) :
    ∃ l', (x::l').IsChain G.Adj ∧ (x::l').getLast? = some r ∧
      insert z (cells (x::l)) ⊆ cells (x::l') ∧ l'.length = l.length + 2 := by
  induction l generalizing x with
  | nil =>
    obtain rfl : y = x := by simpa using hy
    exact ⟨[z,y],by simp [e,e.symm],by simpa using hl,by intro u hu; simp [cells] at *; tauto,rfl⟩
  | cons a l ih =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨z::y::a::l,List.isChain_cons_cons.mpr ⟨e,List.isChain_cons_cons.mpr ⟨e.symm,hc⟩⟩,
        by simpa using hl,by
          rintro u (rfl|hu)
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu),rfl⟩
    obtain ⟨e',hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨l',hc',hl',hs,hn⟩ := ih hc (by simpa using hl) hy
    refine ⟨a::l',List.isChain_cons_cons.mpr ⟨e',hc'⟩,by simpa using hl',?_,by simp [hn]⟩
    rintro u (rfl|hu)
    · exact List.mem_cons_of_mem _ (hs (Or.inl rfl))
    rcases List.mem_cons.mp hu with rfl|h'
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (hs (Or.inr h'))

variable [Fintype V]

lemma Span.tour (hs : Span G S) (hx : x ∈ S) :
    ∃ l, (x::l).IsChain G.Adj ∧ (x::l).getLast? = some x ∧
      S ⊆ cells (x::l) ∧ l.length ≤ 2*S.ncard := by
  generalize he : S.ncard = m
  induction m using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases hm : m ≤ 1
    · have he' := Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr hx)
        (by rw [he,Set.ncard_singleton]; exact hm)
      exact ⟨[],by simp,by simp,by rw [← he']; simp [cells],by simp⟩
    obtain ⟨T,hT,ht,hxT,hc⟩ := Span.seed hs hx (show 0 < m-1 by omega) (by omega)
    have hh : ¬ S ⊆ T := fun h => by have := Set.ncard_le_ncard h; omega
    obtain ⟨y,hy,z,hz,hz',e⟩ := Span.grow hs hT ⟨_,hxT⟩ hh
    obtain ⟨l,h₁,h₂,h₃,h₄⟩ := ih (m-1) (by omega) ht hxT hc
    obtain ⟨l',hl',hl'',hs',hn'⟩ := detour h₁ h₂ (h₃ hy) e
    have eq := Set.eq_of_subset_of_ncard_le (Set.insert_subset hz hT)
      (by rw [Set.ncard_insert_of_notMem hz']; omega)
    exact ⟨l',hl',hl'',by rw [← eq]; exact (Set.insert_subset_insert h₃).trans hs',by omega⟩

def Facilities (G : SimpleGraph V) (h k : ℕ) :=
  ∀ S : Set V, Span G S → (∃ x ∈ S, Branch G x) → ∀ m, S.ncard = h+m →
    6*k ≤ m → (m ≤ 7*k ∨ NarrowEnd G S) →
    Spacious G S h (2*k) (1000*(k+m)*Fintype.card V)

lemma Facilities.tour (fac : Facilities G h k) (hk : 0 < k) (hr : Branch G r)
    (hc : (x::l).IsChain G.Adj) (hl : (x::l).getLast? = some r)
    (hs : Span G S) (hx : x ∈ S)
    (h₁ : h+6*k ≤ S.ncard) (h₂ : S.ncard ≤ h+6*k+c)
    (h₃ : S.ncard ≤ h+7*k ∨ NarrowEnd G S) :
    TrailFlex G S (cells l) h k (20000*(c+l.length+k)*Fintype.card V) := by
  induction l generalizing S x c with
  | nil =>
    have he : x = r := by simpa using hl
    have hbr : ∃ x ∈ S, Branch G x := ⟨x,hx,he.symm ▸ hr⟩
    have hf := fac _ hs hbr (S.ncard-h) (by omega) (by omega)
      (h₃.imp_left (by omega))
    intro H hH hh I s u v ht hu hv eh pu pv
    have hem : S ∪ cells ([] : List V) = S := by simp [cells]
    rw [hem] at pu pv
    exact (hf _ hH hh (ht.trans (by omega)) hu hv eh pu pv).weaken
      (Nat.mul_le_mul_right _ (by simp; omega))
  | cons y l ih =>
    obtain ⟨e,hc⟩ := List.isChain_cons_cons.mp hc
    have hl' : (y::l).getLast? = some r := by simpa using hl
    have walk : ∀ T ⊆ S, Span G T → x ∈ T → ∀ a, h+6*k ≤ T.ncard →
        T.ncard ≤ h+6*k+a → (a < k ∨ ∀ z ∈ T, ¬ Branch G z) →
        TrailFlex G T (cells (y::l)) h k (20000*(a+(y::l).length+k)*Fintype.card V) := by
      intro T _ ht hxT a h₄ h₅ hb
      have hu := Set.ncard_le_ncard (Set.subset_insert y T)
      have hv := Set.ncard_insert_le y T
      have h₆ : (insert y T).ncard ≤ h+7*k ∨ NarrowEnd G (insert y T) :=
        hb.imp (by omega) (fun h' => ⟨_,_,rfl,ht,h'⟩)
      have hh := ih hc hl' (Span.addOne ht e.symm hxT) (Set.mem_insert _ _)
        (c := a+1) (by omega) (by omega) h₆
      intro H hH hcount
      have heq : T ∪ cells (y::l) = insert y T ∪ cells l := by ext; simp [cells]; tauto
      rw [heq,show a+(y::l).length+k = a+1+l.length+k by simp; omega]
      exact @hh _ (hH.trans (Set.subset_insert _ _)) hcount
    by_cases hb : c < k ∨ ∀ z ∈ S, ¬ Branch G z
    · exact walk _ (Set.Subset.refl _) hs hx _ h₁ h₂ hb
    push Not at hb
    have hf := fac _ hs hb.2 (S.ncard-h) (by omega) (by omega) (h₃.imp_left (by omega))
    obtain ⟨T,hT,ht,hxT,hcT⟩ := Span.seed hs hx (show 0 < h+6*k by omega) h₁
    have g := walk _ hT ht hxT 0 hcT.ge (by omega) (Or.inl hk)
    apply TrailFlex.extend hf hs g hT hcT.ge (m := S.ncard-h) (by omega)
    simp only [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)

lemma Facilities.global (fac : Facilities G h k) (hk : 0 < k) (hr : Branch G r)
    (hg : G.Connected) (hn : h+6*k ≤ Fintype.card V) :
    ∃ H : Set V, H.ncard = h ∧ Flex G H Hᶜ k (60000*(Fintype.card V)^2) := by
  have hs := fullSpan hg
  have hu : h+6*k ≤ (Set.univ : Set V).ncard := by simpa using hn
  obtain ⟨S,_,hs',hrS,he⟩ := Span.seed hs (Set.mem_univ r) (by omega) hu
  obtain ⟨l,hc,hl,hall,ht⟩ := Span.tour hs (Set.mem_univ r)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at ht
  have hf := fac.tour hk hr hc hl hs' hrS he.ge (c := 0) (by omega) (Or.inl (by omega))
  obtain ⟨H,hH,hh⟩ := Set.exists_subset_card_eq (show h ≤ S.ncard by omega)
  refine ⟨H,hh,Flex.mono (@hf _ hH hh) ?_ ?_⟩
  · intro z hz
    refine ⟨?_,hz⟩
    rcases List.mem_cons.mp (hall (Set.mem_univ z)) with rfl|h'
    · exact Or.inl hrS
    exact Or.inr h'
  rw [sq,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end Tour

-- At a branch, clear a path from the selected position to a vacant reserve while protecting
-- one of two neighbors. Exchange at the branch and undo. A bounded wing thus allows cheap
-- permutations.
section Bank
variable {S D A T X : Set V} {x y z p q r t u v w : V} {m k : ℕ}

lemma Span.couple (h : Span G S) (h' : Span G T) (hx : x ∈ S) (hy : x ∈ T) :
    Span G (S ∪ T) := by
  have step : ∀ z ∈ S ∪ T, Join G (S ∪ T) z x := by
    rintro z (hz|hz)
    · exact (h z hz _ hx).mono Set.subset_union_left
    exact (h' z hz _ hy).mono Set.subset_union_right
  exact fun _ hu _ hv => (step _ hu).trans (step _ hv).symm

lemma Join.either (h : Join G S x r) (ep : G.Adj r p) (eq : G.Adj r q) (hpq : p ≠ q) :
    Join G (S \ {p}) x r ∨ Join G (S \ {q}) x r := by
  have hr := h.ends.2
  have hp : p ∈ S → Join G (S \ {q}) p r :=
    fun h' => Join.edge ep.symm ⟨h',hpq⟩ ⟨hr,eq.ne⟩
  have hq : q ∈ S → Join G (S \ {p}) q r :=
    fun h' => Join.edge eq.symm ⟨h',hpq.symm⟩ ⟨hr,ep.ne⟩
  apply h.symm.induct (P := fun z => Join G (S \ {p}) z r ∨ Join G (S \ {q}) z r)
  · exact Or.inl (Join.self ⟨hr,ep.ne⟩)
  intro a _ b hb e ha
  rcases eq_or_ne b p with rfl|h₁
  · exact Or.inr (hp hb)
  rcases eq_or_ne b q with rfl|h₂
  · exact Or.inl (hq hb)
  exact ha.imp (fun h' => (Join.edge (C := S \ {p}) e.symm ⟨hb,h₁⟩ h'.ends.1).trans h')
    (fun h' => (Join.edge (C := S \ {q}) e.symm ⟨hb,h₂⟩ h'.ends.1).trans h')

variable [Fintype V] [DecidableEq V]

def pier (m : ℕ) := 2*((m+2)*(2*m+3)) + 2*(m+2) + 6

lemma dock (hd : Span G D) (hr : r ∈ D) (ht : t ∈ D) (et : G.Adj r t)
    (ep : G.Adj r p) (hp : p ∉ D) (hA : A.ncard ≤ m)
    (hc : D.ncard = m+2) (ha : Disjoint D A)
    (h : Join G (insert r A \ {p}) x r) (hx : x ∈ A) :
    Loop G D (swap x p) (pier m) := by
  have hxt : x ∉ D := Set.disjoint_right.mp ha hx
  have hxp : x ≠ p := h.ends.1.2
  have hpt : p ≠ t := fun he => hp (he.symm ▸ ht)
  by_cases e : G.Adj r x
  · have h' := (Plays.exchangeAt e ep et hxp (fun he => hxt (he.symm ▸ ht)) hpt).swapMore
      (Set.insert_subset hr (Set.singleton_subset_iff.mpr ht)) hxt hp
    exact h'.weaken (by unfold pier; omega)
  obtain ⟨u,hu,w,hw,hj,eu⟩ := reach_boundary h.symm
    (show r ∉ ({x} : Set V) from fun he => hxt ((show r = x from he) ▸ hr)) (Set.mem_singleton x)
  obtain rfl : w = x := hw.1
  let T := Domain G ((insert r A \ {p}) \ {w}) r
  have hrT : r ∈ T := Join.self hj.ends.1
  have huT : u ∈ T := hj
  have hne : r ≠ u := by rintro rfl; exact e eu
  obtain ⟨v,hv,ev⟩ := (domainSpan _ hrT _ huT).neighbor hne
  have hvA : v ∈ A := (domain_in hv).1.1.resolve_left ev.ne.symm
  have hvp : v ≠ p := (domain_in hv).1.2
  have hvt : v ≠ t := fun he => Set.disjoint_right.mp ha hvA (he.symm ▸ ht)
  have hT : T ⊆ insert r A := fun _ hh => (domain_in hh).1.1
  have htc := (Set.ncard_le_ncard hT).trans (Set.ncard_insert_le _ _)
  have hxs : w ∉ D ∪ T := fun hh => (domain_in (hh.resolve_left hxt)).2 rfl
  have hps : p ∉ D ∪ T := fun hh => (domain_in (hh.resolve_left hp)).1.2 rfl
  have hs := Span.couple hd domainSpan hr hrT
  obtain ⟨K,σ,hK,_,hσ,hf⟩ := Span.plant hs Set.subset_union_left
    (Set.insert_subset (Or.inl ht) (show T ⊆ D ∪ T from Set.subset_union_right))
    (by have := Set.ncard_insert_le t T; omega)
  have htk : T ⊆ K := (Set.subset_insert _ _).trans hK
  have hwK : w ∉ K := fun hh => hxt ((hσ.mask _).mp (by rw [hf _ hxs]; exact hh))
  have hpK : p ∉ K := fun hh => hp ((hσ.mask _).mp (by rw [hf _ hps]; exact hh))
  have H₁ := tokenWalk (Span.addOne domainSpan eu.symm huT _ (Set.mem_insert w T)
    _ (Set.mem_insert_of_mem _ hv)) hwK (htk hv) (fun _ hh hn => htk (hh.resolve_left hn))
  have H₂ := (Plays.exchangeAt ev ep et hvp hvt hpt).swapMore (K := shift K v w)
    (Set.insert_subset (Or.inr ⟨htk hrT,ev.ne⟩)
      (Set.singleton_subset_iff.mpr (Or.inr ⟨hK (Or.inl rfl),hvt.symm⟩)))
    (by simp [shift,show v ≠ w from (domain_in hv).2])
    (fun hh => hpK (hh.resolve_left hxp.symm).1)
  have H₃ : Loop G D (swap w p)
      (D.ncard*(D ∪ T).ncard + (insert w T : Set V).ncard + 6 +
        (D.ncard*(D ∪ T).ncard + (insert w T : Set V).ncard)) := by
    apply (hσ.thenDo H₁).back
    rw [Perm.mul_apply,Perm.mul_apply,hf _ hxs,hf _ hps,swap_apply_right,
      swap_apply_of_ne_of_ne hvp.symm hxp.symm]
    exact H₂
  have hb := Set.ncard_union_le D T
  have h₁ := Nat.mul_le_mul (show D.ncard ≤ m+2 from hc.le)
    (show (D ∪ T).ncard ≤ 2*m+3 by omega)
  have h₂ := Set.ncard_insert_le w T
  exact H₃.weaken (by unfold pier; omega)

omit [Fintype V] in
lemma via_any (h : Loop G H (swap x z) a) (h' : Loop G H (swap y z) b) :
    Loop G H (swap x y) (a+b+a) := by
  rcases eq_or_ne x y with rfl|hxy
  · rw [swap_self]; exact Plays.one.weaken (Nat.zero_le _)
  rcases eq_or_ne y z with rfl|hyz
  · exact h.weaken (by omega)
  exact h.via h' hxy hyz

def wharf (m : ℕ) := 9*pier m

lemma bank (hd : Span G D) (hr : r ∈ D)
    (ep : G.Adj r p) (eq : G.Adj r q) (hp : p ∉ D) (hq : q ∉ D) (hpq : p ≠ q)
    (hA : A.ncard ≤ m) (hc : D.ncard = m+2) (ha : Disjoint D A)
    (hs : Span G (insert r A)) (hx : x ∈ A) (hy : y ∈ A) :
    Loop G D (swap x y) (wharf m) := by
  obtain ⟨u,hu,hu'⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < D.ncard by omega) r
  obtain ⟨t,ht,et⟩ := (hd _ hr _ hu).neighbor hu'.symm
  have hpq' := (Plays.exchangeAt ep eq et hpq (fun he => hp (he.symm ▸ ht))
    (fun he => hq (he.symm ▸ ht))).swapMore (Set.insert_subset hr
      (Set.singleton_subset_iff.mpr ht)) hp hq
  have step : ∀ z ∈ A, Loop G D (swap z p) (3*pier m) := by
    intro z hz
    rcases (hs z (Or.inr hz) r (Or.inl rfl)).either ep eq hpq with h|h
    · exact (dock hd hr ht et ep hp hA hc ha h hz).weaken (by omega)
    have hu' := via_any (dock hd hr ht et eq hq hA hc ha h hz) hpq'
    exact hu'.weaken (by unfold pier; omega)
  exact (via_any (step _ hx) (step _ hy)).weaken (by unfold wharf; omega)

end Bank

-- Keep previously collected labels in an initial segment of a rotating list. Before each
-- turn the last position of the segment can be cleared of marks using the other positions.
-- Each turn brings in one more position from the far end.
section Collect
variable [Fintype V] [DecidableEq V] {U S A B D : Set V} {k m h : ℕ}
  {x y z p q r t : V} {l : List V}

def width (k : ℕ) := 7*k+2

def stocked (k : ℕ) := 100*(width k+2) + 100*(k+1)*(wharf (width k)+1)

structure Stock (V : Type) [Fintype V] (h k : ℕ) : Prop where
  ample : 100*(width k+2) ≤ h
  space : 100*(k+1)*(wharf (width k)+1) ≤ Fintype.card V

omit [DecidableEq V] in
lemma Stock.cheap (s : Stock V h k) :
    8*k*wharf (width k) ≤ Fintype.card V ∧ 1 ≤ Fintype.card V := by
  have := s.space
  rw [Nat.mul_add, Nat.mul_one] at this
  constructor
  · exact (Nat.mul_le_mul_right _ (by omega : 8*k ≤ 100*(k+1))).trans (by omega)
  omega

omit [Fintype V] in
lemma flex_all (hh : ∀ x ∈ S, ∀ y ∈ S, Loop G H (swap x y) a) (ha : k*a ≤ b) :
    Flex G H S k b := by
  intro I s u v ht hu hv he pu pv
  have h' := offer_each hu hv he (fun i hi => hh _ (pu i hi) _ (pv i hi))
  exact h'.weaken ((Nat.mul_le_mul_right _ ht).trans ha)

def swept (σ : Perm V) (A : Set V) (m : ℕ) :=
  {x | ∃ j ≤ m, (σ ^ j) x ∈ A}

lemma collect (hσ : Loop G H σ a) (hA : ∀ x ∈ A, ∀ y ∈ A, Loop G H (swap x y) b)
    (hb : 2*k < B.ncard) (hB : B ⊆ A) (ht : ∀ x ∈ B, σ x ∈ A)
    (m : ℕ) :
    Flex G H (swept σ A m) k (k*b + m*(2*a+4*k*b)) := by
  induction m with
  | zero =>
    refine Flex.mono (flex_all hA (le_refl (k*b))) ?_ ?_
    swap
    · simp
    rintro x ⟨j,hj,hx⟩
    simpa [show j = 0 by omega] using hx
  | succ m ih =>
    let T := σ ⁻¹' (swept σ A m)
    have ft : Flex G H T k (a + (k*b + m*(2*a+4*k*b)) + a) := by
      intro I s u v hs hu hv he pu pv
      have h' := ih hs (inj_post σ hu) (inj_post σ hv) (he.post σ)
        (fun i hi => pu i hi) (fun i hi => pv i hi)
      exact h'.back hσ (fun _ _ => rfl) (fun _ _ => rfl)
    have near : Nearby G H (swept σ A (m+1)) T k b := by
      rintro x ⟨j,hj,hx⟩
      cases j with
      | zero =>
        have hx' : x ∈ A := by simpa using hx
        right
        apply hb.trans_le
        refine Set.ncard_le_ncard ?_
        intro y hy
        exact ⟨⟨0,Nat.zero_le _,by simpa using ht _ hy⟩,hA _ hx' _ (hB hy)⟩
      | succ j =>
        exact Or.inl ⟨j,by omega,by simpa only [pow_succ,Perm.mul_apply] using hx⟩
    intro I s u v hs hu hv he pu pv
    refine (Flex.expand ft near hs hu hv he pu pv).weaken ?_
    exact le_of_eq (by ring)

omit [Fintype V] in
lemma take_active (hn : l.Nodup) (h : m+1 ≤ l.length)
    (hx : x ∈ cells (l.take m)) :
    l.formPerm x ∈ cells (l.take (m+1)) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.length_take] at hi
  rw [List.getElem_take,List.formPerm_apply_getElem _ hn]
  simp only [Nat.mod_eq_of_lt (by omega : i+1 < l.length)]
  exact List.mem_iff_getElem.mpr ⟨i+1,by rw [List.length_take]; omega,by simp⟩

omit [Fintype V] in
lemma tail_active (hn : (p::l).Nodup) (hx : x ∈ p::l) (h : (p::l).length ≤ (p::l).idxOf x + m)
    (hp : p ∈ A) :
    x ∈ swept (p::l).formPerm A m := by
  have hi := List.idxOf_lt_length_of_mem hx
  let j := (p::l).length - (p::l).idxOf x
  refine ⟨j,by unfold j; omega,?_⟩
  have he : ((p::l).formPerm ^ j) (p::l)[(p::l).idxOf x] = p := by
    rw [List.formPerm_pow_apply_getElem _ hn]
    simp only [
      show (p::l).idxOf x + j = (p::l).length from Nat.add_sub_of_le hi.le,Nat.mod_self]
    rfl
  rw [List.getElem_idxOf] at he
  rwa [he]

lemma spin_bank (s : Stock V h k) (hD : Span G D) (hr : r ∈ D)
    (hd : width k+2 ≤ D.ncard)
    (ep : G.Adj r p) (eq : G.Adj r q) (hpq : p ≠ q) (hq : q ∉ D)
    (hc : (p::l).IsChain G.Adj) (hn : (p::l).Nodup)
    (ho : ∀ t ∈ p::l, t ∉ D) (ha : a ≤ 3*Fintype.card V)
    (hσ : Loop G D (p::l).formPerm a) (hm : ∀ x ∈ S, x ∈ p::l ∧
      (p::l).length ≤ (p::l).idxOf x + m) :
    Flex G D S (2*k) ((1+7*m)*Fintype.card V) := by
  let A := cells ((p::l).take (4*k+2))
  have hA : A ⊆ cells (p::l) := fun _ hh => List.mem_of_mem_take hh
  have hp : p ∈ A := by simp [A,cells,show 4*k+2 = (4*k+1)+1 by omega]
  have hsize : A.ncard ≤ width k := by
    unfold A
    rw [cells_count hn.take,List.length_take]
    unfold width
    omega
  have hs : Span G A := fun _ hx _ hy => chainJoin (hc.take _) (fun _ h => h) hx hy
  obtain ⟨U,hU,hu,hrU,he⟩ := Span.seed hD hr (by omega) hd
  have hT : Disjoint U A := Set.disjoint_left.mpr (fun _ hu ha => ho _ (hA ha) (hU hu))
  have he' := Span.addOne hs ep hp
  have hh : ∀ x ∈ A, ∀ y ∈ A, Loop G D (swap x y) (wharf (width k)) := by
    intro x hx y hy
    have h' := bank hu hrU ep eq (fun ht => ho _ List.mem_cons_self (hU ht))
      (fun ht => hq (hU ht)) hpq hsize he hT he' hx hy
    exact h'.swapMore hU (ho _ (hA hx)) (ho _ (hA hy))
  have hb : 2*k*wharf (width k) ≤ Fintype.card V :=
    (Nat.mul_le_mul_right _ (by omega : 2*k ≤ 8*k)).trans s.cheap.1
  rw [Nat.add_mul,one_mul]
  intro I i u v hi hu hv heh pu pv
  by_cases hl : (p::l).length ≤ 4*k+2
  · have hSA : S ⊆ A := by
      intro x hx
      unfold A
      rw [List.take_of_length_le hl]
      exact (hm x hx).1
    exact (flex_all hh hb hi hu hv heh (fun j hj => hSA (pu j hj)) (fun j hj => hSA (pv j hj))).weaken (Nat.le_add_right _ _)
  let B := cells ((p::l).take (4*k+1))
  have hB : B ⊆ A := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' := hi
    rw [List.length_take] at hi'
    exact List.mem_iff_getElem.mpr ⟨i,by rw [List.length_take]; omega,by simp only [List.getElem_take]⟩
  have hb' : 2*(2*k) < B.ncard := by
    unfold B
    rw [cells_count hn.take,List.length_take]
    omega
  have sub : S ⊆ swept (p::l).formPerm A m := fun x hx => tail_active hn (hm _ hx).1 (hm _ hx).2 hp
  refine (collect hσ hh hb' hB (fun _ ht => take_active hn (by omega) ht) m hi hu hv heh
    (fun j hj => sub (pu j hj)) (fun j hj => sub (pv j hj))).weaken ?_
  have hl' : 2*a+4*(2*k)*wharf (width k) ≤ 7*Fintype.card V := by
    rw [show 4*(2*k) = 8*k by omega]
    have := s.cheap.1
    omega
  rw [Nat.mul_comm 7 m,Nat.mul_assoc m 7]
  exact Nat.add_le_add hb (Nat.mul_le_mul_left _ hl')

end Collect

section Rail
variable {S A B : Set V} {x y z w u v p q : V} {l t s : List V} {m k h : ℕ}

lemma Branch.other (b : Branch G x) (u v : V) :
    ∃ t, G.Adj x t ∧ t ≠ u ∧ t ≠ v := by
  obtain ⟨a,b,c,e,f,g,h₁,h₂,h₃⟩ := b
  by_contra! ht
  have ha := ht a e
  have hb := ht b f
  have hc := ht c g
  rcases eq_or_ne a u with rfl|ha'
  · exact h₃ ((hb h₁.symm).trans (hc h₂.symm).symm)
  rcases eq_or_ne b u with rfl|hb'
  · exact h₂ ((ha ha').trans (hc h₃.symm).symm)
  exact h₁ ((ha ha').trans (hb hb').symm)

structure Rail (G : SimpleGraph V) (S : Set V) (x y : V) (l : List V) : Prop
    extends Strand G S x y l where
  slim : ∀ z ∈ l, z ≠ x → z ≠ y → ¬ Branch G z

lemma Rail.rev (R : Rail G S x y l) : Rail G S y x l.reverse := by
  refine ⟨⟨List.nodup_reverse.mpr R.nd,by simpa using R.last,by simpa using R.first,
    List.isChain_reverse.mpr (R.chain.imp fun _ _ e => e.symm),
    fun _ h => R.inside (List.mem_reverse.mp h)⟩,?_⟩
  exact fun _ h h₁ h₂ => R.slim _ (List.mem_reverse.mp h) h₂ h₁

lemma Rail.trim (R : Rail G S x y l) (hl : 2 ≤ l.length) :
    ∃ v t, Rail G S x v t ∧ t.length+1 = l.length ∧ Touch G (cells t)ᶜ v := by
  cases l using List.reverseRecOn with
  | nil => simp at hl
  | append_singleton l z =>
    have he := R.last
    simp at he
    subst z
    have hc := List.isChain_append.mp R.chain
    have hn : l ≠ [] := by intro h; simp [h] at hl
    let v := l.getLast hn
    have hv : l.getLast? = some v := List.getLast?_eq_some_getLast hn
    have hny : y ∉ l := fun h => (List.nodup_append.mp R.nd).2.2 _ h _ List.mem_cons_self rfl
    have h' := R.first
    rw [List.head?_append_of_ne_nil _ hn] at h'
    refine ⟨v,l,⟨⟨(List.nodup_append.mp R.nd).1,h',hv,hc.1,
      fun _ h => R.inside (List.mem_append_left _ h)⟩,?_⟩,by simp,_,hny,
      hc.2.2 _ hv _ (by simp)⟩
    intro a ha hax _
    exact R.slim _ (List.mem_append_left _ ha) hax (fun h => hny (h ▸ ha))

lemma Rail.inside_one (R : Rail G S x y l) (hne : x ≠ y) :
    ∃ a ∈ l, G.Adj x a ∧ ∀ b ∈ l, G.Adj x b → b ≠ y → b = a := by
  classical
  obtain ⟨a,ha,ea,hi⟩ := R.toStrand.next hne R.toStrand.start hne
  refine ⟨a,ha,ea,?_⟩
  intro b hb eb hby
  obtain ⟨c,hc,ec,hc'⟩ := R.toStrand.prev hne hb eb.ne.symm
  obtain ⟨d,hd,ed,hd'⟩ := R.toStrand.next hne hb hby
  have hcd : c ≠ d := by rintro rfl; omega
  have h₀ := (R.toStrand.zero_last hne).1
  rcases narrow (R.slim b hb eb.ne.symm hby) ec ed hcd eb.symm with he|he
  · rw [← he] at hc'
    exact idx_same hb ha (by omega)
  rw [← he] at hd'
  omega

lemma Rail.outer (R : Rail G S x y l) (hne : x ≠ y) (h : Branch G x) :
    Touch G (cells l)ᶜ x := by
  obtain ⟨a,_,_,ha⟩ := R.inside_one hne
  obtain ⟨t,e,ht,ht'⟩ := h.other a y
  exact ⟨_,fun h => ht (ha _ h e ht'),e⟩

lemma Rail.thin (R : Rail G S x y l) (hne : x ≠ y) (he : ¬ G.Adj x y) :
    Thin G (cells l) := by
  obtain ⟨a,_,_,ha⟩ := R.inside_one hne
  obtain ⟨b,_,_,hb⟩ := R.rev.inside_one hne.symm
  intro z hz u hu v hv eu ev huv t et
  rcases eq_or_ne z x with rfl|h₁
  · exact (huv ((ha _ hu eu (fun h => he (h ▸ eu))).trans
      (ha _ hv ev (fun h => he (h ▸ ev))).symm)).elim
  rcases eq_or_ne z y with rfl|h₂
  · exact (huv ((hb _ (List.mem_reverse.mpr hu) eu (fun h => he (h ▸ eu.symm))).trans
      (hb _ (List.mem_reverse.mpr hv) ev (fun h => he (h ▸ ev.symm))).symm)).elim
  exact narrow (R.slim z hz h₁ h₂) eu ev huv et

variable [Fintype V]

lemma Rail.loop (R : Rail G S x y l) (hne : x ≠ y)
    (hp : (puzzle G n).Connected) (hn : 0 < n) (hc : Fintype.card V ≤ l.length+n)
    (hx : Touch G (cells l)ᶜ x) (hy : Touch G (cells l)ᶜ y) :
    ∃ s, s.Nodup ∧ cells s ⊆ (cells l)ᶜ ∧ (x::(s++[y])).IsChain G.Adj := by
  classical
  by_cases e : G.Adj x y
  · exact ⟨[],by simp,by simp [cells],by simpa using e⟩
  obtain ⟨p,hp',ep⟩ := hx
  obtain ⟨q,hq',eq⟩ := hy
  have hs : Span G (cells l) := fun _ hu _ hv => chainJoin R.chain (fun _ h => h) hu hv
  obtain ⟨a,ha,ha'⟩ := thin_bypass hp hn (by rw [cells_count R.nd]; exact hc) hs
    (R.thin hne e) R.toStrand.start R.toStrand.finish ep.symm eq.symm hp' hq' hne
  exact ha.ear ha'

end Rail

-- On a long narrow path with a bypass, put all occupied positions of the region in the far
-- tail. Rotate around the bypass using the initial vacant path, treating the other
-- vacancies as additional labels.
section Roll
variable {S T A B : Set V} {x y z w u v p q : V} {l t s r : List V} {m k h : ℕ}

lemma Strand.diff (R : Strand G S x y l) (h : 2 ≤ l.length) : x ≠ y := by
  classical
  obtain ⟨a,b,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < l.length))
  obtain rfl : a = x := Option.some.inj R.first
  have hn : b ≠ [] := by intro h'; simp [h'] at h
  have ht := R.last
  rw [show a::b = [a]++b by simp,List.getLast?_append_of_ne_nil _ hn] at ht
  rw [List.getLast?_eq_some_getLast hn] at ht
  have hy : y ∈ b := (Option.some.inj ht) ▸ List.getLast_mem hn
  exact fun he => R.nd.notMem (he.symm ▸ hy)

lemma Rail.arc (R : Rail G S x y (l ++ t)) (hl : 2 ≤ l.length) (ht : 0 < t.length)
    (hs : s.Nodup) (ho : cells s ⊆ (cells (l++t))ᶜ)
    (hc : (x::(s++[y])).IsChain G.Adj) :
    ∃ p r v, s ++ t.reverse = p::r ∧ G.Adj x p ∧ v ∈ l ∧
      (p::(r++[v])).IsChain G.Adj ∧ (p::r).Nodup ∧ ∀ z ∈ p::r, z ∉ l := by
  have hl' := List.ne_nil_of_length_pos (by omega : 0 < l.length)
  have ht' := List.ne_nil_of_length_pos ht
  let v := l.getLast hl'
  have hv : l.getLast? = some v := List.getLast?_eq_some_getLast hl'
  have hty := R.last
  rw [List.getLast?_append_of_ne_nil _ ht'] at hty
  have et := List.isChain_append.mp R.chain
  have ht₁ : (v::t).IsChain G.Adj :=
    .cons et.2.1 (fun _ h => et.2.2 _ hv _ h)
  have ht₂ : (t.reverse++[v]).IsChain G.Adj := by
    simpa using (List.isChain_reverse.mpr (ht₁.imp fun _ _ e => e.symm))
  have ht₃ : t.reverse.head? = some y := by simpa using hty
  obtain ⟨r,hr⟩ := List.head?_eq_some_iff.mp ht₃
  have hj : (x::(s++t.reverse++[v])).IsChain G.Adj := by
    rw [hr] at ht₂ ⊢
    rw [List.append_assoc,List.cons_append]
    exact List.isChain_cons_split.mpr ⟨hc,ht₂⟩
  have hn : (s ++ t.reverse).Nodup := by
    refine List.nodup_append.mpr ⟨hs,List.nodup_reverse.mpr (List.nodup_append.mp R.nd).2.1,?_⟩
    intro a ha b hb he
    subst b
    exact ho ha (List.mem_append_right _ (List.mem_reverse.mp hb))
  have hn' : ∀ a ∈ s ++ t.reverse, a ∉ l := by
    intro a ha h
    rcases List.mem_append.mp ha with h'|h'
    · exact ho h' (List.mem_append_left _ h)
    exact (List.nodup_append.mp R.nd).2.2 _ h _ (List.mem_reverse.mp h') rfl
  have hl'' : 0 < (s ++ t.reverse).length := by simp; omega
  obtain ⟨p,b,he⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hl'')
  rw [he,List.cons_append,List.isChain_cons_cons] at hj
  exact ⟨p,b,v,he,hj.1,List.getLast_mem hl',hj.2,he ▸ hn,he ▸ hn'⟩

lemma Rail.anchor (R : Rail G S x y (l ++ t)) (hl : 2 ≤ l.length) (ht : 0 < t.length)
    (hb : Branch G x) (_hp : p ∉ l) :
    ∃ q, G.Adj x q ∧ p ≠ q ∧ q ∉ l := by
  have hne := R.toStrand.diff (by simp; omega)
  have hy : y ∈ t := by
    have he := R.last
    have ht' := List.ne_nil_of_length_pos ht
    rw [List.getLast?_append_of_ne_nil _ ht',List.getLast?_eq_some_getLast ht'] at he
    exact Option.some.inj he ▸ List.getLast_mem ht'
  obtain ⟨a,_,_,ha⟩ := R.inside_one hne
  obtain ⟨q,eq,h₁,h₂⟩ := hb.other a p
  refine ⟨q,eq,h₂.symm,fun h => h₁ (ha _ (List.mem_append_left _ h) eq ?_)⟩
  exact (List.nodup_append.mp R.nd).2.2 _ h _ hy

variable [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma tail_idx (hn : (s++t).Nodup) (hx : x ∈ t) :
    (s++t).length ≤ (s++t).idxOf x + t.length := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem hx
  rw [← List.append_assoc] at hn ⊢
  rw [first_idx hn]
  simp

lemma Rail.spins (R : Rail G S x y (l ++ t)) (st : Stock V h k)
    (hl : width k+2 ≤ l.length) (ht : t.length = m) (hm : 0 < m)
    (hb : Branch G x) (hs : s.Nodup) (ho : cells s ⊆ (cells (l++t))ᶜ)
    (hc : (x::(s++[y])).IsChain G.Adj) :
    Flex G (cells l) (cells t) (2*k) ((1+7*m)*Fintype.card V) := by
  obtain ⟨p,r,v,he,ep,hv,hr,hn,hout⟩ := R.arc (by omega) (by omega) hs ho hc
  obtain ⟨q,eq,hpq,hq⟩ := R.anchor (by omega) (by omega) hb (hout p List.mem_cons_self)
  have hD : Span G (cells l) := fun _ hu _ hw =>
    chainJoin R.chain.left_of_append (fun _ h => h) hu hw
  have hx : x ∈ cells l := by
    have hf := R.first
    rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega : 0 < l.length))] at hf
    obtain ⟨w,hw⟩ := List.head?_eq_some_iff.mp hf
    simp [cells,hw]
  have hdl : (cells l).ncard = l.length := cells_count (List.nodup_append.mp R.nd).1
  have hrot := rollPath hD hv ep.symm hx hr hn hout
  have ht' : (p::r).IsChain G.Adj := by rw [← List.cons_append] at hr; exact hr.left_of_append
  have hcost : (p::r).length + ((cells l).ncard + 1) ≤ 3*Fintype.card V := by
    have h₁ := Set.ncard_le_ncard (Set.subset_univ (cells (p::r)))
    rw [cells_count hn,Set.ncard_univ,Nat.card_eq_fintype_card] at h₁
    have h₂ := Set.ncard_le_ncard (Set.subset_univ (cells l))
    rw [Set.ncard_univ,Nat.card_eq_fintype_card] at h₂
    omega
  intro I i a b hi ha hb' he' pa pb
  refine spin_bank (S := cells t) (m := m) st hD hx (by omega) ep eq hpq hq ht' hn hout hcost hrot ?_ hi ha hb' he' pa pb
  intro z hz
  have hz' := List.mem_reverse.mpr (show z ∈ t from hz)
  rw [← he]
  have hr' : (s++t.reverse).Nodup := he.symm ▸ hn
  exact ⟨List.mem_append_right _ hz',by simpa [ht] using tail_idx hr' hz'⟩

def Window (G : SimpleGraph V) (S : Set V) (h k m : ℕ) :=
  Spacious G S h (2*k) (1000*(k+m)*Fintype.card V)

lemma Rail.clear (R : Rail G S x y l) (st : Stock V h k)
    (hl : width k+2+m ≤ l.length) (hm : 0 < m)
    (hb : Branch G x) (hs : s.Nodup) (ho : cells s ⊆ (cells l)ᶜ)
    (hc : (x::(s++[y])).IsChain G.Adj) (hS : Span G S) (he : S.ncard = h+m) :
    Window G S h k m := by
  obtain ⟨u,t,hu,ht,hl'⟩ : ∃ u t : List V, width k+2 ≤ u.length ∧ t.length = m ∧ l = u++t := by
    refine ⟨l.take (l.length-m),l.drop (l.length-m),?_,?_,(List.take_append_drop _ _).symm⟩
    · rw [List.length_take]; omega
    rw [List.length_drop]; omega
  subst l
  let H := S \ cells t
  have ht' : cells t ⊆ S := fun _ h => R.inside (List.mem_append_right _ h)
  have hd : cells u ⊆ H := fun _ h => ⟨R.inside (List.mem_append_left _ h),
    fun hh => (List.nodup_append.mp R.nd).2.2 _ h _ hh rfl⟩
  have hh : H.ncard = h := by
    have h' := Set.ncard_sdiff_add_ncard_of_subset ht'
    rw [cells_count (List.nodup_append.mp R.nd).2.1] at h'
    unfold H
    omega
  have ff : Flex G H (cells t \ H) (2*k) ((1+7*m)*Fintype.card V) :=
    Flex.more (R.spins st hu ht hm hb hs ho hc) hd
  have sub : S \ H ⊆ cells t \ H :=
    fun _ h => ⟨by by_contra hn; exact h.2 ⟨h.1,hn⟩,h.2⟩
  exact Span.spacious hS Set.sdiff_subset hh (m := m) he.le (Flex.mono ff sub le_rfl)
    (by simp only [←Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega))

lemma Rail.window (R : Rail G S x y l) (st : Stock V h k)
    (hp : (puzzle G n).Connected) (hn : 0 < n) (hc : h+n = Fintype.card V)
    (hl : width k+3+m ≤ l.length) (hm : 0 < m)
    (hb : Branch G x) (hs : Span G S) (he : S.ncard = h+m)
    (hL : h ≤ l.length) (hy : h = l.length → Touch G (cells l)ᶜ y) :
    Window G S h k m := by
  rcases hL.eq_or_lt with h₁|h₁
  · have hne := R.toStrand.diff (by omega)
    obtain ⟨s,h₀,h₂,h₃⟩ := R.loop hne hp hn (by omega) (R.outer hne hb) (hy h₁)
    exact R.clear st (by omega) hm hb h₀ h₂ h₃ hs he
  obtain ⟨v,t,ht,hc',hv⟩ := R.trim (by omega)
  have hne := ht.toStrand.diff (by omega)
  obtain ⟨s,h₀,h₂,h₃⟩ := ht.loop hne hp hn (by omega) (ht.outer hne hb) hv
  exact ht.clear st (by omega) hm hb h₀ h₂ h₃ hs he

end Roll

-- Minimize the size of a rooted arm with connected complement subject to a lower size
-- bound. A component transfer or a change of root rules out an oversized minimum.
section Balance
variable {x y u v r : V} {S T A B : Set V} {m : ℕ}

lemma Span.hit (hs : Span G (insert r A)) (he : A.Nonempty) (hr : r ∉ A) :
    Touch G A r := by
  obtain ⟨x,hx⟩ := he
  obtain ⟨z,hz,ez⟩ := (hs r (Or.inl rfl) x (Or.inr hx)).neighbor (fun h => hr (h.symm ▸ hx))
  exact ⟨_,hz.resolve_left ez.ne.symm,ez⟩

lemma Span.strip (hs : Span G (insert r A)) (hx : x ∈ A)
    (h : ∀ y ∈ A, G.Adj r y → y = x) : Span G A := by
  have step : ∀ z ∈ A, Join G A x z := by
    intro z hz
    have h₀ : ∀ t ∈ insert r A, t = r ∨ Join G A x t := by
      intro t ht
      apply (hs r (Or.inl rfl) t ht).induct (P := fun y => y = r ∨ Join G A x y) (Or.inl rfl)
      intro a _ b hb e ha
      rcases hb with hb|hb
      · exact Or.inl hb
      right
      rcases ha with rfl|ha
      · rw [h _ hb e]; exact Join.self hx
      exact ha.trans (Join.edge e ha.ends.2 hb)
    rcases h₀ z (Or.inr hz) with rfl|h'
    · have heq : insert z A = A := Set.insert_eq_of_mem hz
      rw [heq] at hs
      exact hs _ hx _ hz
    exact h'
  exact fun _ hu _ hv => (step _ hu).symm.trans (step _ hv)

lemma Span.rest (hs : Span G (insert r A)) (x : V) :
    Span G (insert r (A \ Domain G A x)) := by
  let C := Domain G A x
  let T := insert r (A \ C)
  have step : ∀ z ∈ T, Join G T r z := by
    intro z hz
    have h₀ : z ∈ insert r A := hz.imp_right (fun h => h.1)
    have h₁ : z ∈ C ∨ Join G T r z := by
      apply (hs r (Or.inl rfl) z h₀).induct (P := fun y => y ∈ C ∨ Join G T r y)
        (Or.inr (Join.self (Or.inl rfl)))
      intro a _ b hb e ha
      rcases hb with rfl|hb
      · exact Or.inr (Join.self (Or.inl rfl))
      rcases ha with ha|ha
      · have hj : Join G A x a := ha
        exact Or.inl (hj.trans (Join.edge e hj.ends.2 hb))
      by_cases hc : b ∈ C
      · exact Or.inl hc
      exact Or.inr (ha.trans (Join.edge e ha.ends.2 (Or.inr ⟨hb,hc⟩)))
    rcases hz with rfl|hz
    · exact Join.self (Or.inl rfl)
    exact h₁.resolve_left hz.2
  exact fun _ hu _ hv => (step _ hu).symm.trans (step _ hv)

variable [Fintype V]

lemma Span.balance (hs : Span G S) (hm : 0 < m) (hc : 3*m+1 ≤ S.ncard) :
    ∃ r A B, S = insert r (A ∪ B) ∧ r ∉ A ∪ B ∧ Disjoint A B ∧
      Span G (insert r A) ∧ Span G (insert r B) ∧ m ≤ A.ncard ∧ m ≤ B.ncard := by
  classical
  let ok := fun A : Set V => A ⊆ S ∧ m ≤ A.ncard ∧ Span G (S \ A) ∧
    ∃ r ∈ S \ A, Span G (insert r A)
  let F := (Finset.univ : Finset (Set V)).filter ok
  obtain ⟨r,hr⟩ := Set.nonempty_of_ncard_ne_zero (show S.ncard ≠ 0 by omega)
  have hf : S \ {r} ∈ F := by
    have hh : S \ (S \ {r}) = {r} := by ext x; simp; grind
    have ht : insert r (S \ {r}) = S := by ext x; simp; grind
    have h₁ := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hr)
    rw [Set.ncard_singleton] at h₁
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Set.sdiff_subset,by omega,?_,r,?_,by rwa [ht]⟩
    · rw [hh]
      rintro a (rfl : a = r) b (rfl : b = a)
      exact Join.self rfl
    rw [hh]; exact rfl
  obtain ⟨A,hA,hmin⟩ := Finset.exists_min_image F Set.ncard ⟨_,hf⟩
  obtain ⟨hAS,ha,h₁,y,hy,h₂⟩ := (Finset.mem_filter.mp hA).2
  have hsmall : A.ncard ≤ 2*m := by
    by_contra! hbig
    obtain ⟨x,hx,ex⟩ := Span.hit h₂ (Set.nonempty_of_ncard_ne_zero (by omega)) hy.2
    let C := Domain G A x
    have hxC : x ∈ C := Join.self hx
    have hC : C ⊆ A := fun _ hh => domain_in hh
    have hCS := hC.trans hAS
    have hR := Span.rest h₂ x
    have hcard := Set.ncard_sdiff_add_ncard_of_subset hC
    by_cases hc' : m ≤ (A \ C).ncard
    · have hU := Span.couple h₁ (Span.addOne (domainSpan (G := G)) ex hxC) hy (Set.mem_insert _ _)
      have he : (S \ A) ∪ insert y C = S \ (A \ C) := by
        ext z
        simp only [Set.mem_union,Set.mem_sdiff,Set.mem_insert_iff]
        have := @hCS z
        have := hy.1
        have := hy.2
        grind
      rw [he] at hU
      have hh := hmin (A \ C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Set.sdiff_subset.trans hAS,hc',hU,y,⟨hy.1,fun h => hy.2 h.1⟩,hR⟩)
      have ht := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hxC)
      rw [Set.ncard_singleton] at ht
      omega
    have hU := Span.couple h₁ hR hy (Set.mem_insert _ _)
    have he : (S \ A) ∪ insert y (A \ C) = S \ C := by
      ext z
      simp only [Set.mem_union,Set.mem_sdiff,Set.mem_insert_iff]
      have ht := @hC z
      have hs' := @hAS z
      have hy' := hy.1
      have hy'' := hy.2
      grind
    rw [he] at hU
    have hU' := Span.addOne hU ex.symm (show y ∈ S \ C from ⟨hy.1,fun h => hy.2 (hC h)⟩)
    have hxS := hAS hx
    have he' : insert x (S \ C) = S \ (C \ {x}) := by ext z; simp; grind
    rw [he'] at hU'
    have he'' : insert x (C \ {x}) = C := by ext z; simp; grind
    have ht := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hxC)
    rw [Set.ncard_singleton] at ht
    have hh := hmin (C \ {x}) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Set.sdiff_subset.trans hCS,by omega,hU',x,by simp [hxS],by rw [he'']; exact domainSpan⟩)
    omega
  let B := (S \ A) \ {y}
  have hB : insert y B = S \ A := by ext z; simp [B]; grind
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hAS
  have ht := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hy)
  rw [Set.ncard_singleton] at ht
  refine ⟨y,A,B,?_,?_,Set.disjoint_left.mpr (fun _ ha hb => hb.1.2 ha),h₂,
    by rwa [hB],ha,by unfold B; omega⟩
  · ext z
    have := @hAS z
    simp [B]
    grind
  exact fun h => (h.resolve_left hy.2).2 rfl

end Balance

-- Peel nonbranching roots from both arms into a central path. Each remaining nonempty arm
-- has a branching root. A larger region from the tour consists of a single narrow path.
section Spine
variable {x y z u v r : V} {S T A B U W : Set V} {l : List V} {m k : ℕ}

structure Spine (G : SimpleGraph V) (S : Set V) (x y : V) (l : List V)
    (A B : Set V) : Prop where
  rail : Rail G S x y l
  cover : S = cells l ∪ (A ∪ B)
  outer : Disjoint (cells l) (A ∪ B)
  pair : Disjoint A B
  left : Span G (insert x A)
  right : Span G (insert y B)

lemma Spine.flip (s : Spine G S x y l A B) : Spine G S y x l.reverse B A := by
  have he : cells l.reverse = cells l := by ext; simp [cells]
  exact ⟨s.rail.rev,by rw [he,Set.union_comm B,s.cover],
    by rw [he,Set.union_comm B]; exact s.outer,s.pair.symm,s.right,s.left⟩

lemma Spine.first (s : Spine G S x y l A B) : x ∈ cells l := s.rail.toStrand.start
lemma Spine.last (s : Spine G S x y l A B) : y ∈ cells l := s.rail.toStrand.finish
lemma Spine.xout (s : Spine G S x y l A B) : x ∉ A :=
  fun h => s.outer.le_bot ⟨s.first,Or.inl h⟩

lemma Spine.inA (s : Spine G S x y l A B) : A ⊆ S := by
  rw [s.cover]
  exact fun _ h => Or.inr (Or.inl h)

lemma Spine.mid (s : Spine G S x y l A B) : Span G (cells l) :=
  fun _ hu _ hv => chainJoin s.rail.chain (fun _ h => h) hu hv

lemma Spine.off (s : Spine G S x y l A B) : Span G (S \ A) := by
  have h : S \ A = cells l ∪ insert y B := by
    rw [s.cover]
    ext t
    have hn := @Set.disjoint_left.mp s.outer t
    have ht := @Set.disjoint_left.mp s.pair t
    have hy := s.last
    simp only [Set.mem_sdiff,Set.mem_union,Set.mem_insert_iff]
    grind
  rw [h]
  exact Span.couple s.mid s.right s.last (Set.mem_insert _ _)

lemma Spine.slide (s : Spine G S x y l A B) (e : G.Adj x z) (hz : z ∈ A)
    (h : ¬ Branch G x) (hs : Span G A) :
    Spine G S z y (z::l) (A \ {z}) B := by
  have hz' : z ∉ cells l := fun hh => s.outer.le_bot ⟨hh,Or.inl hz⟩
  have hyz : y ≠ z := fun he => hz' (he ▸ s.last)
  have hne : l ≠ [] := by intro hh; have := s.first; simp [hh,cells] at this
  refine ⟨⟨⟨List.nodup_cons.mpr ⟨hz',s.rail.nd⟩,rfl,?_,?_,?_⟩,?_⟩,?_,?_,
    s.pair.mono_left Set.sdiff_subset,?_,s.right⟩
  · change ([z]++l).getLast? = some y
    rw [List.getLast?_append_of_ne_nil _ hne,s.rail.last]
  · exact .cons s.rail.chain (by intro t ht; have he := Option.some.inj (s.rail.first.symm.trans ht); exact he ▸ e.symm)
  · intro t ht
    exact (List.mem_cons.mp ht).elim (fun h => h.symm ▸ s.inA hz) (fun h => s.rail.inside h)
  · intro t ht hn hn'
    rcases eq_or_ne t x with rfl|htx
    · exact h
    exact s.rail.slim _ ((List.mem_cons.mp ht).resolve_left hn) htx hn'
  · rw [s.cover]
    ext t
    simp [cells]
    grind
  · rw [Set.disjoint_left]
    rintro t ht (ha|hb)
    · exact s.outer.le_bot ⟨(List.mem_cons.mp ht).resolve_left ha.2,Or.inl ha.1⟩
    rcases List.mem_cons.mp ht with rfl|ht
    · exact s.pair.le_bot ⟨hz,hb⟩
    exact s.outer.le_bot ⟨ht,Or.inr hb⟩
  have he : insert z (A \ {z}) = A := by ext; simp; grind
  rwa [he]

variable [Fintype V]

lemma Spine.card (s : Spine G S x y l A B) :
    S.ncard = l.length + (A.ncard+B.ncard) := by
  classical
  rw [s.cover,Set.ncard_union_eq s.outer,Set.ncard_union_eq s.pair,cells_count s.rail.nd]

lemma Spine.peel (s : Spine G S x y l A B) (h : A.ncard+2 ≤ S.ncard) :
    ∃ u t U, Spine G S u y t U B ∧ U ⊆ A ∧ (U.Nonempty → Branch G u) := by
  generalize hc : A.ncard = m
  induction m using Nat.strong_induction_on generalizing x l A with
  | h m ih =>
    by_cases he : A.Nonempty → Branch G x
    · exact ⟨x,l,A,s,Set.Subset.refl _,he⟩
    push Not at he
    obtain ⟨z,hz,e⟩ := Span.hit s.left he.1 s.xout
    have hx : x ∈ S \ A := ⟨s.rail.inside s.first,s.xout⟩
    have ho := Set.ncard_sdiff_add_ncard_of_subset s.inA
    obtain ⟨w,hw,hwx⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < (S \ A).ncard by omega) x
    obtain ⟨v,hv,ev⟩ := (s.off _ hx _ hw).neighbor hwx.symm
    have hve : z ≠ v := fun h => hv.2 (h ▸ hz)
    have hs := Span.strip s.left hz (fun a ha ea =>
      (narrow he.2 e ev hve ea).resolve_right (fun h => hv.2 (h ▸ ha)))
    have st := s.slide e hz he.2 hs
    have hc' := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hz)
    rw [Set.ncard_singleton] at hc'
    obtain ⟨u,t,U,hU,hU',hb⟩ := ih _ (show (A \ {z}).ncard < m by omega)
      st (by omega) rfl
    exact ⟨u,t,U,hU,hU'.trans Set.sdiff_subset,hb⟩

lemma Span.spine (hs : Span G S) (hm : 0 < m) (hc : 3*m+1 ≤ S.ncard) :
    ∃ x y l A B, Spine G S x y l A B ∧ (A.Nonempty → Branch G x) ∧ (B.Nonempty → Branch G y) ∧
      A.ncard + m ≤ S.ncard ∧ B.ncard + m ≤ S.ncard := by
  obtain ⟨r,A,B,he,hr,hd,ha,hb,hA,hB⟩ := Span.balance hs hm hc
  have hB' : r ∈ S := he.symm ▸ Set.mem_insert _ _
  have ht : Spine G S r r [r] A B := by
    refine ⟨⟨⟨by simp,rfl,rfl,by simp,by simpa [cells] using hB'⟩,
      by simp⟩,by simpa [cells] using he,by simpa [cells] using hr,hd,ha,hb⟩
  have ht' := ht.card
  simp only [List.length_singleton] at ht'
  obtain ⟨x,l,U,hu,hua,hx⟩ := ht.peel (by omega)
  obtain ⟨y,t,W,hw,hwb,hy⟩ := hu.flip.peel (by omega)
  have hu' := Set.ncard_le_ncard hua
  have hw' := Set.ncard_le_ncard hwb
  exact ⟨_,_,_,_,_,hw.flip,hx,hy,by omega,by omega⟩

lemma NarrowEnd.rail (hs : Span G S) (hb : ∃ r ∈ S, Branch G r)
    (hn : NarrowEnd G S) (hc : 2 ≤ S.ncard) :
    ∃ x y l, Rail G S x y l ∧ Branch G x ∧ l.length = S.ncard := by
  obtain ⟨x,T,rfl,ht,he⟩ := hn
  obtain ⟨r,hr,br⟩ := hb
  obtain rfl : r = x := hr.resolve_right (fun h => he r h br)
  have hrT : r ∉ T := fun h => he r h br
  have hn' : T.Nonempty := Set.nonempty_of_ncard_ne_zero
    (by rw [Set.ncard_insert_of_notMem hrT] at hc; omega)
  obtain ⟨y,hy,e⟩ := Span.hit hs hn' hrT
  have hY : insert y (T \ {y}) = T := by ext; simp; grind
  have h₀ : Spine G (insert r T) y r [y,r] (T \ {y}) ∅ := by
    refine ⟨⟨⟨by simp [e.ne.symm],rfl,rfl,by simpa using e.symm,?_⟩,?_⟩,?_,?_,by simp,
      by rwa [hY],?_⟩
    · intro z hz
      simp [cells] at hz ⊢
      grind
    · simp
    · ext z; simp [cells]; grind
    · rw [Set.disjoint_left]
      intro z hz
      simp [cells] at hz ⊢
      grind
    intro a ha b hb
    obtain rfl : a = r := ha.resolve_right (by simp)
    obtain rfl : b = a := hb.resolve_right (by simp)
    exact .self ha
  obtain ⟨z,l,U,hu,hU,hz⟩ := h₀.peel (by have := h₀.card; simp at this; omega)
  have hem : U = ∅ := Set.not_nonempty_iff_eq_empty.mp (fun h => by
    obtain ⟨v,hv,ev⟩ := Span.hit hu.left h hu.xout
    have hz' : z ∈ insert r T := hu.rail.inside hu.first
    have hzT : z ∈ T := hz'.resolve_left (by
      intro hh
      have hlast := hu.rail.last
      have hfirst := hu.rail.first
      have hne : z ≠ r := hu.rail.toStrand.diff (by
        have hlen : 2 ≤ l.length := by
          have hc₁ := h₀.card
          have hc₂ := hu.card
          have hc₃ := Set.ncard_le_ncard hU
          simp only [List.length_cons,List.length_nil] at hc₁
          omega
        exact hlen)
      exact hne hh)
    exact he z hzT (hz h))
  have hlen := hu.flip.card
  rw [hem] at hlen
  exact ⟨_,_,_,hu.flip.rail,br,by simpa using hlen.symm⟩

end Spine

section Depot
variable {x y z r p q : V} {S T A B U W D : Set V} {l : List V} {m k h : ℕ} [Fintype V]

lemma Span.reserve (hd : Span G D) (hr : r ∈ D) (hb : Branch G r)
    (_hp : p ∉ D) (hs : 2*m ≤ D.ncard) (hm : 0 < m) :
    ∃ U ⊆ D, Span G U ∧ r ∈ U ∧ U.ncard = m ∧ ∃ q ∉ U, G.Adj r q ∧ p ≠ q := by
  obtain ⟨v,ev,hv,_⟩ := hb.other p p
  obtain ⟨w,ew,hw,hwv⟩ := hb.other p v
  have step : ∀ t, G.Adj r t → t ≠ p → m ≤ (Domain G (D \ {t}) r).ncard →
      ∃ U ⊆ D, Span G U ∧ r ∈ U ∧ U.ncard = m ∧ ∃ q ∉ U, G.Adj r q ∧ p ≠ q := by
    intro t et ht hc
    have hr' : r ∈ Domain G (D \ {t}) r := Join.self ⟨hr,et.ne⟩
    obtain ⟨U,hU,h₁,h₂,h₃⟩ := Span.seed domainSpan hr' hm hc
    exact ⟨U,fun _ h => (domain_in (hU h)).1,h₁,h₂,h₃,t,
      fun h => (domain_in (hU h)).2 rfl,et,ht.symm⟩
  have hsub : D ⊆ Domain G (D \ {w}) r ∪ Domain G (D \ {v}) r := by
    intro z hz
    exact ((hd z hz r hr).either ew ev hwv).imp Join.symm Join.symm
  have ht := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  by_cases h : m ≤ (Domain G (D \ {w}) r).ncard
  · exact step w ew hw h
  exact step v ev hv (by omega)

variable [DecidableEq V]

lemma depot (st : Stock V h k) (hd : Span G D) (hr : r ∈ D) (hb : Branch G r)
    (hs : 2*(width k+2) ≤ D.ncard) (ht : D ⊆ H)
    (ha : Span G (insert r A)) (had : Disjoint D A) (hc : A.ncard ≤ width k)
    (hx : x ∈ A) (hy : y ∈ A) (hx' : x ∉ H) (hy' : y ∉ H) :
    Loop G H (swap x y) (Fintype.card V) := by
  obtain ⟨p,hp,ep⟩ := Span.hit ha ⟨_,hx⟩ (Set.disjoint_left.mp had hr)
  have hpD := Set.disjoint_right.mp had hp
  obtain ⟨U,hU,hu,hrU,hcU,q,hq,eq,hpq⟩ := Span.reserve hd hr hb hpD hs (by omega)
  have hm := bank hu hrU ep eq (fun h => hpD (hU h)) hq hpq hc hcU
    (had.mono_left hU) ha hx hy
  have hv := (Nat.le_mul_of_pos_left (wharf (width k)+1) (by omega : 0 < 100*(k+1))).trans st.space
  exact (hm.swapMore (hU.trans ht) hx' hy').weaken (by omega)

lemma Span.smallWindow (hs : Span G S) (hk : 0 < k) (he : S.ncard = h+m)
    (hH : H ⊆ S) (hc : H.ncard = h)
    (heach : ∀ x ∈ S \ H, ∀ y ∈ S \ H, Loop G H (swap x y) (100*Fintype.card V)) :
    Window G S h k m := by
  have hf : Flex G H (S \ H) (2*k) (2*k*(100*Fintype.card V)) :=
    flex_all heach le_rfl
  exact Span.spacious hs hH hc (m := m) he.le hf (by
    rw [←Nat.mul_assoc,←Nat.add_mul,←Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega))

lemma Spine.wing (s : Spine G S x y l A B) (hs : Span G S) (st : Stock V h k)
    (hk : 0 < k) (he : S.ncard = h+m)
    (hc : A.ncard + 2*(width k+2) ≤ S.ncard) (hb : Branch G x)
    (hm : m ≤ A.ncard) (hw : m ≤ width k) :
    Window G S h k m := by
  obtain ⟨T,hT,ht,hxT,ht'⟩ := Span.seed s.left (Set.mem_insert x A) (show 0 < m+1 by omega)
    (by rw [Set.ncard_insert_of_notMem s.xout]; omega)
  let U := T \ {x}
  have hU : U ⊆ A := fun _ hz => (hT hz.1).resolve_left hz.2
  have hU' : U.ncard = m := by
    have hh := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hxT)
    rw [Set.ncard_singleton] at hh
    unfold U
    omega
  have hT' : Span G (insert x U) := by
    have h : insert x U = T := by ext z; simp [U]; grind
    rwa [h]
  have hAS := Set.ncard_sdiff_add_ncard_of_subset s.inA
  have hUS := Set.ncard_sdiff_add_ncard_of_subset (hU.trans s.inA)
  have hsub : S \ A ⊆ S \ U := fun _ h => ⟨h.1,fun hh => h.2 (hU hh)⟩
  have hd : Disjoint (S \ A) U := Set.disjoint_left.mpr (fun _ h g => h.2 (hU g))
  refine Span.smallWindow hs hk he (H := S \ U) Set.sdiff_subset (by omega) ?_
  intro u hu v hv
  have Hm : S \ (S \ U) ⊆ U := fun _ h => by by_contra hn; exact h.2 ⟨h.1,hn⟩
  exact (depot st s.off ⟨s.rail.inside s.first,s.xout⟩ hb (by omega) hsub hT' hd
    (by omega) (Hm hu) (Hm hv) hu.2 hv.2).weaken (by omega)

end Depot

-- If the middle is shorter than the number of blanks, one extra blank can be placed beside
-- a branching end. This permits a linear-cost exchange between the two wings.
section Middle
variable {x y z r p q u v : V} {S T A B U W D : Set V} {l : List V} {m k h : ℕ} [Fintype V]

omit [Fintype V] in
lemma Span.available (hs : Span G (insert x A)) (hx : x ∈ H) (hu : u ∈ A) (hu' : u ∉ H) :
    ∃ p ∈ A, p ∉ H ∧ Touch G H p := by
  have hI : (insert x A ∩ H).Nonempty := ⟨x,Or.inl rfl,hx⟩
  have hn : ¬ insert x A ⊆ insert x A ∩ H := fun h => hu' (h (Or.inr hu)).2
  obtain ⟨a,ha,p,hp,hp',e⟩ := Span.grow hs Set.inter_subset_left hI hn
  have h : p ∉ H := fun hh => hp' ⟨hp,hh⟩
  exact ⟨_,hp.resolve_left (fun he => h (he.symm ▸ hx)),h,_,ha.2,e.symm⟩

lemma Spine.mask (s : Spine G S x y l A B) (h₁ : l.length < h) (_h₂ : h ≤ S.ncard)
    (_ha : A.ncard < m) (hb : B.ncard < m) (he : S.ncard = h+m) :
    ∃ H ⊆ S, H.ncard = h ∧ Span G H ∧ cells l ⊆ H ∧ Touch G (H \ cells l) x := by
  classical
  have hc := s.card
  have h₃ : h-l.length+1 ≤ (insert x A : Set V).ncard := by
    rw [Set.ncard_insert_of_notMem s.xout]; omega
  obtain ⟨T,hT,ht,hxT,ht'⟩ := Span.seed s.left (Set.mem_insert _ _) (by omega) h₃
  have hx := s.first
  have hI : cells l ∩ T = {x} := by
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨hx,hxT⟩)
    exact fun _ h' => (hT h'.2).resolve_right (fun hh => s.outer.le_bot ⟨h'.1,Or.inl hh⟩)
  have hsize := Set.ncard_union_add_ncard_inter (cells l) T
  rw [hI,Set.ncard_singleton,cells_count s.rail.nd] at hsize
  have hs : T ⊆ S := hT.trans (Set.insert_subset (s.rail.inside hx) s.inA)
  obtain ⟨w,hw,hne⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < T.ncard by omega) x
  obtain ⟨p,hp,ep⟩ := (ht _ hxT _ hw).neighbor hne.symm
  have hp' : p ∉ cells l := fun hh => ep.ne.symm (show p ∈ ({x} : Set V) by rw [← hI]; exact ⟨hh,hp⟩)
  exact ⟨_,Set.union_subset s.rail.inside hs,by omega,Span.couple s.mid ht hx hxT,
    Set.subset_union_left,_,⟨Or.inr hp,hp'⟩,ep⟩

variable [DecidableEq V]

lemma cross_bank (ha : Span G (insert x A)) (hb : Span G (insert y B))
    (hx : x ∈ H) (hy : y ∈ H)
    (aa : ∀ u ∈ A, u ∉ H → ∀ v ∈ A, v ∉ H → Loop G H (swap u v) (Fintype.card V))
    (bb : ∀ u ∈ B, u ∉ H → ∀ v ∈ B, v ∉ H → Loop G H (swap u v) (Fintype.card V))
    (ab : ∀ p ∉ H, ∀ q ∉ H, Touch G H p → Touch G H q →
      Loop G H (swap p q) (54*Fintype.card V))
    (hu : u ∈ A) (hu' : u ∉ H) (hv : v ∈ B) (hv' : v ∉ H) :
    Loop G H (swap u v) (100*Fintype.card V) := by
  obtain ⟨p,hp,hp',ep⟩ := Span.available ha hx hu hu'
  obtain ⟨q,hq,hq',eq⟩ := Span.available hb hy hv hv'
  have h₀ := via_any (bb _ hv hv' _ hq hq') (ab p hp' q hq' ep eq)
  exact (via_any (aa _ hu hu' _ hp hp') h₀).weaken (by omega)

lemma Spine.bridge (s : Spine G S x y l A B) (hs : Span G S) (st : Stock V h k)
    (hk : 0 < k) (he : S.ncard = h+m) (hm : m ≤ width k)
    (ha : A.ncard < m) (hb : B.ncard < m) (h₁ : l.length < h)
    (h₂ : 2*(width k+2) ≤ l.length) (hx : Branch G x) (hy : Branch G y) :
    Window G S h k m := by
  obtain ⟨H,hH,hc,ht,hl,z,hz,ez⟩ := s.mask h₁ (by omega) ha hb he
  have hm' : 2*(width k+2) ≤ (cells l).ncard := by rwa [cells_count s.rail.nd]
  have hmid := s.mid
  have hxl := s.first
  have hyl := s.last
  have aa := fun u (hu : u ∈ A) (hu' : u ∉ H) v (hv : v ∈ A) (hv' : v ∉ H) =>
    depot st hmid hxl hx hm' hl s.left (s.outer.mono_right Set.subset_union_left)
      (by omega) hu hv hu' hv'
  have bb := fun u (hu : u ∈ B) (hu' : u ∉ H) v (hv : v ∈ B) (hv' : v ∉ H) =>
    depot st hmid hyl hy hm' hl s.right (s.outer.mono_right Set.subset_union_right)
      (by omega) hu hv hu' hv'
  obtain ⟨v,hv,hne⟩ := Set.exists_ne_of_one_lt_ncard (show 1 < (cells l).ncard by omega) x
  obtain ⟨w,hw,ew⟩ := (hmid _ hxl _ hv).neighbor hne.symm
  have hwz : w ≠ z := fun hh => hz.2 (hh ▸ hw)
  obtain ⟨t,et,htw,htz⟩ := hx.other w z
  have ab : ∀ p ∉ H, ∀ q ∉ H, Touch G H p → Touch G H q →
      Loop G H (swap p q) (54*Fintype.card V) := by
    intro p hp q hq ep eq
    have hsize := Set.ncard_le_ncard (Set.subset_univ H)
    rw [Set.ncard_univ,Nat.card_eq_fintype_card] at hsize
    have hpos := st.cheap.2
    exact (viaFork ht hp hq ep eq (hl hxl) (hl hw) hz.1 ew ez hwz et htw htz).weaken
      (by unfold localCost forkCost; omega)
  have sub : S \ H ⊆ A ∪ B := fun _ h' => (show _ ∈ cells l ∪ (A ∪ B) by
    rw [← s.cover]; exact h'.1).resolve_left (fun hh => h'.2 (hl hh))
  refine Span.smallWindow hs hk he hH hc ?_
  intro u hu v hv
  rcases sub hu with h|h <;> rcases sub hv with h'|h'
  · exact (aa _ h hu.2 _ h' hv.2).weaken (by omega)
  · exact cross_bank s.left s.right (hl hxl) (hl hyl) aa bb ab h hu.2 h' hv.2
  · rw [swap_comm]
    exact cross_bank s.left s.right (hl hxl) (hl hyl) aa bb ab h' hv.2 h hu.2
  exact (bb _ h hu.2 _ h' hv.2).weaken (by omega)

end Middle

section Facilities
variable {x y z r p q u v : V} {S T A B U W D : Set V} {l : List V} {m k h : ℕ} [Fintype V]

omit [Fintype V] in
lemma Spine.ends (s : Spine G S x y l A B) (hb : ∃ z ∈ S, Branch G z)
    (hx : A.Nonempty → Branch G x) (hy : B.Nonempty → Branch G y) :
    Branch G x ∨ Branch G y := by
  obtain ⟨z,hz,bz⟩ := hb
  rw [s.cover] at hz
  rcases hz with hl|ha|hb
  · rcases eq_or_ne z x with rfl|hn
    · exact Or.inl bz
    rcases eq_or_ne z y with rfl|hn'
    · exact Or.inr bz
    exact (s.rail.slim _ hl hn hn' bz).elim
  · exact Or.inl (hx ⟨_,ha⟩)
  exact Or.inr (hy ⟨_,hb⟩)

lemma Spine.cycleCase [DecidableEq V] (s : Spine G S x y l A B)
    (st : Stock V h k) (hp : (puzzle G n).Connected) (hn : 0 < n)
    (hc : h+n = Fintype.card V) (hs : Span G S) (he : S.ncard = h+m)
    (hw : m ≤ width k) (ha : A.ncard < m) (h₁ : h ≤ l.length) (hx : Branch G x) :
    Window G S h k m := by
  have hh := st.ample
  refine s.rail.window st hp hn hc (by omega) (by omega) hx hs he h₁ ?_
  intro h
  have ht := s.card
  have hy : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨z,hz,e⟩ := Span.hit s.right hy s.flip.xout
  exact ⟨z,fun h => s.outer.le_bot ⟨h,Or.inr hz⟩,e⟩

lemma small_window (st : Stock V h k) (hp : (puzzle G n).Connected) (hn : 0 < n)
    (hc : h+n = Fintype.card V) (hk : 0 < k) (hs : Span G S) (hb : ∃ z ∈ S, Branch G z)
    (he : S.ncard = h+m) (hm : 0 < m) (hw : m ≤ width k) :
    Window G S h k m := by
  classical
  have hh := st.ample
  obtain ⟨x,y,l,A,B,s,hx,hy,hA,hB⟩ := Span.spine hs
    (show 0 < 2*(width k+2) by omega) (by omega)
  by_cases ha : m ≤ A.ncard
  · exact s.wing hs st hk he hA (hx (Set.nonempty_of_ncard_ne_zero (by omega))) ha hw
  by_cases hb' : m ≤ B.ncard
  · exact s.flip.wing hs st hk he hB (hy (Set.nonempty_of_ncard_ne_zero (by omega))) hb' hw
  have ht := s.card
  by_cases hl : l.length < h
  · exact s.bridge hs st hk he hw (by omega) (by omega) hl (by omega)
      (hx (Set.nonempty_of_ncard_ne_zero (by omega))) (hy (Set.nonempty_of_ncard_ne_zero (by omega)))
  rcases s.ends hb hx hy with h|h
  · exact s.cycleCase st hp hn hc hs he hw (by omega) (by omega) h
  exact s.flip.cycleCase st hp hn hc hs he hw (by omega) (by rw [List.length_reverse]; omega) h

lemma Stock.facilities (st : Stock V h k) (hp : (puzzle G n).Connected) (hn : 0 < n)
    (hc : h+n = Fintype.card V) (hk : 0 < k) : Facilities G h k := by
  classical
  intro S hs hb m he hm hcase
  have hh := st.ample
  rcases hcase with hw|h'
  · exact small_window st hp hn hc hk hs hb he (by omega) (by unfold width; omega)
  obtain ⟨x,y,l,r,hx,hl⟩ := NarrowEnd.rail hs hb h' (by omega)
  exact r.window st hp hn hc (by omega) (by omega) hx hs he (by omega) (by intro; omega)

end Facilities

section Straight
variable [Fintype V] [DecidableEq V]

lemma unbranched (hg : G.Connected) (hp : (puzzle G n).Connected) (hn : 2 ≤ n)
    (hN : 4 ≤ Fintype.card V) (h : ∀ r, ¬ Branch G r) : ∃ l, Linear G l 0 ∧ margin 0 ≤ l.length := by
  classical
  have hS : 3*1+1 ≤ (Set.univ : Set V).ncard := by simpa using hN
  obtain ⟨x,y,l,A,B,s,ha,hb,_,_⟩ := Span.spine (fullSpan hg) (by decide : 0 < 1) hS
  have hA := Set.not_nonempty_iff_eq_empty.mp (fun hh => h x (ha hh))
  have hB := Set.not_nonempty_iff_eq_empty.mp (fun hh => h y (hb hh))
  have hl := s.card
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,hA,hB,Set.ncard_empty] at hl
  have hall : (Set.univ : Set V) = cells l := by simpa [hA,hB] using s.cover
  have all : ∀ z, z ∈ l := fun z => show z ∈ cells l by rw [← hall]; exact Set.mem_univ _
  have R := s.rail
  have r := R.toStrand
  have hne := r.diff (by omega)
  have e : G.Adj x y := by
    by_contra he
    obtain ⟨h₀,h₁⟩ := r.zero_last hne
    obtain ⟨a,_,_,ha⟩ := R.rev.inside_one hne.symm
    have ht : Levels G l.idxOf (l.length-2) := by
      constructor
      · intro u v e
        rcases eq_or_ne u x with rfl|hux
        · omega
        obtain ⟨p,hp',ep,hp''⟩ := r.prev hne (all u) hux
        rcases eq_or_ne u y with rfl|huy
        · have hv := ha v (List.mem_reverse.mpr (all v)) e (fun h => he (h ▸ e.symm))
          have hp := ha p (List.mem_reverse.mpr hp') ep (fun h => he (h ▸ ep.symm))
          rw [hv,←hp]
          omega
        obtain ⟨q,_,eq,hq⟩ := r.next hne (all u) huy
        have hne' : p ≠ q := by rintro rfl; omega
        rcases narrow (h u) ep eq hne' e with rfl|rfl <;> omega
      exact fun a b _ _ he => idx_same (all a) (all b) he
    exact ht.impossible hp (by omega) (by omega) h₀ (v := y) (by omega)
  have hbelt : Belt G l := by
    obtain ⟨p,he⟩ := r.middle hne
    have h₁ := r.nd
    have h₂ := r.chain
    rw [he] at h₁ h₂ ⊢
    exact belt_of_arcs (q := []) h₁ h₂ (List.isChain_pair.mpr e.symm)
  have no : ∀ z i, ¬ Marks G l z i := fun z _ hz => hz.out (all z)
  refine ⟨l,⟨⟨hbelt,by rw [←hall]; simp,?_,fun _ _ _ h => (no _ _ h).elim⟩,
    fun _ _ _ h => (no _ _ h).elim⟩,by unfold margin cap; omega⟩
  intro u hu v hv e' hlt
  obtain ⟨h₀,h₁⟩ := r.zero_last hne
  have hu' : u ≠ y := by
    intro he
    have := List.idxOf_lt_length_of_mem hv
    rw [he] at hlt
    omega
  obtain ⟨q,hq,eq,hq'⟩ := r.next hne hu hu'
  unfold Close
  rcases eq_or_ne u x with rfl|hux
  · rcases eq_or_ne v y with rfl|hvy
    · exact Or.inr (by omega)
    obtain ⟨a,_,_,ha⟩ := R.inside_one hne
    have hqy : q ≠ y := by rintro rfl; omega
    have he := (ha _ hv e' hvy).trans (ha _ hq eq hqy).symm
    rw [he]
    omega
  obtain ⟨p,_,ep,hp'⟩ := r.prev hne hu hux
  have hne' : p ≠ q := by rintro rfl; omega
  rcases narrow (h u) ep eq hne' e' with rfl|rfl <;> omega

end Straight

section Few
variable [Fintype V] {k m r : ℕ}

lemma by_mask (hg : G.Connected) (hc : H.ncard+n = Fintype.card V)
    (h : ∀ f g : Fin n ↪ V, Clear H f → Clear H g → Reach G f g d) :
    (puzzle G n).diam ≤ 2*(Fintype.card V)^2 + d := by
  have hd : (puzzle G n).ediam ≤ ((2*(Fintype.card V)^2 + d : ℕ) : ℕ∞) := by
    apply ediam_le_of_edist_le
    intro f g
    obtain ⟨f',hf,hf'⟩ := clearMask hg hc f
    obtain ⟨g',hg,hg'⟩ := clearMask hg hc g
    refine ((hf.trans (h f' g' hf' hg')).trans hg.symm).weaken ?_
    have he := Nat.mul_le_mul_right (Fintype.card V) (show H.ncard ≤ Fintype.card V by omega)
    rw [sq]
    omega
  have he := ENat.toNat_le_toNat hd (ENat.natCast_ne_top _)
  rw [ENat.toNat_natCast] at he
  exact he

lemma tiny (hg : G.Connected) (hn : n ≤ 1) (hc : n ≤ Fintype.card V) :
    (puzzle G n).diam ≤ 2*(Fintype.card V)^2 := by
  classical
  obtain ⟨H,_,hh⟩ := Set.exists_subset_card_eq
    (show Fintype.card V-n ≤ (Set.univ : Set V).ncard by
      rw [Set.ncard_univ,Nat.card_eq_fintype_card]; omega)
  refine by_mask (H := H) (d := 0) hg (by omega) ?_
  intro f g hf hg'
  have e : f = g := by
    ext i
    by_contra h
    have ht := Set.ncard_compl_add_ncard H
    rw [Nat.card_eq_fintype_card] at ht
    have h₀ := Set.ncard_le_ncard
      (show ({f i,g i} : Set V) ⊆ Hᶜ from Set.insert_subset (hf i) (Set.singleton_subset_iff.mpr (hg' i)))
    rw [Set.ncard_pair h] at h₀
    omega
  subst g
  exact Reach.refl _

omit [Fintype V] in
lemma Flex.solve [DecidableEq V] (ff : Flex G H Hᶜ m d) (hm : 0 < m)
    (hf : Clear H f) (hg : Clear H g) :
    Reach G f g ((wrong f g).card * d) := by
  generalize he : (wrong f g).card = l
  induction l using Nat.strong_induction_on generalizing f with
  | h l ih =>
    rcases (wrong f g).eq_empty_or_nonempty with h|⟨i,hi⟩
    · have heq : f = g := by
        ext j
        by_contra hne
        have hh : j ∈ wrong f g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne⟩
        rw [h] at hh
        exact Finset.notMem_empty j hh
      subst g
      exact (Reach.refl _).weaken (Nat.zero_le _)
    have ht : Offer G H {i} f g d :=
      ff (by rw [Finset.card_singleton]; exact hm) f.injective.injOn g.injective.injOn
        (by simpa [Sep] using (Finset.mem_filter.mp hi).2)
        (fun j _ => hf j) (fun j _ => hg j)
    obtain ⟨σ,hσ,hs⟩ := ht
    have h₁ := correct (Finset.singleton_subset_iff.mpr hi) hs
    rw [Finset.card_singleton,he] at h₁
    have h₂ := ih _ h₁ (hσ.clear hf) rfl
    apply ((hσ.moves _ hf).trans h₂).weaken
    have h₃ := Nat.mul_le_mul_right d h₁
    rw [Nat.succ_mul,Nat.add_comm] at h₃
    exact h₃

lemma Flex.upper (ff : Flex G H Hᶜ m d) (hm : 0 < m) (hg : G.Connected)
    (hc : H.ncard+n = Fintype.card V) :
    (puzzle G n).diam ≤ 2*(Fintype.card V)^2 + n*d := by
  classical
  apply by_mask hg hc
  intro f g hf hg'
  exact (ff.solve hm hf hg').weaken
    (Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ (wrong f g)))

lemma Slow.notTiny (s : Slow G n k) (hg : G.Connected) (hk : k ≤ Fintype.card V)
    (hn : n ≤ Fintype.card V) : 2 ≤ n := by
  by_contra! hc
  apply (not_le.mpr s)
  calc
    _ ≤ Fintype.card V*(2*(Fintype.card V)^2) := Nat.mul_le_mul hk (tiny hg (by omega) hn)
    _ = 2*(Fintype.card V)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

lemma Slow.few (s : Slow G n k) (hg : G.Connected)
    (hk : k ≤ Fintype.card V) (hsmall : 42000*m*m ≤ Fintype.card V)
    (hf : Flex G H Hᶜ (2*m) (1000*(m+n)*Fintype.card V)) (hm : 0 < m)
    (hc : H.ncard+n = Fintype.card V) (hn : n < 6*m) : False := by
  let N := Fintype.card V
  have h₁ : n*(1000*(m+n)*N) ≤ N^2 := by
    calc
      _ ≤ 6*m*(1000*(m+6*m)*N) := by gcongr
      _ = (42000*m*m)*N := by ring
      _ ≤ N*N := Nat.mul_le_mul_right _ hsmall
      _ = _ := (sq _).symm
  have h₂ := hf.upper (by omega) hg hc
  apply (not_le.mpr s)
  calc
    _ ≤ N*(2*N^2 + N^2) := Nat.mul_le_mul hk (h₂.trans (Nat.add_le_add_left h₁ _))
    _ = 3*N^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end Few

-- Take batches of size 150 times the lower-bound parameter to absorb the absolute constant
-- in the many-blank estimate. For a sufficiently large board the remaining cases are
-- bounded blanks or an ordinary cycle.
section Finish
variable [Fintype V] {r : V} {m k h : ℕ}

lemma Slow.many (s : Slow G n k) (hk : 0 < k) (hg : G.Connected)
    (hp : (puzzle G n).Connected) (hb : Branch G r) (hn : 0 < n)
    (hc : h+n = Fintype.card V) (hm : m = k*150)
    (st : Stock V h m) (hsize : m+m*overhead m ≤ Fintype.card V)
    (hsmall : 42000*m*m ≤ Fintype.card V) : False := by
  have hm' : 0 < m := by omega
  by_cases hn' : n < 6*m
  · have he : (Set.univ : Set V).ncard = h+n := by
      rw [Set.ncard_univ,Nat.card_eq_fintype_card,hc]
    have hw := small_window st hp hn hc hm' (fullSpan hg)
      ⟨r,Set.mem_univ r,hb⟩ he hn (by unfold width; omega)
    obtain ⟨H,hH,hh⟩ := Set.exists_subset_card_eq (show h ≤ (Set.univ : Set V).ncard by omega)
    have hf : Flex G H Hᶜ (2*m) (1000*(m+n)*Fintype.card V) := by
      rw [show Hᶜ = (Set.univ : Set V) \ H by ext; simp]
      exact @hw H hH hh
    exact s.few hg (by omega) hsmall hf hm' (by omega) hn'
  obtain ⟨H,hh,hf⟩ := Facilities.global (st.facilities hp hn hc hm') hm' hb hg (by omega)
  have ht := Set.ncard_compl_add_ncard H
  rw [Nat.card_eq_fintype_card] at ht
  let c : Cover G H Bool m (60000*(Fintype.card V)^2) :=
    ⟨fun _ => Hᶜ,fun _ => true,fun _ h => h,fun _ => @hf,
      fun _ _ => by rw [Set.inter_self]; omega⟩
  exact s.split hg (by omega) hk (by decide : 0 < 150) hm hsize c (by norm_num)

omit [Fintype V] in
lemma Assembled.more {N : ℕ} {G : SimpleGraph (Fin N)} (p : Assembled G a) (h : a ≤ b) :
    Assembled G b := by
  obtain ⟨r,c,f,hc,hf⟩ := p
  exact ⟨r,c,f,by omega,hf⟩

def threshold (k : ℕ) :=
  let m := k*150
  4 + k + boundedSize (stocked m) k + m + m*overhead m + 42000*m*m

def bound (k : ℕ) :=
  let D := cutSize (stocked (k*150)) k
  defect D k + cap (defect D k)

omit [Fintype V] in
lemma finiteResult {N : ℕ} {G : SimpleGraph (Fin N)} {c : ℝ}
    (hk : 0 < k) (hkc : (2500 : ℝ) < k*c) (hN : threshold k ≤ N)
    (hn : n+2 ≤ N) (hg : G.Connected) (hp : (puzzle G n).Connected)
    (hl : c * (N : ℝ)^3 ≤ ((puzzle G n).diam : ℝ)) :
    Assembled G (bound k) := by
  simp only [threshold] at hN
  have s := slow_of_cubic hkc (by omega) hl
  have hn' := s.notTiny hg (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)
  by_cases hh : N ≤ n + stocked (k*150)
  · exact boundedFinite s hg hk hn hh hp (by omega)
  by_cases hb : ∃ r, Branch G r
  · obtain ⟨r,hr⟩ := hb
    have st : Stock (Fin N) (N-n) (k*150) := by
      unfold stocked at hh
      constructor
      · omega
      rw [Fintype.card_fin]
      omega
    exact (s.many hk hg hp hr (by omega) (by rw [Fintype.card_fin]; omega) rfl st
      (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; omega)).elim
  obtain ⟨l,h,ht⟩ := unbranched hg hp hn' (by rw [Fintype.card_fin]; omega) (not_exists.mp hb)
  exact (assemble hg h ht).more (Nat.zero_le _)

lemma family (N n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (N i)))
    (hN : Tendsto N atTop atTop)
    (hgood : ∀ᶠ i in atTop, n i + 2 ≤ N i ∧ (G i).Connected ∧ (puzzle (G i) (n i)).Connected)
    (hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c * (N i : ℝ)^3 ≤ ((puzzle (G i) (n i)).diam : ℝ)) :
    ∃ K : ℕ, ∀ᶠ i in atTop, Assembled (G i) K := by
  obtain ⟨c,hc,hc'⟩ := hlow
  obtain ⟨k,hk⟩ := exists_nat_gt (2500/c)
  have hpos : 0 < k := by
    have : (0 : ℝ) < k := (by positivity : (0 : ℝ) < 2500/c).trans hk
    exact_mod_cast this
  refine ⟨bound k,?_⟩
  filter_upwards [hgood,hc',hN.eventually (eventually_ge_atTop (threshold k))]
    with i hi hl hsize
  obtain ⟨hn,hg,hp⟩ := hi
  exact finiteResult hpos ((div_lt_iff₀ hc).mp hk) hsize hn hg hp hl

end Finish
end PMP

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_20550.main := by
  intro N n G hN hg hd
  obtain ⟨c,_,hc,_,h⟩ := hd
  apply PMP.family N n G hN
  · filter_upwards [hg] with k hi
    exact ⟨hi.1,hi.2.1,hi.2.2.2⟩
  exact ⟨c,hc,h.mono fun _ h => h.1⟩
