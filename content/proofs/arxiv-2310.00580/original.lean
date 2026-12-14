import OMAStatements.S_arxiv_2310_00580

open Finset OMA.S_arxiv_2310_00580

private lemma q1 (u : Vertex) (m n : ℕ) :
    pile u (m+n) = pile u m + pile u n := by
  ext v
  by_cases h : v = u <;> simp [pile,h]

private lemma q2 {M : Type*} [AddCommMonoid M] {A : Finset ℕ} {i : ℕ}
    (hi : i ∉ A) (g : Finset ℕ → M) :
    ∑ x ∈ (insert i A).powerset, g x =
      (∑ x ∈ A.powerset, g x) + ∑ x ∈ A.powerset, g (insert i x) := by
  rw [powerset_insert, sum_union]
  · congr 1
    apply sum_image
    intro x hx y hy h
    have hx' : i ∉ x := fun h => hi (mem_powerset.mp hx h)
    have hy' : i ∉ y := fun h => hi (mem_powerset.mp hy h)
    simpa [hx',hy'] using congrArg (fun s : Finset ℕ => s.erase i) h
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    exact hi (mem_powerset.mp hx (mem_insert_self _ _))

private lemma q3 {D r : Finset ℕ} {ι : Type*} (s : Finset ι) (a b : ι → Config)
    (h : ∀ x ∈ s, Can D r (a x) (b x)) : Can D r (∑ x ∈ s, a x) (∑ x ∈ s, b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Can.keep (D := D) (r := r) (a := 0) le_rfl)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun x hx => h x (mem_insert_of_mem hx))

private lemma q4 {D r : Finset ℕ} {u v : Vertex} (e : Edge D r u v) (k : ℕ) :
    Can D r (pile u (2*k)) (pile v k) := by
  induction k with
  | zero => have hp (x : Vertex) : pile x 0 = 0 := by ext; simp [pile]
            simp only [Nat.mul_zero, hp]
            exact Can.keep le_rfl
  | succ k ih =>
    rw [Nat.mul_succ, q1, q1]
    exact ih.add (Can.move e)

private def q5 (A : Finset ℕ) (c : Finset ℕ → ℕ) := ∑ x ∈ A.powerset, c x
private def q6 (n : ℕ) := (n+1)/2

private def q7 (D r A : Finset ℕ) (f : Finset ℕ → Vertex) :=
  ∀ (x : Finset ℕ), x ⊆ A → ∀ i ∈ A, i ∉ x → Edge D r (f (insert i x)) (f x)

private lemma q8 {D r A : Finset ℕ} {i : ℕ} {f}
    (H : q7 D r (insert i A) f) : q7 D r A f :=
  fun x hx j hj h => H x (hx.trans (subset_insert _ _)) j (mem_insert_of_mem hj) h

private lemma q9 {D r A : Finset ℕ} {i : ℕ} {f} (hi : i ∉ A)
    (H : q7 D r (insert i A) f) : q7 D r A (fun x => f (insert i x)) := by
  intro x hx j hj hjx
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  simpa only [insert_comm j i] using
    H (insert i x) (insert_subset_insert i hx) j (mem_insert_of_mem hj)
      (show j ∉ insert i x by simp [hji,hjx])

private lemma q10 {D r A : Finset ℕ} {i : ℕ} {f} (hi : i ∉ A)
    (H : q7 D r (insert i A) f) (x : Finset ℕ) (hx : x ∈ A.powerset) :
    Edge D r (f (insert i x)) (f x) :=
  H x ((mem_powerset.mp hx).trans (subset_insert _ _)) i (mem_insert_self _ _)
    (fun h => hi (mem_powerset.mp hx h))

private lemma q11 {D r : Finset ℕ} {u v : Vertex} (e : Edge D r v u)
    (a b t : ℕ) (ht : t ≤ b/2) :
    Can D r (pile u a + pile v b) (pile u (a+t) + pile v (b-2*t)) := by
  have h := (Can.keep (D := D) (r := r) (a := pile u a) le_rfl).add
    ((q4 e t).add (Can.keep (a := pile v (b-2*t)) le_rfl))
  rw [← q1, show 2*t+(b-2*t)=b by omega] at h
  simpa only [q1, add_assoc] using h

private lemma q12 {D r A : Finset ℕ} {i : ℕ} {f} (hi : i ∉ A)
    (H : q7 D r (insert i A) f) (c t : Finset ℕ → ℕ)
    (ht : ∀ x ∈ A.powerset, t x ≤ c (insert i x)/2) :
    Can D r (face (insert i A) f c)
      (face A f (fun x => c x+t x) +
       face A (fun x => f (insert i x)) (fun x => c (insert i x)-2*t x)) := by
  unfold face
  rw [q2 hi, ← sum_add_distrib, ← sum_add_distrib]
  exact q3 _ _ _ fun x hx => q11 (q10 hi H x hx) _ _ _ (ht x hx)

private lemma q13 {D r} {a b a' : Config} (h : Can D r a a') :
    Can D r (a+b) a' := (Can.keep (show a ≤ a+b from le_self_add)).trans h

private lemma q14 {D r} {a b b' : Config} (h : Can D r b b') :
    Can D r (a+b) b' := (Can.keep (show b ≤ a+b from le_add_self)).trans h

private lemma q15 (s : Finset (Finset ℕ)) (b : Finset ℕ → ℕ) (k : ℕ)
    (hk : k ≤ ∑ x ∈ s, b x) :
    ∃ t : Finset ℕ → ℕ, (∀ x ∈ s, t x ≤ b x) ∧ ∑ x ∈ s, t x = k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => exact ⟨fun _ => 0, by simp, by simpa using (Nat.eq_zero_of_le_zero (by simpa using hk)).symm⟩
  | @insert a s ha ih =>
    rw [sum_insert ha] at hk
    obtain ⟨t, ht, he⟩ := ih (k-b a) (by omega)
    refine ⟨Function.update t a (min k (b a)), ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hx ha)] using ht x hx
    · rw [sum_insert ha, Function.update_self]
      have h : ∑ x ∈ s, Function.update t a (min k (b a)) x = ∑ x ∈ s, t x :=
        sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx ha) _ _
      rw [h,he]
      omega

private lemma q16 {A : Finset ℕ} {a b : Finset ℕ → ℕ}
    (h : ∀ x ∈ A.powerset, a x ≤ b x) : q5 A a ≤ q5 A b := sum_le_sum h

private lemma q17 (A : Finset ℕ) (a b : Finset ℕ → ℕ) :
    q5 A (fun x => a x + b x) = q5 A a + q5 A b := sum_add_distrib

private lemma q18 {A : Finset ℕ} {i : ℕ} (hi : i ∉ A) (c : Finset ℕ → ℕ) :
    q5 (insert i A) c = q5 A c + q5 A (fun x => c (insert i x)) := q2 hi c

private lemma q19 {v : Vertex} {a b : ℕ} (h : a ≤ b) : pile v a ≤ pile v b := by
  intro u
  by_cases e : u = v <;> simp [pile,e,h]

private lemma q20 (A : Finset ℕ) (c : Finset ℕ → ℕ) :
    q5 A (fun x => c x / 2) + q5 A (fun x => q6 (c x)) = q5 A c := by
  rw [← q17]
  apply sum_congr rfl
  intro x _
  dsimp [q6]
  omega

private lemma q21 (A : Finset ℕ) (c : Finset ℕ → ℕ) :
    q5 A (fun x => q6 (c x)) ≤ q5 A (fun x => c x / 2) + 2^A.card := by
  have h : q5 A (fun x => q6 (c x)) ≤ q5 A (fun x => c x/2+1) :=
    q16 fun x _ => by dsimp [q6]; omega
  simpa [q5,sum_add_distrib] using h

private lemma q22 {D r : Finset ℕ} (A : Finset ℕ) :
    ∀ f : Finset ℕ → Vertex, q7 D r A f → ∀ c : Finset ℕ → ℕ,
      (2^A.card ≤ q5 A c → Can D r (face A f c) (pile (f ∅) 1)) ∧
      (2^A.card < q5 A (fun x => q6 (c x)) → Can D r (face A f c) (pile (f ∅) 2)) := by
  induction A using Finset.induction_on with
  | empty =>
    intro f H c
    simp [q5,face,q6]
    constructor <;> intro h <;> apply Can.keep <;> apply q19 <;> omega
  | @insert i A hi ih =>
    intro f H c
    let b := fun x : Finset ℕ => c (insert i x)
    let g := fun x : Finset ℕ => f (insert i x)
    let M := 2^A.card
    have hl := q8 H
    have hu : q7 D r A g := q9 hi H
    have edge : Edge D r (g ∅) (f ∅) := q10 hi H ∅ (by simp)
    have split : face (insert i A) f c = face A f c + face A g b := q2 hi _
    have eh : q5 A (fun x => q6 (c x)) ≤ q5 A c := q16 fun x _ => by
      dsimp [q6]; omega
    have j := q20 A b
    have rnd := q21 A b
    rw [card_insert_of_notMem hi, pow_succ, q18 hi, q18 hi]
    change (M*2 ≤ q5 A c + q5 A b → _) ∧
      (M*2 < q5 A (fun x => q6 (c x)) + q5 A (fun x => q6 (b x)) → _)
    constructor
    · intro ht
      by_cases hb : M < q5 A (fun x => q6 (b x))
      · rw [split]
        exact q14 (((ih g hu b).2 hb).trans (Can.move edge))
      · have tr := q12 hi H c (fun x => b x / 2) (fun _ _ => le_rfl)
        apply tr.trans
        apply q13
        apply (ih f hl _).1
        rw [q17]
        change M ≤ _
        omega
    · intro ht
      by_cases hc : M < q5 A (fun x => q6 (c x))
      · rw [split]
        exact q13 ((ih f hl c).2 hc)
      · let k := M - q5 A c
        have hk : k ≤ q5 A (fun x => b x/2) := by
          change q5 A (fun x => q6 (b x)) ≤ q5 A (fun x => b x/2) + M at rnd
          dsimp [k]; omega
        obtain ⟨t,hb,hs⟩ := q15 A.powerset (fun x => b x/2) k hk
        change q5 A t = k at hs
        have tr := q12 hi H c t hb
        let rem := fun x => b x - 2*t x
        have eqr : q5 A (fun x => q6 (rem x)) + q5 A t =
            q5 A (fun x => q6 (b x)) := by
          rw [← q17]
          apply sum_congr rfl
          intro x hx
          have := hb x hx
          dsimp [rem,q6]
          omega
        have h1 := (ih f hl (fun x => c x + t x)).1 (by
          rw [q17,hs]; change M ≤ q5 A c + (M - q5 A c); omega)
        have h2 := (ih g hu rem).2 (by change M < _; dsimp [k] at hs; omega)
        have h := h1.add (h2.trans (Can.move edge))
        rw [← q1] at h
        exact tr.trans h

private def contribution (i : ℕ) (x : Finset ℕ) (m : ℕ) : ℚ :=
  if i ∈ x then ((m/2 : ℕ) : ℚ) / x.card else (m : ℚ)/(x.card+1)

private lemma q23 {A : Finset ℕ} {i : ℕ} (hi : i ∈ A)
    (c : Finset ℕ → ℕ) :
    weight (A.erase i) (fun x => c x + c (insert i x)/2) =
    ∑ x ∈ A.powerset, contribution i x (c x) := by
  let B := A.erase i
  have hn : i ∉ B := notMem_erase _ _
  have he : insert i B = A := insert_erase hi
  change weight B _ = _
  conv_rhs => rw [← he, q2 hn, ← sum_add_distrib]
  unfold weight
  apply sum_congr rfl
  intro x hx
  have hix : i ∉ x := fun h => hn (mem_powerset.mp hx h)
  simp [contribution,hix,card_insert_of_notMem hix,add_div]

private lemma q24 {A x : Finset ℕ} (hx : x ⊆ A) (m : ℕ)
    (hz : x = ∅ → m ≤ 1) :
    (∑ i ∈ A, contribution i x m) + (q6 m : ℚ) =
    ((A.card : ℚ)+1) * ((m : ℚ)/(x.card+1)) := by
  rw [← sum_sdiff hx]
  have hnear : (∑ i ∈ A \ x, contribution i x m) =
      ((A \ x).card : ℚ) * ((m : ℚ)/(x.card+1)) := by
    calc
      _ = ∑ _i ∈ A \ x, (m : ℚ)/(x.card+1) :=
        sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
      _ = _ := by simp
  have hfar : (∑ i ∈ x, contribution i x m) =
      (x.card : ℚ)*(((m/2 : ℕ) : ℚ)/x.card) := by
    calc
      _ = ∑ _i ∈ x, ((m/2 : ℕ) : ℚ)/x.card :=
        sum_congr rfl fun i hi => if_pos hi
      _ = _ := by simp
  rw [hnear,hfar,card_sdiff_of_subset hx,Nat.cast_sub (card_le_card hx)]
  by_cases h : x = ∅
  · subst x
    have hh : q6 m = m := by have := hz rfl; dsimp [q6]; omega
    simp [hh]; ring
  · have hn : (x.card : ℚ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    have hp : (x.card : ℚ) + 1 ≠ 0 := by positivity
    have hh : ((m/2 : ℕ) : ℚ) + (q6 m : ℚ) = m := by
      exact_mod_cast (show m/2+q6 m=m by dsimp [q6]; omega)
    rw [← hh]
    field_simp
    <;> ring

private lemma q25 (A : Finset ℕ) (c : Finset ℕ → ℕ) (hz : c ∅ ≤ 1) :
    (∑ i ∈ A, weight (A.erase i) (fun x => c x + c (insert i x)/2)) +
      (q5 A (fun x => q6 (c x)) : ℚ) =
      ((A.card : ℚ)+1) * weight A c := by
  rw [sum_congr rfl fun i hi => q23 hi c, sum_comm]
  unfold q5 weight
  push_cast
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro x hx
  exact q24 (mem_powerset.mp hx) (c x) (fun h => h ▸ hz)

private lemma q26 {D r A : Finset ℕ} {f : Finset ℕ → Vertex}
    {c : Finset ℕ → ℕ} (t : ℕ) (h : t ≤ c ∅) :
    Can D r (face A f c) (pile (f ∅) t) := by
  apply Can.keep
  exact (q19 h).trans (single_le_sum (f := fun x => pile (f x) (c x))
    (fun _ _ => zero_le) (by simp : ∅ ∈ A.powerset))

private lemma q27 {D r : Finset ℕ} (A : Finset ℕ) :
    ∀ f : Finset ℕ → Vertex, q7 D r A f → ∀ c : Finset ℕ → ℕ,
      ¬ Can D r (face A f c) (pile (f ∅) 2) →
      weight A c ≤ weight A (fun _ => 1) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro f H c h
    have hz : c ∅ ≤ 1 := by
      by_contra! he
      exact h (q26 2 he)
    have hu : q5 A (fun x => q6 (c x)) ≤ 2^A.card := by
      by_contra! he
      exact h ((q22 A f H c).2 he)
    have hf : ∀ i ∈ A, weight (A.erase i) (fun x => c x + c (insert i x)/2) ≤
        weight (A.erase i) (fun _ => 1) := by
      intro i hi
      let B := A.erase i
      have hn : i ∉ B := notMem_erase _ _
      have he : insert i B = A := insert_erase hi
      have HH : q7 D r (insert i B) f := he.symm ▸ H
      apply ih B (erase_ssubset hi) f (q8 HH) _
      intro hc
      apply h
      have tr := q12 hn HH c (fun x => c (insert i x)/2) (fun _ _ => le_rfl)
      rw [he] at tr
      exact tr.trans (q13 hc)
    have ha := q25 A c hz
    have hb := q25 A (fun _ => 1) (by decide)
    have hs := sum_le_sum hf
    have ht : (q5 A (fun x => q6 (c x)) : ℚ) ≤ (2:ℚ)^A.card := by exact_mod_cast hu
    simp [q5,q6] at hb
    apply le_of_mul_le_mul_left (a := (A.card : ℚ)+1) _ (by positivity)
    linarith only [ha,hb,hs,ht]

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_00580.main := by
  intro n hn r hr c m h
  let D := range (n-1)
  have H : q7 D r D (cubeVertex r) := by
    intro x hx i hi hix
    exact Or.inr (Or.inr ⟨x,hx,i,hi,hix,Or.inr ⟨rfl,rfl⟩⟩)
  apply q27 D _ H c
  intro hc
  apply h
  apply q13
  apply hc.trans
  apply Can.move
  exact Or.inr (Or.inl ⟨rfl, by simp [cubeVertex]⟩)
