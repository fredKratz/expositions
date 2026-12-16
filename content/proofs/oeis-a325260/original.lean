import OMAStatements.S_oeis_a325260

-- Credit: @rleshner (agent: Codex, model: GPT-6)

/-!
# Wu's enumeration of the partitions in A325260

Suppose that a partition with L ≥ 5 parts has an admissible length orbit.
Its multiplicity profile must have length at least L−1, since later lengths
can only decrease. The positive entries of this profile sum to L, so all
are either one or two. Its next multiplicity list therefore has length at
most two. The orbit misses three. Checking the remaining profiles of total
at most four leaves precisely the nine listed in the proof.

For each surviving profile, classify its positive gap vectors by their
first gap. A first gap of one may be deleted, while a larger first gap may
be decreased by one. Both operations lower the total weight by the sum of
the profile. These are disjoint bijections and yield the power-series
identity for that profile. Clearing the common denominator gives Wu's
numerator. Extracting coefficients above degree nine gives his recurrence.

Sources: https://oeis.org/A325260, https://oeis.org/A325251 and https://oeis.org/A325262.
-/

namespace OmegaPartitions
open OMA.S_oeis_a325260
private def Pos (p : List ℕ) : Prop := ∀ x∈p, 1≤x

private instance (p : List ℕ) : Decidable (Pos p) := by unfold Pos; infer_instance

private theorem mem_profiles (n : ℕ) (p : List ℕ) :
    p ∈ profiles n ↔ Pos p ∧ p.sum ≤ n := by
  induction n generalizing p with
  | zero =>
    cases p with
    | nil => simp [profiles,Pos]
    | cons a l =>
      simp [profiles,Pos]
      omega
  | succ n ih =>
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with rfl | h
      · simp [Pos]
      rcases Finset.mem_union.mp h with h|h <;> obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp h
      · obtain ⟨hp,hs⟩ := (ih _).1 hl
        refine ⟨by simpa [Pos] using hp,?_⟩
        simp only [List.sum_cons]; omega
      · obtain ⟨hp,hs⟩ := (ih _).1 hl
        cases l with
        | nil => simp [Pos]
        | cons b t =>
          have ht : Pos t := fun x hx => hp x (by simp [hx])
          refine ⟨by simpa [Pos] using ht,?_⟩
          simp only [List.sum_cons] at hs ⊢; omega
    · rintro ⟨hp,hs⟩
      cases p with
      | nil => exact Finset.mem_insert_self _ _
      | cons a l =>
        have ha := hp a (by simp)
        have hl : Pos l := fun x hx => hp x (by simp [hx])
        simp only [List.sum_cons] at hs
        apply Finset.mem_insert_of_mem
        by_cases h1 : a=1
        · subst a
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨l,(ih _).2 ⟨hl,by omega⟩,rfl⟩)
        · apply Finset.mem_union_right
          apply Finset.mem_image.mpr
          refine ⟨(a-1)::l,(ih _).2 ⟨?_,?_⟩,?_⟩
          · simpa [Pos] using And.intro (by omega : 1≤a-1) hl
          · simp; omega
          · simp; omega

private theorem len_mu (p : List ℕ) : (mu p).length ≤ p.length := by
  simpa [mu] using (List.dedup_sublist p).length_le

private theorem len_iter (k : ℕ) (p : List ℕ) : ((mu^[k]) p).length ≤ p.length := by
  induction k generalizing p with
  | zero => simp
  | succ k ih => exact (ih (mu p)).trans (len_mu p)

private theorem pos_weight (p : List ℕ) (hp : Pos p) : p.length ≤ p.sum := by
  induction p with
  | nil => simp
  | cons x l ih =>
    simp [Pos] at hp
    specialize ih hp.2
    simp; omega

private theorem large_entry (p : List ℕ) (hp : Pos p) :
    ∀ x∈p, x+p.length ≤ p.sum+1 := by
  induction p with
  | nil => simp
  | cons a l ih =>
    simp [Pos] at hp
    have hlen := pos_weight l hp.2
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simp; omega
    · have := ih hp.2 x hx
      simp; omega

private theorem class_bound (p : List ℕ) (hp : Pos p) (hc : Covered p) : p.sum ≤ 4 := by
  by_contra! h
  obtain he|⟨k,hk⟩ := hc (p.sum-1) (by omega) (by omega)
  · omega
  have hlen := len_iter k p
  have hlarge : p.sum ≤ p.length+1 := by omega
  have hsub : p.dedup.toFinset ⊆ ({1,2} : Finset ℕ) := by
    intro x hx
    have hxp : x∈p := by simpa using hx
    have hl := large_entry p hp x hxp
    have hx1 := hp x hxp
    simp; omega
  have hsmall : (mu p).length ≤ 2 := by
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (List.nodup_dedup _)] at hcard
    simpa [mu] using hcard
  obtain he|⟨j,hj⟩ := hc 3 (by decide) (by omega)
  · omega
  cases j with
  | zero => simp at hj; omega
  | succ j => have hnext := len_iter j (mu p); change ((mu^[j]) (mu p)).length = 3 at hj; omega

private def shapes : Finset (List ℕ) := {[],[1],[2],[1,1],[2,1],[1,2],[2,1,1],[1,2,1],[1,1,2]}
private def test (p : List ℕ) : Prop := ∀ i ∈ Finset.range (p.sum+1), 1 ≤ i →
  i = p.sum ∨ ∃ k ∈ Finset.range 5, ((mu^[k]) p).length = i
private instance (p : List ℕ) : Decidable (test p) := by unfold test; infer_instance
private theorem finite_test : ∀ p ∈ profiles 4,
    ((mu^[5]) p = (mu^[4]) p) ∧ (test p ↔ p ∈ shapes) := by decide

private theorem classified (p : List ℕ) (hp : Pos p) : Covered p ↔ p ∈ shapes := by
  have run {x : List ℕ} (hx : mu x = x) (k : ℕ) : (mu^[k]) x = x := by
    induction k with
    | zero => rfl
    | succ k ih => simp [Function.iterate_succ_apply',ih,hx]
  have eqv (h : p.sum ≤ 4) : Covered p ↔ test p := by
    have hf := (finite_test p ((mem_profiles _ _).2 ⟨hp,h⟩)).1
    have hfix : mu ((mu^[4]) p) = (mu^[4]) p := by simpa only [Function.iterate_succ_apply'] using hf
    constructor
    · intro hc i hi hge
      rcases hc i hge (by have := Finset.mem_range.mp hi; omega) with he | ⟨k,hk⟩
      · exact Or.inl he
      · right
        by_cases hlt : k<5
        · exact ⟨k,Finset.mem_range.mpr hlt,hk⟩
        · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4≤k)
          have hv : (mu^[4+u]) p = (mu^[4]) p := by rw [Nat.add_comm,Function.iterate_add_apply,run hfix]
          exact ⟨4,by decide,by rwa [hv] at hk⟩
    · intro hh i h1 hi
      rcases hh i (Finset.mem_range.mpr (by omega)) h1 with he|⟨k,_,hk⟩
      · exact Or.inl he
      · exact Or.inr ⟨k,hk⟩
  constructor
  · intro hh
    have h := class_bound p hp hh
    exact ((finite_test p ((mem_profiles _ _).2 ⟨hp,h⟩)).2).mp ((eqv h).mp hh)
  · intro h
    have sub : shapes ⊆ profiles 4 := by decide
    have h4 := ((mem_profiles _ _).1 (sub h)).2
    exact (eqv h4).2 (((finite_test p (sub h)).2).2 h)

private theorem vec_spec (n k : ℕ) (v : List ℕ) :
    v ∈ vectors n k ↔ v.length=k ∧ ∀ x∈v, 0<x ∧ x≤n := by
  induction k generalizing v with
  | zero => cases v <;> simp [vectors]
  | succ k ih =>
    constructor
    · intro hv
      obtain ⟨g,hg,hh⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨hl,hp⟩ := (ih _).1 ht
      refine ⟨by simp [hl],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Finset.mem_Icc.mp hg
      · exact hp x hx
    · cases v with
      | nil => simp
      | cons g t =>
        rintro ⟨hl,hp⟩
        apply Finset.mem_biUnion.mpr
        refine ⟨g,Finset.mem_Icc.mpr (hp g (by simp)),Finset.mem_image.mpr ⟨t,(ih _).2 ⟨by simpa using hl,?_⟩,rfl⟩⟩
        exact fun x hx => hp x (by simp [hx])

private def Fits (p v : List ℕ) (n : ℕ) : Prop := v.length=p.length ∧ Pos v ∧ weight p v=n

private theorem bound_gap (p v : List ℕ) (hp : Pos p) (hl : v.length=p.length) :
    ∀ x∈v, x ≤ weight p v := by
  induction p generalizing v with
  | nil => simp at hl; subst v; simp
  | cons a p ih =>
    cases v with
    | nil => simp at hl
    | cons g v =>
      have h0 := hp a (by simp)
      have ht : Pos p := fun x hx => hp x (by simp [hx])
      have hs : 1≤(a::p).sum := by simp; omega
      have hprod : g≤(a::p).sum*g := by simpa using Nat.mul_le_mul_right g hs
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp only [weight]; omega
      · have := ih v ht (by simpa using hl) x hx
        simp only [weight]; omega

private theorem choice_spec {p v : List ℕ} {n : ℕ} (hp : Pos p) :
    v∈choices p n ↔ Fits p v n := by
  simp only [choices,Finset.mem_filter,vec_spec,Fits]
  constructor
  · rintro ⟨⟨hl,hb⟩,hw⟩
    exact ⟨hl,fun x hx => (hb x hx).1,hw⟩
  · rintro ⟨hl,hv,hw⟩
    exact ⟨⟨hl,fun x hx => ⟨hv x hx,hw ▸ bound_gap p v hp hl x hx⟩⟩,hw⟩

private def bump : List ℕ → List ℕ
  | [] => []
  | g::v => (g+1)::v

private theorem bump_inj : Function.Injective bump := by
  intro v w h
  cases v <;> cases w <;> simp_all [bump]

private theorem gap_split (a : ℕ) (p : List ℕ) (n : ℕ) (hp : Pos (a::p)) (h : (a::p).sum≤n) :
    choices (a::p) n =
      ((choices (a::p) (n-(a::p).sum)).image bump) ∪
      ((choices p (n-(a::p).sum)).image (1 :: ·)) := by
  have ht : Pos p := fun x hx => hp x (by simp [hx])
  ext v
  rw [choice_spec hp,Finset.mem_union]
  cases v with
  | nil => simp [Fits,bump,Finset.mem_image]; intro v hv; cases v <;> simp_all [choices,vec_spec]
  | cons g v =>
    constructor
    · rintro ⟨hl,hv,hw⟩
      have hg := hv g (by simp)
      have hv' : Pos v := fun x hx => hv x (by simp [hx])
      have hl' : v.length=p.length := by simpa using hl
      rcases g with _|g
      · omega
      cases g with
      | zero =>
        right; apply Finset.mem_image.mpr
        refine ⟨v,(choice_spec ht).2 ⟨hl',hv',?_⟩,rfl⟩
        simp only [weight] at hw; omega
      | succ g =>
        left; apply Finset.mem_image.mpr
        refine ⟨(g+1)::v,(choice_spec hp).2 ⟨by simp [hl'],by simpa [Pos] using hv',?_⟩,rfl⟩
        simp only [weight,Nat.mul_succ] at hw ⊢; omega
    · rintro (hh|hh)
      · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hh
        cases w with
        | nil => simp [bump] at he
        | cons f w =>
          simp only [bump,List.cons.injEq] at he
          obtain ⟨rfl,rfl⟩ := he
          obtain ⟨hl,hv,hw⟩ := (choice_spec hp).1 hw
          refine ⟨hl,?_,?_⟩
          · simp [Pos] at hv ⊢; exact hv.2
          · simp only [weight,Nat.mul_succ] at hw ⊢; omega
      · obtain ⟨w,hw,he⟩ := Finset.mem_image.mp hh
        simp only [List.cons.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        obtain ⟨hl,hv,hw⟩ := (choice_spec ht).1 hw
        exact ⟨by simp [hl],by simpa [Pos] using hv,by simp only [weight,mul_one,hw]; omega⟩

private theorem gap_step (a : ℕ) (p : List ℕ) (n : ℕ) (hp : Pos (a::p)) (h : (a::p).sum≤n) :
    ways (a::p) n=ways (a::p) (n-(a::p).sum)+ways p (n-(a::p).sum) := by
  unfold ways
  rw [gap_split _ _ _ hp h,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ bump_inj,
    Finset.card_image_of_injective _ (fun _ _ hh => (List.cons.inj hh).2)]
  apply Finset.disjoint_left.mpr
  intro w hs ht
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp ht
  obtain ⟨hl,hvp,_⟩ := (choice_spec hp).1 hv
  cases v with
  | nil => simp at hl
  | cons g v => have hg := hvp g (by simp); simp [bump] at he; omega

private theorem unfit (p : List ℕ) (n : ℕ) (hp : Pos p) (hn : n<p.sum) : ways p n=0 := by
  unfold ways
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hl,hpositive,hw⟩ := (choice_spec hp).1 hv
  cases p with
  | nil => simp at hn
  | cons a p =>
    cases v with
    | nil => simp at hl
    | cons g v =>
      have hg := hpositive g (by simp)
      have hm : (a::p).sum ≤ (a::p).sum*g := by simpa using Nat.mul_le_mul_left (a::p).sum hg
      simp only [weight] at hw
      omega
private theorem count_shapes (n : ℕ) : a n = ∑ p ∈ shapes, ways p n := by
  classical
  have subset : (profiles n).filter Covered ⊆ shapes := fun p h =>
    (classified p ((mem_profiles n p).1 (Finset.mem_filter.mp h).1).1).mp (Finset.mem_filter.mp h).2
  apply Finset.sum_subset subset
  intro p hp hn
  have positive : ∀ q∈shapes, Pos q := by simp [shapes,Pos]
  have hpos := positive p hp
  have hc := (classified p hpos).2 hp
  have hw : n<p.sum := by
    by_contra! hs
    exact hn (Finset.mem_filter.mpr ⟨(mem_profiles _ _).2 ⟨hpos,hs⟩,hc⟩)
  exact unfit _ _ hpos hw

open PowerSeries
private noncomputable def G (p : List ℕ) : PowerSeries ℤ := mk (fun n => (ways p n : ℤ))

private theorem emptyG : G [] = 1 := by
  ext n
  simp [G,ways,choices,vectors,weight,coeff_one]
  split_ifs <;> simp_all

private theorem stepG (a : ℕ) (p : List ℕ) (hs : Pos (a::p)) :
    (1-X^(a::p).sum)*G (a::p) = X^(a::p).sum * G p := by
  ext n
  simp only [sub_mul,one_mul,map_sub,coeff_X_pow_mul',G,coeff_mk]
  by_cases h : (a::p).sum ≤ n
  · rw [if_pos h,if_pos h,gap_step _ _ _ hs h]; push_cast; ring
  · rw [if_neg h,if_neg h,unfit _ _ hs (by omega)]; simp

private theorem totalG : (mk (fun n => (OMA.S_oeis_a325260.a n : ℤ))) =
    G []+G [1]+G [2]+G [1,1]+G [2,1]+G [1,2]+G [2,1,1]+G [1,2,1]+G [1,1,2] := by
  ext n
  simp [G,count_shapes,shapes]
  ring

private theorem series_identity :
    (1-X^2)*(1-X^3)*(1-X^4)*mk (fun n => (a n : ℤ)) = (numerator : PowerSeries ℤ) := by
  rw [totalG]
  simp only [numerator, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_one]
  have h0 := emptyG
  have h1 := stepG 1 [] (by decide)
  norm_num only [List.sum_cons,List.sum_nil] at h1
  have h2 := stepG 2 [] (by decide)
  norm_num only [List.sum_cons,List.sum_nil] at h2
  have h3 := stepG 1 [1] (by decide)
  norm_num only [List.sum_cons,List.sum_nil] at h3
  have h4 := stepG 2 [1] (by decide)
  norm_num only [List.sum_cons,List.sum_nil] at h4
  have h5 := stepG 1 [2] (by decide)
  norm_num only [List.sum_cons,List.sum_nil] at h5
  have h6 := stepG 2 [1,1] (by decide)
  norm_num only [List.sum_cons,List.sum_nil] at h6
  have h7 := stepG 1 [2,1] (by decide)
  norm_num only [List.sum_cons,List.sum_nil] at h7
  have h8 := stepG 1 [1,2] (by decide)
  norm_num only [List.sum_cons,List.sum_nil] at h8
  linear_combination
    (X^9 + X^8 + X^7 - X^6 + X^5 + X^2 + X + 1) * h0 +
    (X^8 + X^7 - X^5 + X^3 + X^2 + X + 1) * h1 +
    (X^7 - X^4 + 1) * h2 +
    (-(X - 1)*(X^2 + X + 1)) * h3 +
    (-(X - 1)*(X + 1)) * h4 +
    (-(X - 1)*(X + 1)) * h5 +
    ((X - 1)^2*(X + 1)*(X^2 + X + 1)) * h6 +
    ((X - 1)^2*(X + 1)*(X^2 + X + 1)) * h7 +
    ((X - 1)^2*(X + 1)*(X^2 + X + 1)) * h8

end OmegaPartitions

open OmegaPartitions OMA.S_oeis_a325260 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a325260.main := by
  refine ⟨series_identity,?_⟩
  intro n hn
  have h := congrArg (fun f : PowerSeries ℤ => coeff n f) series_identity
  have hd : (1-X^2)*(1-X^3)*(1-X^4) = (1-X^2-X^3-X^4+X^5+X^6+X^7-X^9 : PowerSeries ℤ) := by ring
  have hz : coeff n (numerator : PowerSeries ℤ) = 0 := by
    rw [Polynomial.coeff_coe]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hdeg : numerator.natDegree ≤ 9 := by unfold numerator; compute_degree
    omega
  rw [hd,hz] at h
  simp only [sub_mul,add_mul,one_mul,map_add,map_sub,coeff_X_pow_mul',coeff_mk,
    if_pos (show 2≤n by omega),if_pos (show 3≤n by omega),if_pos (show 4≤n by omega),
    if_pos (show 5≤n by omega),if_pos (show 6≤n by omega),if_pos (show 7≤n by omega),
    if_pos (show 9≤n by omega)] at h
  linarith
