import OMAStatements.S_mo_350050

open OMA.S_mo_350050
open scoped commutatorElement BigOperators
namespace OMA.Mo350050

structure Local {G : Type*} [Group G] (z a b A B : G) : Prop where
  h1 : A * z⁻¹ * a = a * A * z⁻¹
  h2 : z⁻¹ * a * A = A * (z⁻¹ * a)
  h3 : B * z⁻¹ * b = b * B * z⁻¹
  h4 : z⁻¹ * b * B = B * (z⁻¹ * b)
  h5 : A * z⁻¹ * b = b * A
  h6 : z⁻¹ * a * B = B * (z⁻¹ * a) * z

lemma Local.swap {G : Type*} [Group G] {z a b A B : G} (h : Local z a b A B) :
    Local z A B (z⁻¹ * a * z) (z⁻¹ * b * z) := by
  constructor
  · simpa [mul_assoc] using h.h2
  · simpa [mul_assoc] using congrArg (fun t => z⁻¹ * t * z) h.h1
  · simpa [mul_assoc] using h.h4
  · simpa [mul_assoc] using congrArg (fun t => z⁻¹ * t * z) h.h3
  · simpa [mul_assoc] using h.h6
  · simpa [mul_assoc] using congrArg (fun t => z⁻¹ * t * z) h.h5

lemma Local.transport {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    {z a b A B : G} (h : Local z a b A B) : Local (f z) (f a) (f b) (f A) (f B) := by
  constructor
  · simpa only [map_mul,map_inv] using congrArg (fun t => f t) h.h1
  · simpa only [map_mul,map_inv] using congrArg (fun t => f t) h.h2
  · simpa only [map_mul,map_inv] using congrArg (fun t => f t) h.h3
  · simpa only [map_mul,map_inv] using congrArg (fun t => f t) h.h4
  · simpa only [map_mul,map_inv] using congrArg (fun t => f t) h.h5
  · simpa only [map_mul,map_inv] using congrArg (fun t => f t) h.h6

lemma tuple_rel {b : ℕ} {G : Type*} [Group G] (π : PureBraidGroup b →* G) :
    ∀ w ∈ pureRelators b, FreeGroup.lift (π ∘ braidGenerator b) w = 1 := by
  have e : FreeGroup.lift (π ∘ braidGenerator b) = π.comp (PresentedGroup.mk (pureRelators b)) := by
    apply FreeGroup.ext_hom
    intro a
    simp [braidGenerator,PresentedGroup.of]
  intro w hw
  simp [e,PresentedGroup.one_of_mem hw]

lemma read_rel {b : ℕ} {G : Type*} [Group G] {f : Generator b → G}
    (hf : ∀ w ∈ pureRelators b, FreeGroup.lift f w = 1) :
    let z := f none
    let x c i := f (some (false,c,i))
    let y c i := f (some (true,c,i))
    (∀ i, Local z (x false i) (x true i) (y false i) (y true i)) ∧
    (∀ i j c d, i < j → Commute (y c i) (x d j)) ∧
    (∀ i j c d, i < j → Commute (z⁻¹ * x c i * z) (y d j)) ∧
    (∀ s : Bool, (List.ofFn fun i : Fin b => ⁅f (some (s,false,i)),(f (some (s,true,i)))⁻¹⁆).prod = z) := by
  dsimp only
  let z := FreeGroup.of (none : Generator b)
  let x (c : Bool) (i : Fin b) := FreeGroup.of (some (false,c,i))
  let y (c : Bool) (i : Fin b) := FreeGroup.of (some (true,c,i))
  have eq (l r : FreeGroup (Generator b)) (hr : l*r⁻¹ ∈ pureRelators b) :
      FreeGroup.lift f l = FreeGroup.lift f r := by
    exact mul_inv_eq_one.mp (by simpa only [map_mul,map_inv] using hf _ hr)
  refine ⟨fun i => ⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simpa [x,y,z,mul_assoc] using eq (y false i * z⁻¹ * x false i) (x false i * y false i * z⁻¹)
      (Or.inl ⟨i,false,Or.inl rfl⟩)
  · simpa [x,y,z,mul_assoc] using eq (z⁻¹ * x false i * y false i) (y false i * z⁻¹ * x false i)
      (Or.inl ⟨i,false,Or.inr rfl⟩)
  · simpa [x,y,z,mul_assoc] using eq (y true i * z⁻¹ * x true i) (x true i * y true i * z⁻¹)
      (Or.inl ⟨i,true,Or.inl rfl⟩)
  · simpa [x,y,z,mul_assoc] using eq (z⁻¹ * x true i * y true i) (y true i * z⁻¹ * x true i)
      (Or.inl ⟨i,true,Or.inr rfl⟩)
  · simpa [x,y,z,mul_assoc] using eq (y false i * z⁻¹ * x true i) (x true i * y false i)
      (Or.inr (Or.inr (Or.inl ⟨i,Or.inl rfl⟩)))
  · simpa [x,y,z,mul_assoc] using eq (z⁻¹ * x false i * y true i) (y true i * z⁻¹ * x false i * z)
      (Or.inr (Or.inr (Or.inl ⟨i,Or.inr rfl⟩)))
  · intro i j c d hij
    change _ * _ = _ * _
    simpa [x,y] using eq (y c i * x d j) (x d j * y c i) (Or.inr (Or.inl ⟨i,j,c,d,hij,Or.inl rfl⟩))
  · intro i j c d hij
    change _ * _ = _ * _
    simpa [x,y,z,mul_assoc] using eq (z⁻¹ * x c i * z * y d j) (y d j * z⁻¹ * x c i * z)
      (Or.inr (Or.inl ⟨i,j,c,d,hij,Or.inr rfl⟩))
  · intro s
    simpa [z, map_list_prod, List.map_ofFn,Function.comp_def,commutatorElement_def] using
      eq (List.ofFn fun i : Fin b => ⁅FreeGroup.of (some (s,false,i)), (FreeGroup.of (some (s,true,i)))⁻¹⁆).prod z
        (Or.inr (Or.inr (Or.inr ⟨s,rfl⟩)))

lemma write_rel {b : ℕ} {G : Type*} [Group G] (f : Generator b → G)
    (hl : ∀ i, Local (f none) (f (some (false,false,i))) (f (some (false,true,i)))
      (f (some (true,false,i))) (f (some (true,true,i))))
    (hc : ∀ i j c d, i < j → Commute (f (some (true,c,i))) (f (some (false,d,j))))
    (hd : ∀ i j c d, i < j → Commute ((f none)⁻¹ * f (some (false,c,i)) * f none) (f (some (true,d,j))))
    (hs : ∀ s : Bool, (List.ofFn fun i : Fin b => ⁅f (some (s,false,i)), (f (some (s,true,i)))⁻¹⁆).prod = f none) :
    ∀ w ∈ pureRelators b, FreeGroup.lift f w = 1 := by
  intro w hw
  rcases hw with ⟨i,c,he|he⟩ | ⟨i,j,c,d,hij,he|he⟩ | ⟨i,he|he⟩ | ⟨s,he⟩
  all_goals simp only [he,map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one]
  · cases c
    · exact (hl i).h1
    · exact (hl i).h3
  · cases c
    · simpa only [mul_assoc] using (hl i).h2
    · simpa only [mul_assoc] using (hl i).h4
  · exact (hc i j c d hij).eq
  · simpa only [mul_assoc] using (hd i j c d hij).eq
  · exact (hl i).h5
  · simpa only [mul_assoc] using (hl i).h6
  · simpa [map_list_prod,List.map_ofFn,Function.comp_def,commutatorElement_def] using hs s

section
variable {G : Type*} [Group G] [Finite G]

lemma four_cosets (K L : Subgroup G) (a b : L) (A B z : G) (hz : z ≠ 1)
    (hH : ∀ g ∈ K, g * A = A * g ∧ g * B = B * g)
    (hl : Local z a.val b.val A B) : 4 ≤ K.relIndex L := by
  let a' := a.val
  let b' := b.val
  have ha : a' * A * a'⁻¹ = z * A * z⁻¹ := by
    simpa [a',mul_assoc] using congrArg (fun t => z * t * a'⁻¹) hl.h2
  have hb : b' * B * b'⁻¹ = z * B * z⁻¹ := by
    simpa [b',mul_assoc] using congrArg (fun t => z * t * b'⁻¹) hl.h4
  have hc : b' * A * b'⁻¹ = A * z⁻¹ := by
    simpa [b',mul_assoc] using (congrArg (fun t => t * b'⁻¹) hl.h5).symm
  have hd : a' * (A * z⁻¹) * a'⁻¹ = A * z⁻¹ := by
    simpa [a',mul_assoc] using (congrArg (fun t => t * a'⁻¹) hl.h1).symm
  have he : b' * (B * z⁻¹) * b'⁻¹ = B * z⁻¹ := by
    simpa [b',mul_assoc] using (congrArg (fun t => t * b'⁻¹) hl.h3).symm
  have hf : a' * (B * z⁻¹) * a'⁻¹ = z * B * z⁻¹ := by
    simpa [a',mul_assoc] using congrArg (fun t => z * t * z⁻¹ * a'⁻¹) hl.h6
  let F : L → G × G := fun g => (g.val * A * g.val⁻¹, g.val * B * g.val⁻¹)
  have hconj (g h : L) (hh : h.val ∈ K) : F (g * h) = F g := by
    obtain ⟨hA, hB⟩ := hH h.val hh
    simp [F, mul_inv_rev, mul_assoc, ← mul_assoc h.val, hA, hB]
  have hmk (g h : L) (e : (QuotientGroup.mk g : L ⧸ K.subgroupOf L) = QuotientGroup.mk h) : F g = F h := by
    have ke := QuotientGroup.eq.mp e
    simpa using (hconj g (g⁻¹ * h) ke).symm
  let f : Fin 4 → L := ![1, a, b, a*b]
  have hA : A * z⁻¹ ≠ A := by simpa using hz
  have hAB : z * A * z⁻¹ ≠ A * z⁻¹ := by simpa using hz
  have hB : b' * B * b'⁻¹ ≠ B * z⁻¹ := by
    intro h
    have key := (MulAut.conj b').injective (h.trans he.symm)
    exact hz (by simpa using key)
  have h1a : F 1 ≠ F a := by
    intro h
    have eqA : MulAut.conj a' A = A := by simpa [F,a'] using (congrArg Prod.fst h).symm
    have eqB : MulAut.conj a' B = B := by simpa [F,a'] using (congrArg Prod.snd h).symm
    change MulAut.conj a' (A * z⁻¹) = _ at hd
    change MulAut.conj a' (B * z⁻¹) = _ at hf
    rw [map_mul,eqA,mul_right_inj] at hd
    rw [map_mul,eqB,hd,mul_left_inj] at hf
    exact hz (by simpa using hf.symm)
  have hprod : (F (a*b)).1 = A * z⁻¹ := by
    change (a'*b') * A * (a'*b')⁻¹ = _
    rw [show (a'*b')*A*(a'*b')⁻¹ = a'*(b'*A*b'⁻¹)*a'⁻¹ by group, hc, hd]
  have hinj : Function.Injective (fun i : Fin 4 => (QuotientGroup.mk (f i) : L ⧸ K.subgroupOf L)) := by
    intro i j h
    have e := hmk _ _ h
    have h1b : F 1 ≠ F b := fun h => hA (hc.symm.trans ((congrArg Prod.fst h).symm.trans (by simp [F])))
    have h1ab : F 1 ≠ F (a*b) := fun h => hA (hprod.symm.trans ((congrArg Prod.fst h).symm.trans (by simp [F])))
    have hab : F a ≠ F b := fun h => hAB (ha.symm.trans ((congrArg Prod.fst h).trans hc))
    have haab : F a ≠ F (a*b) := fun h => hAB (ha.symm.trans ((congrArg Prod.fst h).trans hprod))
    have hbab : F b ≠ F (a*b) := by
      intro hh
      have e₀ : a' * (b' * B * b'⁻¹) * a'⁻¹ = b' * B * b'⁻¹ := by
        simpa [F,a',b',mul_inv_rev,mul_assoc] using (congrArg Prod.snd hh).symm
      exact hB ((MulAut.conj a').injective (e₀.trans (hb.trans hf.symm)))
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso; exact h1a e | exfalso; exact h1a e.symm | exfalso; exact h1b e | exfalso; exact h1b e.symm | exfalso; exact h1ab e | exfalso; exact h1ab e.symm | exfalso; exact hab e | exfalso; exact hab e.symm | exfalso; exact haab e | exfalso; exact haab e.symm | exfalso; exact hbab e | exfalso; exact hbab e.symm
  simpa [Subgroup.relIndex,Subgroup.index] using Nat.card_le_card_of_injective _ hinj

lemma chain (H K : Subgroup G) (hKH : K ≤ H) {m : ℕ} (x y : Bool → Fin m → G) (z : G)
    (hz : z ≠ 1) (hl : ∀ i, Local z (x false i) (x true i) (y false i) (y true i))
    (ht : ∀ i j c d, i < j → Commute (y c i) (x d j))
    (hx : ∀ c i, x c i ∈ H) (hy : ∀ c i g, g ∈ K → Commute (y c i) g) :
    4^m * Nat.card K ≤ Nat.card H := by
  let D (t : ℕ) := H ⊓ Subgroup.centralizer {g | ∃ i : Fin m, ∃ c : Bool, i.val < t ∧ y c i = g}
  have hD {s t : ℕ} (h : s ≤ t) : D t ≤ D s := by
    rintro g ⟨hg,hg'⟩
    refine ⟨hg,Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨i,c,hi,rfl⟩
    exact Subgroup.mem_centralizer_iff.mp hg' _ ⟨i,c,by omega,rfl⟩
  have hlD (t : ℕ) (ht' : t < m) : 4 ≤ (D (t+1)).relIndex (D t) := by
    let i : Fin m := ⟨t,ht'⟩
    have hxi (d : Bool) : x d i ∈ D t := by
      refine ⟨hx _ _,Subgroup.mem_centralizer_iff.mpr ?_⟩
      rintro _ ⟨j,c,hj,rfl⟩
      exact (ht j i c d hj).eq
    apply four_cosets (D (t+1)) (D t) ⟨x false i,hxi false⟩ ⟨x true i,hxi true⟩
      (y false i) (y true i) z hz _ (hl i)
    intro g hg
    have e := Subgroup.mem_centralizer_iff.mp hg.2
    exact ⟨(e _ ⟨i,false,Nat.lt_succ_self _,rfl⟩).symm,(e _ ⟨i,true,Nat.lt_succ_self _,rfl⟩).symm⟩
  have step (t : ℕ) (he : t ≤ m) : 4^t * Nat.card (D t) ≤ Nat.card H := by
    induction t with
    | zero => simpa using Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (show D 0 ≤ H from inf_le_left))
    | succ t ih =>
      have e := Subgroup.card_mul_index ((D (t+1)).subgroupOf (D t))
      have e' := Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hD (show t ≤ t+1 by omega))).toEquiv
      rw [e'] at e
      have h := Nat.mul_le_mul_left (Nat.card (D (t+1))) (hlD t (by omega))
      change _ ≤ _ * ((D (t+1)).subgroupOf (D t)).index at h
      rw [e] at h
      rw [pow_succ, mul_assoc, mul_comm 4]
      exact (Nat.mul_le_mul_left _ h).trans (ih (by omega))
  refine (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective (show K ≤ D m from ?_)))).trans (step m le_rfl)
  intro g hg
  refine ⟨hKH hg,Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨i,c,_,rfl⟩
  exact (hy c i g hg).eq

lemma small_center (H : Subgroup G) (a b : H) (hab : ¬ Commute a b) (hs : Nat.card H < 8) :
    ∀ t : Subgroup.center H, t.val = 1 := by
  intro t
  by_contra h
  have hC : 2 ≤ Nat.card (Subgroup.center H) := by
    have : Nontrivial (Subgroup.center H) := ⟨⟨t,1,fun e => h (congrArg Subtype.val e)⟩⟩
    exact Finite.one_lt_card
  have e := Subgroup.card_mul_index (Subgroup.center H)
  have k : Nat.card (H ⧸ Subgroup.center H) < 4 := by
    change Nat.card (Subgroup.center H) * Nat.card (H ⧸ Subgroup.center H) = _ at e
    by_contra! hh
    have e' := Nat.mul_le_mul hC hh
    omega
  have : IsCyclic (H ⧸ Subgroup.center H) := by
    have hpos : 0 < Nat.card (H ⧸ Subgroup.center H) := Nat.card_pos
    have ht : Nat.card (H ⧸ Subgroup.center H) = 1 ∨ Nat.card (H ⧸ Subgroup.center H) = 2 ∨ Nat.card (H ⧸ Subgroup.center H) = 3 := by omega
    rcases ht with h1|h2|h3
    · have : Subsingleton (H ⧸ Subgroup.center H) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      infer_instance
    · have : Fact (Nat.Prime 2) := ⟨by decide⟩
      exact isCyclic_of_prime_card h2
    · have : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact isCyclic_of_prime_card h3
  have := isMulCommutative_of_isCyclic_quotient_center_self H
  exact hab (show a*b=b*a from mul_comm' a b)

lemma cenmul (H : Subgroup G) (b A P Q z : G)
    (hb : b ∈ H) (hP : P ∈ Subgroup.centralizer (H : Set G))
    (hz : z ≠ 1) (he : A * z⁻¹ * b = b * A) (hf : P * z⁻¹ * Q = Q * P)
    (hc : ∀ t : Subgroup.center H, t.val = 1) :
    2 * (Nat.card H * Nat.card (Subgroup.centralizer (H : Set G))) ≤ Nat.card G := by
  let C := Subgroup.centralizer (H : Set G)
  have comm (h : H) (c : C) : h.val * c.val = c.val * h.val :=
    Subgroup.mem_centralizer_iff.mp c.prop _ h.prop
  let μ : H × C →* G := {
    toFun := fun g => g.1.val * g.2.val
    map_one' := by simp
    map_mul' := by
      intro x y
      change x.1.val * y.1.val * (x.2.val * y.2.val) = x.1.val * x.2.val * (y.1.val * y.2.val)
      rw [mul_assoc, ← mul_assoc y.1.val,comm y.1 x.2]
      group }
  have inBoth (g : G) (hg : g ∈ H) (hg' : g ∈ C) : g = 1 := by
    have m : (⟨g,hg⟩ : H) ∈ Subgroup.center H := by
      apply Subgroup.mem_center_iff.mpr
      intro k
      apply Subtype.ext
      exact comm k ⟨g,hg'⟩
    exact congrArg Subtype.val (hc ⟨⟨g,hg⟩,m⟩)
  have inj : Function.Injective μ := by
    intro x y h
    have e : y.1.val⁻¹ * x.1.val = y.2.val * x.2.val⁻¹ := by
      have h' := congrArg (fun t => y.1.val⁻¹ * t * x.2.val⁻¹) h
      change y.1.val⁻¹ * (x.1.val * x.2.val) * x.2.val⁻¹ = y.1.val⁻¹ * (y.1.val * y.2.val) * x.2.val⁻¹ at h'
      simpa [mul_assoc] using h'
    have k := inBoth _ (H.mul_mem (H.inv_mem y.1.prop) x.1.prop) (e.symm ▸ C.mul_mem y.2.prop (C.inv_mem x.2.prop))
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp k).symm) (Subtype.ext (mul_inv_eq_one.mp (e.symm.trans k)).symm)
  have hn : μ.range ≠ ⊤ := by
    intro hi
    have sur := MonoidHom.range_eq_top.mp hi
    obtain ⟨t,ht⟩ := sur z
    obtain ⟨u,hu⟩ := sur A
    obtain ⟨v,hv⟩ := sur Q
    let B : H × C := (⟨b,hb⟩,1)
    let U : H × C := (1,⟨P,hP⟩)
    have hB : μ B = b := by change b * 1 = b; simp
    have hU : μ U = P := by change 1 * P = P; simp
    have e₁ : u * t⁻¹ * B = B * u := inj (by simp only [map_mul,map_inv,ht,hu,hB]; exact he)
    have e₂ : U * t⁻¹ * v = v * U := inj (by simp only [map_mul,map_inv,ht,hv,hU]; exact hf)
    have e₃ := congrArg Prod.snd e₁
    have e₄ := congrArg Prod.fst e₂
    change u.2 * t.2⁻¹ * 1 = 1 * u.2 at e₃
    change 1 * t.1⁻¹ * v.1 = v.1 * 1 at e₄
    have h2 : t.2 = 1 := by simpa using e₃
    have h1 : t.1 = 1 := by simpa using e₄
    exact hz (ht.symm.trans (show μ t = 1 from by rw [show t = 1 from Prod.ext h1 h2,map_one]))
  have hind : 2 ≤ μ.range.index := by
    have hh : 0 < μ.range.index := Nat.card_pos
    by_contra! h
    exact hn (Subgroup.index_eq_one.mp (by omega))
  have hμ : Nat.card (H × C) = Nat.card μ.range := by
    refine Nat.card_congr (Equiv.ofBijective μ.rangeRestrict ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩)
    rintro ⟨y,x,eq⟩
    exact ⟨x,Subtype.ext eq⟩
  rw [← Nat.card_prod,hμ, mul_comm]
  exact (Nat.mul_le_mul_left _ hind).trans_eq (Subgroup.card_mul_index _)

lemma bound_last {m : ℕ} (hm : 0 < m) (x y : Bool → Fin (m+1) → G) (z : G) (hz : z ≠ 1)
    (hl : ∀ i, Local z (x false i) (x true i) (y false i) (y true i))
    (hxy : ∀ i j c d, i < j → Commute (y c i) (x d j))
    (hyx : ∀ i j c d, i < j → Commute (z⁻¹ * x c i * z) (y d j))
    (hn : ¬ Commute (x false (Fin.last m)) (x true (Fin.last m))) :
    8 * 4^m ≤ Nat.card G := by
  let a := x false (Fin.last m)
  let b := x true (Fin.last m)
  let H := Subgroup.closure ({a,b} : Set G)
  let C := Subgroup.centralizer (H : Set G)
  have ha : a ∈ H := Subgroup.subset_closure (by simp)
  have hb : b ∈ H := Subgroup.subset_closure (by simp)
  have memc (c : Bool) (i : Fin m) : y c i.castSucc ∈ C := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro g hg
    have hle : H ≤ Subgroup.centralizer {y c i.castSucc} := by
      apply (Subgroup.closure_le _).mpr
      intro f hf
      rcases (show f = a ∨ f = b from by simpa using hf) with rfl | rfl
      · exact Subgroup.mem_centralizer_iff.mpr (by simpa using (hxy i.castSucc (Fin.last m) c false (Fin.castSucc_lt_last i)).eq)
      · exact Subgroup.mem_centralizer_iff.mpr (by simpa using (hxy i.castSucc (Fin.last m) c true (Fin.castSucc_lt_last i)).eq)
    exact (Subgroup.mem_centralizer_iff.mp (hle hg) _ (by simp)).symm
  have pre (i j : Fin m) (e : i < j) : i.castSucc < j.castSucc := e
  by_cases hbig : 8 ≤ Nat.card H
  · have h := chain ⊤ H le_top (fun c (i : Fin m) => x c i.castSucc) (fun c (i : Fin m) => y c i.castSucc)
      z hz (fun i => hl i.castSucc) (fun i j c d h => hxy _ _ c d (pre i j h)) (fun _ _ => trivial)
      (fun c i g hg => (Subgroup.mem_centralizer_iff.mp (memc c i) g hg).symm)
    rw [Nat.card_congr (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toEquiv] at h
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ hbig).trans h
  · have hH0 := chain H (⊥ : Subgroup G) bot_le (fun c (_ : Fin 1) => x c (Fin.last m))
      (fun c (_ : Fin 1) => y c (Fin.last m)) z hz (fun _ => hl _) (by intro i j c d hh; omega)
      (fun c _ => by cases c; exact ha; exact hb)
      (by intro c i g h; simp only [Subgroup.mem_bot] at h; simp [h])
    have hH : 4 ≤ Nat.card H := by simpa using hH0
    have hC0 := chain C (⊥ : Subgroup G) bot_le (fun c (i : Fin m) => y c i.castSucc)
      (fun c (i : Fin m) => z⁻¹ * x c i.castSucc * z) z hz (fun i => (hl i.castSucc).swap)
      (fun i j c d h => hyx _ _ c d (pre i j h)) memc
      (by intro c i g h; simp only [Subgroup.mem_bot] at h; simp [h])
    have hC : 4^m ≤ Nat.card C := by simpa using hC0
    let i : Fin m := ⟨0,hm⟩
    have h := cenmul H b (y false (Fin.last m)) (y false i.castSucc) (x true i.castSucc) z
      hb (memc false i) hz (hl (Fin.last m)).h5 (hl i.castSucc).h5
      (small_center H ⟨a,ha⟩ ⟨b,hb⟩ (fun e => hn (congrArg Subtype.val e.eq)) (by omega))
    have hh := (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hH hC)).trans h
    norm_num [← mul_assoc] at hh
    exact hh

lemma bound_all {m : ℕ} (hm : 0 < m) (x y : Bool → Fin (m+1) → G) (z : G) (hz : z ≠ 1)
    (hl : ∀ i, Local z (x false i) (x true i) (y false i) (y true i))
    (hxy : ∀ i j c d, i < j → Commute (y c i) (x d j))
    (hyx : ∀ i j c d, i < j → Commute (z⁻¹ * x c i * z) (y d j))
    (hs : (List.ofFn fun i => ⁅x false i,(x true i)⁻¹⁆).prod = z) :
    8 * 4^m ≤ Nat.card G := by
  classical
  have ex : ∃ k, ¬ Commute (x false k) (x true k) := by
    by_contra! hn
    apply hz
    rw [← hs,List.prod_eq_one]
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact (commutatorElement_eq_one_iff_commute).2 (hn i).inv_right
  obtain ⟨k,hk⟩ := ex
  let r (i : Fin (m+1)) : Fin (m+1) :=
    if h : i.val + k.val < m then ⟨i.val + k.val + 1, by omega⟩
    else ⟨i.val + k.val - m, by omega⟩
  let R := MulAut.conj z⁻¹
  let X (c : Bool) (i : Fin (m+1)) := if i.val + k.val < m then x c (r i) else R (x c (r i))
  let Y (c : Bool) (i : Fin (m+1)) := if i.val + k.val < m then y c (r i) else R (y c (r i))
  have Rz : R z = z := by simp [R]
  have Rapp (g : G) : R g = z⁻¹ * g * z := by simp [R]
  have hL (i : Fin (m+1)) : Local z (X false i) (X true i) (Y false i) (Y true i) := by
    by_cases hi : i.val + k.val < m
    · simpa [X,Y,hi] using hl (r i)
    · simpa [X,Y,hi,Rz] using (hl (r i)).transport R.toMonoidHom
  have hR (i j : Fin (m+1)) (c d : Bool) (hij : i < j) : Commute (Y c i) (X d j) := by
    have hv : i.val < j.val := hij
    by_cases hi : i.val + k.val < m <;> by_cases hj : j.val + k.val < m
    · have ht : r i < r j := by simp only [Fin.lt_def,r,dif_pos hi,dif_pos hj]; omega
      simpa [X,Y,hi,hj] using hxy _ _ c d ht
    · have ht : r j < r i := by simp only [Fin.lt_def,r,dif_pos hi,dif_neg hj]; omega
      simpa [X,Y,hi,hj,Rapp] using (hyx _ _ d c ht).symm
    · omega
    · have ht : r i < r j := by simp only [Fin.lt_def,r,dif_neg hi,dif_neg hj]; omega
      simpa [X,Y,hi,hj] using (hxy _ _ c d ht).map R.toMonoidHom
  have hR' (i j : Fin (m+1)) (c d : Bool) (hij : i < j) : Commute (z⁻¹ * X c i * z) (Y d j) := by
    have hv : i.val < j.val := hij
    by_cases hi : i.val + k.val < m <;> by_cases hj : j.val + k.val < m
    · have ht : r i < r j := by simp only [Fin.lt_def,r,dif_pos hi,dif_pos hj]; omega
      simpa [X,Y,hi,hj] using hyx _ _ c d ht
    · have ht : r j < r i := by simp only [Fin.lt_def,r,dif_pos hi,dif_neg hj]; omega
      simpa [X,Y,hi,hj,Rapp] using ((hxy _ _ d c ht).symm.map R.toMonoidHom)
    · omega
    · have ht : r i < r j := by simp only [Fin.lt_def,r,dif_neg hi,dif_neg hj]; omega
      simpa [X,Y,hi,hj,map_mul,map_inv,Rz] using (hyx _ _ c d ht).map R.toMonoidHom
  have hlast : r (Fin.last m) = k := by apply Fin.ext; simp [r]
  have hlast' : ¬ Commute (X false (Fin.last m)) (X true (Fin.last m)) := by
    intro e
    apply hk
    have ee : Commute (R (x false k)) (R (x true k)) := by simpa [X,hlast] using e
    exact R.injective (by simpa only [map_mul] using ee.eq)
  exact bound_last hm X Y z hz hL hR hR' hlast'

lemma lower {b : ℕ} (hb : 2 ≤ b) (φ : PureBraidGroup b →* G) (hz : φ (a12 b) ≠ 1) :
    2^(2*b+1) ≤ Nat.card G := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  let f := φ ∘ braidGenerator (m+1)
  obtain ⟨hl,hxy,hyx,hs⟩ := read_rel (tuple_rel φ)
  have h := bound_all (by omega : 0 < m) (fun c i => f (some (false,c,i)))
    (fun c i => f (some (true,c,i))) (f none) hz hl hxy hyx (hs false)
  rw [show 2 * (m+1)+1 = 3+2*m by omega, pow_add, pow_mul]
  exact h

end

abbrev Vec (b : ℕ) := Fin b → ZMod 2

def dot {b : ℕ} (x y : Vec b) : ZMod 2 := ∑ i, x i * y i
@[simp] lemma dot_addL {b : ℕ} (x y z : Vec b) : dot (x+y) z = dot x z + dot y z := by simp [dot, add_mul, Finset.sum_add_distrib]
@[simp] lemma dot_addR {b : ℕ} (x y z : Vec b) : dot x (y+z) = dot x y + dot x z := by simp [dot, mul_add, Finset.sum_add_distrib]
@[simp] lemma dot_zeroL {b : ℕ} (x : Vec b) : dot 0 x = 0 := by simp [dot]
@[simp] lemma dot_zeroR {b : ℕ} (x : Vec b) : dot x 0 = 0 := by simp [dot]
@[simp] lemma twoadd (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide
@[simp] lemma twoaddV {b : ℕ} (a : Vec b) : a + a = 0 := funext fun i => twoadd (a i)
@[simp] lemma mul2 (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

structure Heis (b : ℕ) where
  u : Vec b
  v : Vec b
  w : ZMod 2

def heq {b : ℕ} : Heis b ≃ Vec b × Vec b × ZMod 2 := ⟨fun a => (a.u,a.v,a.w), fun a => ⟨a.1,a.2.1,a.2.2⟩, fun _ => rfl, fun _ => rfl⟩
instance (b : ℕ) : Finite (Heis b) := Finite.of_injective _ (heq (b:=b)).injective
@[simp] lemma heis_iff {b : ℕ} {a c : Heis b} : a = c ↔ a.u = c.u ∧ a.v = c.v ∧ a.w = c.w := by cases a; cases c; simp

def hmul {b : ℕ} (a c : Heis b) : Heis b := ⟨a.u+c.u,a.v+c.v,a.w+c.w+dot a.u c.v⟩
def hone {b : ℕ} : Heis b := ⟨0,0,0⟩
def hinv {b : ℕ} (a : Heis b) : Heis b := ⟨a.u,a.v,a.w+dot a.u a.v⟩
instance (b : ℕ) : Group (Heis b) where
  mul := hmul
  one := hone
  inv := hinv
  mul_assoc a c d := by change hmul (hmul a c) d = hmul a (hmul c d); simp [hmul,add_assoc,add_left_comm,add_comm]
  one_mul a := by change hmul hone a = a; simp [hmul,hone]
  mul_one a := by change hmul a hone = a; simp [hmul,hone]
  inv_mul_cancel a := by change hmul (hinv a) a = hone; simp [hmul,hinv,hone,add_left_comm,add_comm]

@[simp] lemma hmU {b : ℕ} (a c : Heis b) : (a*c).u = a.u+c.u := rfl
@[simp] lemma hmV {b : ℕ} (a c : Heis b) : (a*c).v = a.v+c.v := rfl
@[simp] lemma hmW {b : ℕ} (a c : Heis b) : (a*c).w = a.w+c.w+dot a.u c.v := rfl
@[simp] lemma hiU {b : ℕ} (a : Heis b) : a⁻¹.u = a.u := rfl
@[simp] lemma hiV {b : ℕ} (a : Heis b) : a⁻¹.v = a.v := rfl
@[simp] lemma hiW {b : ℕ} (a : Heis b) : a⁻¹.w = a.w+dot a.u a.v := rfl
@[simp] lemma hoU {b : ℕ} : (1 : Heis b).u = 0 := rfl
@[simp] lemma hoV {b : ℕ} : (1 : Heis b).v = 0 := rfl
@[simp] lemma hoW {b : ℕ} : (1 : Heis b).w = 0 := rfl

def cen {b : ℕ} (t : ZMod 2) : Heis b := ⟨0,0,t⟩
@[simp] lemma cen0 {b : ℕ} : cen 0 = (1 : Heis b) := rfl
lemma cen1 {b : ℕ} : cen 1 ≠ (1 : Heis b) := fun e => one_ne_zero (congrArg Heis.w e)
lemma cenComm {b : ℕ} (t : ZMod 2) (a : Heis b) : Commute (cen t) a := by
  show cen t * a = a * cen t
  simp [cen,add_comm]
lemma cen_inv {b : ℕ} (t : ZMod 2) : (cen t : Heis b)⁻¹ = cen t := by simp [cen]

lemma comm_h {b : ℕ} (a c : Heis b) : ⁅a,c⁆ = cen (dot a.u c.v + dot c.u a.v) := by
  simp [commutatorElement_def,cen,add_assoc,add_comm,add_left_comm]
  generalize a.w = s
  generalize c.w = t
  generalize dot a.u a.v = u
  generalize dot c.u c.v = v
  generalize dot a.u c.v = w
  generalize dot c.u a.v = p
  fin_cases s <;> fin_cases t <;> fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases p <;> decide

def basis {b : ℕ} (i : Fin b) (t : ZMod 2) : Vec b := fun j => if i = j then t else 0
@[simp] lemma dot_basis {b : ℕ} (i j : Fin b) (s t : ZMod 2) : dot (basis i s) (basis j t) = if i = j then s*t else 0 := by classical simp [dot,basis]

def gen {b : ℕ} (p q : Fin b) (δ : ZMod 2) : Bool → Bool → Fin b → Heis b
  | false,false,i => ⟨basis i 1, if i = q then basis p δ else 0,0⟩
  | false,true,i => ⟨if i = q then basis p δ else 0,basis i 1,0⟩
  | true,false,i => ⟨basis i 1, if i = p then basis q δ else 0,0⟩
  | true,true,i => ⟨if i = p then basis q δ else 0,basis i 1,0⟩

lemma gen_cross {b : ℕ} {p q : Fin b} (h : p ≠ q) (δ : ZMod 2) (c d : Bool) (i j : Fin b) :
    ⁅gen p q δ false c i,gen p q δ true d j⁆ = cen (if i = j ∧ c ≠ d then 1 else 0) := by
  cases c <;> cases d <;> simp only [comm_h, gen]
  all_goals split_ifs <;> subst_vars <;> simp_all [cen,eq_comm]

lemma gen_self {b : ℕ} (p q : Fin b) (δ : ZMod 2) (s : Bool) (i : Fin b) :
    ⁅gen p q δ s false i, (gen p q δ s true i)⁻¹⁆ = cen (1 + if i = (if s then p else q) then δ else 0) := by
  cases s <;> simp only [comm_h,hiU,hiV,gen,Bool.false_eq_true, ↓reduceIte]
  all_goals split_ifs <;> simp_all

lemma prod_cen {b : ℕ} (l : List (ZMod 2)) : (l.map (@cen b)).prod = cen l.sum := by
  induction l with
  | nil => rfl
  | cons t l ih => simp [ih,cen]

lemma gen_surf {b : ℕ} (p q : Fin b) (s : Bool) :
    (List.ofFn fun i => ⁅gen p q (1+(b:ZMod 2)) s false i,(gen p q (1+(b:ZMod 2)) s true i)⁻¹⁆).prod = cen 1 := by
  simp_rw [gen_self p q]
  let e : Fin b → ZMod 2 := fun i => 1 + if i = (if s then p else q) then 1+(b:ZMod 2) else 0
  change (List.ofFn (cen ∘ e)).prod = _
  rw [← List.map_ofFn,prod_cen,List.sum_ofFn]
  congr 1
  simp only [e,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [add_left_comm,twoadd,add_zero]

lemma heis_card (b : ℕ) : Nat.card (Heis b) = 2^(2*b+1) := by
  have h : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card,ZMod.card]
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fin, h, pow_succ, two_mul, pow_add]
  ac_rfl

lemma centralLocal {G : Type*} [Group G] (z a b A B : G)
    (cz : ∀ g, Commute z g) (zi : z⁻¹ = z)
    (ha : Commute A a) (hb : Commute B b)
    (hba : ⁅b,A⁆ = z) (hab : ⁅a,B⁆ = z) : Local z a b A B := by
  have hk (g h : G) (e : ⁅g,h⁆ = z) : g*h = z*(h*g) := by
    rw [← e,commutatorElement_def]; group
  have hzz : z * z = 1 := (congrArg (fun t => t * z) zi.symm).trans (inv_mul_cancel _)
  have cancel (g : G) : z * (z * g) = g := by rw [← mul_assoc,hzz,one_mul]
  constructor
  · rw [zi,mul_assoc,(cz a).eq,← mul_assoc,ha.eq]
  · rw [zi,mul_assoc,ha.eq.symm,← mul_assoc,(cz A).eq,mul_assoc]
  · rw [zi,mul_assoc,(cz b).eq,← mul_assoc,hb.eq]
  · rw [zi,mul_assoc,hb.eq.symm,← mul_assoc,(cz B).eq,mul_assoc]
  · rw [zi,mul_assoc,(cz b).eq,← mul_assoc,← (cz (A*b)).eq,← hk b A hba]
  · rw [zi,mul_assoc,hk a B hab,cancel]
    have h : z * a * z = a := by rw [(cz a).eq, mul_assoc, hzz, mul_one]
    rw [mul_assoc B,h]

lemma heis_exists {b : ℕ} (hb : 2 ≤ b) :
    ∃ φ : PureBraidGroup b →* Heis b, φ (a12 b) = cen 1 ∧ IsAdmissible b φ := by
  let p : Fin b := ⟨0,by omega⟩
  let q : Fin b := ⟨1,by omega⟩
  have hpq : p ≠ q := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  let g := gen p q (1+(b:ZMod 2))
  let f : Generator b → Heis b := fun s => s.elim (cen 1) (fun t => g t.1 t.2.1 t.2.2)
  have hcc (c d : Bool) (i j : Fin b) (h : i ≠ j ∨ c = d) : Commute (g false c i) (g true d j) := by
    apply commutatorElement_eq_one_iff_commute.mp
    rw [gen_cross hpq]
    have e : ¬ (i=j ∧ c≠d) := by tauto
    simp [e]
  have hcom (c d : Bool) (i : Fin b) (h : c ≠ d) : ⁅g false c i,g true d i⁆ = cen 1 := by
    rw [gen_cross hpq]; simp [h]
  have hf := write_rel f (fun i => centralLocal _ _ _ _ _ (cenComm 1) (cen_inv 1)
      (hcc false false i i (Or.inr rfl)).symm (hcc true true i i (Or.inr rfl)).symm
      (hcom true false i (by decide)) (hcom false true i (by decide)))
    (fun i j c d h => (hcc d c j i (Or.inl (ne_of_gt h))).symm)
    (by
      intro i j c d h
      change Commute ((cen 1)⁻¹ * g false c i * cen 1) (g true d j)
      have e : (cen 1 : Heis b)⁻¹ * g false c i * cen 1 = g false c i := by
        rw [mul_assoc, ← (cenComm 1 (g false c i)).eq, inv_mul_cancel_left]
      rw [e]; exact hcc c d i j (Or.inl (ne_of_lt h))) (gen_surf p q)
  let φ := PresentedGroup.toGroup hf
  have hz : φ (a12 b) = cen 1 := PresentedGroup.toGroup.of _
  refine ⟨φ,hz,⟨MonoidHom.range_eq_top.mp ?_,hz.trans_ne cen1⟩⟩
  have h := lower hb φ.rangeRestrict (fun he => cen1 (hz.symm.trans (congrArg Subtype.val he)))
  have e := Subgroup.card_mul_index φ.range
  have hp : 0 < Nat.card φ.range := Nat.card_pos
  have hpos : 0 < φ.range.index := Nat.card_pos
  apply Subgroup.index_eq_one.mp
  rw [← heis_card,← e] at h
  nlinarith

lemma equal_prime_of_power {G : Type*} [Group G] {x : G} {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ho : x^q = 1) (hn : x ≠ 1)
    (h : x^(p^k) = 1) : q = p := by
  have : Fact q.Prime := ⟨hq⟩
  have h' := orderOf_dvd_of_pow_eq_one h
  rw [orderOf_eq_prime ho hn] at h'
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h')

lemma other_exists {b : ℕ} (hb : 2 ≤ b) : ∃ (G : Type) (g : Group G),
    letI : Group G := g
    Finite G ∧ ¬ IsExtraspecial G ∧ ∃ π : PureBraidGroup b →* G, IsAdmissible b π := by
  classical
  obtain ⟨φ,hφ,_⟩ := heis_exists hb
  let C := Multiplicative (ZMod 3)
  let a : Generator b := some (false,false,⟨0,by omega⟩)
  let t : C := Multiplicative.ofAdd 1
  let f : Generator b → C := fun s => if s = a then t else 1
  have hfn : f none = 1 := rfl
  have hf := write_rel f
    (by intro i; constructor <;> simp [hfn,mul_comm])
    (fun _ _ _ _ _ => Commute.all _ _)
    (fun _ _ _ _ _ => Commute.all _ _)
    (by
      intro s
      rw [hfn,List.prod_eq_one]
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _))
  let ψ := PresentedGroup.toGroup hf
  let μ := φ.prod ψ
  have hA : (μ (a12 b)).1 = cen 1 := hφ
  have hB : (μ (braidGenerator b a)).2 = t := (PresentedGroup.toGroup.of hf).trans (if_pos rfl)
  refine ⟨μ.range,inferInstance,inferInstance,?_,μ.rangeRestrict,⟨?_,?_⟩⟩
  · rintro ⟨p,hp,hpG,-⟩
    obtain ⟨k,hk⟩ := hpG (μ.rangeRestrict (a12 b))
    obtain ⟨l,hl⟩ := hpG (μ.rangeRestrict (braidGenerator b a))
    let f₁ := (MonoidHom.fst (Heis b) C).comp μ.range.subtype
    let f₂ := (MonoidHom.snd (Heis b) C).comp μ.range.subtype
    have e₁ := congrArg (fun x => f₁ x) hk
    have e₂ := congrArg (fun x => f₂ x) hl
    simp only [map_pow,map_one] at e₁ e₂
    change (μ (a12 b)).1^(p^k) = 1 at e₁
    change (μ (braidGenerator b a)).2^(p^l) = 1 at e₂
    rw [hA] at e₁
    rw [hB] at e₂
    have p2 : 2 = p := equal_prime_of_power hp (by decide) (by simp [pow_two,cen]) cen1 e₁
    have p3 : 3 = p := equal_prime_of_power hp (by decide) (by decide) (by decide) e₂
    omega
  · rintro ⟨g,w,hw⟩
    exact ⟨w,Subtype.ext hw⟩
  · intro h
    exact cen1 (hA.symm.trans (congrArg (fun x : μ.range => x.val.1) h))

lemma gen_range {b : ℕ} {G : Type*} [Group G] (φ : PureBraidGroup b →* G) :
    φ.range = Subgroup.closure (Set.range (φ ∘ braidGenerator b)) := by
  apply le_antisymm
  · let H := Subgroup.closure (Set.range (φ ∘ braidGenerator b))
    let f : Generator b → H := fun s => ⟨φ (braidGenerator b s), Subgroup.subset_closure ⟨s,rfl⟩⟩
    have e : H.subtype.comp (FreeGroup.lift f) = φ.comp (PresentedGroup.mk (pureRelators b)) := by
      apply FreeGroup.ext_hom
      intro a
      simp [f, braidGenerator, PresentedGroup.of]
    rintro _ ⟨x, rfl⟩
    obtain ⟨y,rfl⟩ := PresentedGroup.mk_surjective (pureRelators b) x
    have eq := DFunLike.congr_fun e y
    exact eq ▸ (FreeGroup.lift f y).property
  · exact (Subgroup.closure_le _).mpr (by rintro _ ⟨a,rfl⟩; exact ⟨braidGenerator b a,rfl⟩)

noncomputable def regularEquiv {P : Type*} (H : Subgroup (Equiv.Perm P)) (p : P)
    (h : ∀ x y : P, ∃! g : H, g.val x = y) : H ≃ P :=
  Equiv.ofBijective (fun g : H => g.val p) (by
    constructor
    · intro g k e
      obtain ⟨r,_,hr⟩ := h p (k.val p)
      exact (hr g e).trans (hr k rfl).symm
    · intro y
      obtain ⟨g,hg,_⟩ := h p y
      exact ⟨g,hg⟩)

lemma perm_of_tuple {b n : ℕ} (f : Generator b → Equiv.Perm (Fin n)) (h : IsQuotientTuple f) :
    Nat.card ↥(permutationGroup f) = n ∧
      ∃ π : PureBraidGroup b →* ↥(permutationGroup f), IsAdmissible b π ∧
      ∀ s, (π (braidGenerator b s)).val = f s := by
  let H := permutationGroup f
  let φ := PresentedGroup.toGroup h.2.2.1
  have hgen (s : Generator b) : φ (braidGenerator b s) = f s := PresentedGroup.toGroup.of _
  have hr : φ.range = H := by rw [gen_range]; congr 2
  let π := φ.codRestrict H (fun x => hr ▸ (show φ x ∈ φ.range from ⟨x,rfl⟩))
  have hp (s : Generator b) : (π (braidGenerator b s)).val = f s := hgen s
  have hs : Function.Surjective π := by
    intro p
    obtain ⟨x,hx⟩ : p.val ∈ φ.range := hr.symm ▸ p.prop
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨?_,π,⟨hs,?_⟩,hp⟩
  · simpa using Nat.card_congr (regularEquiv H ⟨0,h.1⟩ h.2.2.2)
  · intro eq
    exact h.2.1 ((hp none).symm.trans (congrArg Subtype.val eq))

def leftReg {G : Type*} [Group G] (e : G ≃ Fin (Nat.card G)) : G →* Equiv.Perm (Fin (Nat.card G)) where
  toFun g := e.symm.trans ((Equiv.mulLeft g).trans e)
  map_one' := by ext i; simp
  map_mul' g h := by ext i; simp [Equiv.Perm.mul_apply]

lemma leftReg_apply {G : Type*} [Group G] (e : G ≃ Fin (Nat.card G)) (g : G) (i : Fin (Nat.card G)) :
    leftReg e g i = e (g * e.symm i) := rfl

lemma tuple_of_perm {b : ℕ} {G : Type*} [Group G] [Finite G] (π : PureBraidGroup b →* G)
    (h : IsAdmissible b π) : ∃ f : Generator b → Equiv.Perm (Fin (Nat.card G)),
      IsQuotientTuple f ∧ ∃ e : G ≃* ↥(permutationGroup f), ∀ s,
        (e (π (braidGenerator b s))).val = f s := by
  letI := Fintype.ofFinite G
  let E : G ≃ Fin (Nat.card G) := (Fintype.equivFin G).trans (finCongr (Nat.card_eq_fintype_card.symm))
  let ρ := leftReg E
  let φ := ρ.comp π
  let f := φ ∘ braidGenerator b
  have hρ : Function.Injective ρ := by
    intro g k eq
    have ev := congrArg (fun p : Equiv.Perm (Fin (Nat.card G)) => p (E 1)) eq
    apply E.injective
    simpa [ρ,leftReg_apply] using ev
  have hr : ρ.range = permutationGroup f := by
    change ρ.range = Subgroup.closure (Set.range (φ ∘ braidGenerator b))
    rw [← gen_range φ]
    ext p
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨w,rfl⟩ := h.1 g
      exact ⟨w,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨π w,rfl⟩
  let ψ := ρ.codRestrict (permutationGroup f) (fun x => hr ▸ (show ρ x ∈ ρ.range from ⟨x,rfl⟩))
  let e : G ≃* ↥(permutationGroup f) := MulEquiv.ofBijective ψ ⟨fun _ _ he => hρ (congrArg Subtype.val he),by
    intro p
    obtain ⟨g,hg⟩ : p.val ∈ ρ.range := hr.symm ▸ p.prop
    exact ⟨g,Subtype.ext hg⟩⟩
  have he (g : G) : (e g).val = ρ g := rfl
  refine ⟨f,⟨Nat.card_pos,?_,tuple_rel φ,?_⟩,e,fun _ => rfl⟩
  · intro eq
    exact h.2 (hρ (eq.trans (map_one ρ).symm))
  · intro x y
    refine ⟨e (E.symm y * (E.symm x)⁻¹), ?_, ?_⟩
    · change (e _).val x = y
      rw [he]
      change leftReg E (E.symm y * (E.symm x)⁻¹) x = y
      rw [leftReg_apply,inv_mul_cancel_right,Equiv.apply_symm_apply]
    · intro g hg
      change g.val x = y at hg
      rw [← e.apply_symm_apply g, he] at hg
      have eq := E.injective (by simpa [ρ,leftReg_apply] using hg : E (e.symm g * E.symm x) = E (E.symm y))
      rw [← e.apply_symm_apply g]
      exact congrArg e ((eq_mul_inv_iff_mul_eq).2 eq)

lemma conj_reg {b n : ℕ} (f₁ f₂ : Generator b → Equiv.Perm (Fin n))
    (h₁ : IsQuotientTuple f₁) (h₂ : IsQuotientTuple f₂) :
    Nonempty (↥(permutationGroup f₁) ≃* ↥(permutationGroup f₂)) ↔
      ∃ τ : Equiv.Perm (Fin n), ∀ p, p ∈ permutationGroup f₁ ↔ τ * p * τ⁻¹ ∈ permutationGroup f₂ := by
  let H := permutationGroup f₁
  let K := permutationGroup f₂
  constructor
  · rintro ⟨e⟩
    let o : Fin n := ⟨0,h₁.1⟩
    let E := regularEquiv H o h₁.2.2.2
    let F := regularEquiv K o h₂.2.2.2
    let τ : Equiv.Perm (Fin n) := E.symm.trans (e.toEquiv.trans F)
    have con (p : H) : τ * p.val = (e p).val * τ := by
      apply Equiv.ext
      intro y
      obtain ⟨q,rfl⟩ := E.surjective y
      simp only [Equiv.Perm.mul_apply]
      have hE : p.val (E q) = E (p*q) := rfl
      have ht (q : H) : τ (E q) = F (e q) := by simp [τ]
      rw [hE,ht,ht,map_mul]
      rfl
    have con' (p : H) : τ * p.val * τ⁻¹ = (e p).val := by rw [con, mul_inv_cancel_right]
    refine ⟨τ,fun p => ⟨fun hp => ?_,fun hp => ?_⟩⟩
    · rw [con' ⟨p,hp⟩]; exact (e ⟨p,hp⟩).prop
    · let q : H := e.symm ⟨τ * p * τ⁻¹,hp⟩
      have eq : τ * q.val * τ⁻¹ = τ * p * τ⁻¹ := by rw [con']; simp [q]
      have hq : q.val = p := by simpa using eq
      exact hq ▸ q.prop
  · rintro ⟨τ,h⟩
    let ψ : H →* K := ((MulAut.conj τ).toMonoidHom.comp H.subtype).codRestrict K (fun q => (h _).1 q.prop)
    refine ⟨MulEquiv.ofBijective ψ ⟨?_,?_⟩⟩
    · intro x y eq
      exact Subtype.ext ((MulAut.conj τ).injective (congrArg Subtype.val eq))
    · intro y
      let x : Equiv.Perm (Fin n) := (MulAut.conj τ).symm y.val
      have eq : MulAut.conj τ x = y.val := (MulAut.conj τ).apply_symm_apply _
      have hx : x ∈ H := (h x).2 (show MulAut.conj τ x ∈ K from eq.symm ▸ y.prop)
      exact ⟨⟨x,hx⟩,Subtype.ext eq⟩

end OMA.Mo350050

open OMA.Mo350050

theorem OMA.solution : type_of% @OMA.S_mo_350050.main := by
  intro b hb
  refine ⟨⟨?_,?_⟩,other_exists hb,fun n => perm_of_tuple,fun G _ _ => tuple_of_perm,fun n => conj_reg⟩
  · obtain ⟨φ,_,hφ⟩ := heis_exists hb
    exact ⟨Heis b,inferInstance,inferInstance,heis_card b,φ,hφ⟩
  · rintro n ⟨G,g,hG,rfl,φ,hφ⟩
    exact lower hb φ hφ.2
