import OMAStatements.S_arxiv_2410_08038

-- Problem: Double orthodontia formulas and Lascoux positivity
-- Upstream: formal-conjectures statements/arxiv-2410.08038.lean:0 (declaration OMA.S_arxiv_2410_08038.main)
-- Credit: @aliuyar1234

open OMA.S_arxiv_2410_08038
open scoped BigOperators
namespace Arxiv241008038
noncomputable section

section DividedDifferences

variable {n : ℕ}
abbrev Comp (n : ℕ) := Fin n → ℕ
abbrev F (n : ℕ) := FractionRing (Poly n)
abbrev emb := algebraMap (Poly n) (F n)
def x (i : Fin n) : F n := emb (MvPolynomial.X i)
def ren (s : Equiv.Perm (Fin n)) : F n ≃+* F n :=
  IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.renameEquiv ℤ s).toRingEquiv

lemma ren_emb (s : Equiv.Perm (Fin n)) (f : Poly n) :
    ren s (emb f) = emb (MvPolynomial.rename s f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
@[simp] lemma ren_x (s : Equiv.Perm (Fin n)) (i) : ren s (x i) = x (s i) := by
  simp [x, ren_emb]
lemma ren_comp (s t : Equiv.Perm (Fin n)) (f : F n) :
    ren s (ren t f) = ren (t.trans s) f := by
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Poly n) f
  simp only [map_div₀, ren_emb, MvPolynomial.rename_rename, Equiv.coe_trans]
abbrev sw (a b : Fin n) := Equiv.swap a b
abbrev R (a b : Fin n) := ren (sw a b)
@[simp] lemma RR (a b : Fin n) (f : F n) : R a b (R a b f) = f := by
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (Poly n) f
  have h : (⇑(sw a b) ∘ ⇑(sw a b)) = id := funext fun i => Equiv.swap_apply_self _ _ _
  simp [ren_emb, MvPolynomial.rename_rename, h]
lemma diff_ne {a b : Fin n} (h : a ≠ b) : x a - x b ≠ 0 :=
  sub_ne_zero.mpr fun e => h (MvPolynomial.X_injective (IsFractionRing.injective _ _ e))

def coef (a b : Fin n) : F n := x a * (1 - x b) / (x a - x b)
@[simp] lemma ren_coef (s : Equiv.Perm (Fin n)) (a b) :
    ren s (coef a b) = coef (s a) (s b) := by simp [coef]
lemma coef_rev {a b : Fin n} (hab : a ≠ b) : coef b a = 1 - coef a b := by
  unfold coef
  rw [show x b - x a = -(x a - x b) by ring]
  field_simp [diff_ne hab]
  ring
-- This three-variable identity gives the coefficients of the braid relation.
lemma coef_three {a b c : Fin n} (h : a ≠ b) (k : b ≠ c) (l : a ≠ c) :
    coef a b * coef b c = (coef a b + coef b c - 1) * coef a c := by
  unfold coef
  field_simp [diff_ne h, diff_ne k, diff_ne l]
  ring

def D (a b : Fin n) (f : F n) : F n := coef a b * f + coef b a * R a b f
lemma D_add (a b : Fin n) (f g : F n) : D a b (f + g) = D a b f + D a b g := by
  simp only [D, map_add]
  ring
lemma D_sub (a b : Fin n) (f g : F n) : D a b (f - g) = D a b f - D a b g := by
  simp only [D, map_sub]
  ring
lemma D_symm (a b : Fin n) (f : F n) : R a b (D a b f) = D a b f := by
  simp [D, sw, add_comm]
lemma D_fixed {a b : Fin n} (hab : a ≠ b) {f : F n} (h : R a b f = f) : D a b f = f := by
  rw [D, h, coef_rev hab]
  ring
lemma D_idem {a b : Fin n} (hab : a ≠ b) (f : F n) : D a b (D a b f) = D a b f :=
  D_fixed hab (D_symm _ _ _)
lemma D_factor {a b : Fin n} {f : F n} (h : R a b f = f) (g : F n) :
    D a b (f*g) = f * D a b g := by
  simp only [D, map_mul, h]
  ring
lemma D_frac (a b : Fin n) (f : F n) :
    D a b f = (x a * (1-x b)*f - x b*(1-x a)*R a b f) / (x a-x b) := by
  simp only [D, coef, show x b - x a = -(x a - x b) by ring, div_neg]
  ring
lemma recurrence {L : Comp n → Poly n} (hL : IsLascoux L) (α : Comp n)
    {a b : Fin n} (h : a.val+1=b.val) (v : α a < α b) :
    emb (L α) = D a b (emb (L (α ∘ sw a b))) := by
  have hn : a ≠ b := fun e => by subst b; omega
  rw [D_frac, eq_div_iff (diff_ne hn), mul_comm]
  have e := congrArg (emb (n := n)) (hL.2 α a b h v)
  simpa only [map_sub, map_mul, MvPolynomial.rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, map_one, x, ren_emb] using e

end DividedDifferences

section OperatorRelations

variable {n : ℕ}

lemma R_far {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (f : F n) : R a b (R c d f) = R c d (R a b f) := by
  rw [ren_comp, ren_comp]
  apply congrArg (fun s : Equiv.Perm (Fin n) => ren s f)
  ext i
  by_cases h : i = a <;> by_cases k : i = b <;> by_cases l : i = c <;> by_cases m : i = d <;>
    simp_all [sw, Equiv.swap_apply_def, Equiv.trans_apply, hac.symm, had.symm, hbc.symm, hbd.symm]
lemma D_far {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (f : F n) : D a b (D c d f) = D c d (D a b f) := by
  simp only [D, map_add, map_mul, ren_coef, Equiv.swap_apply_of_ne_of_ne hac had,
    Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
    Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, R_far hac had hbc hbd]
  ring
lemma R_three {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (f : F n) :
    R a b (R b c (R a b f)) = R b c (R a b (R b c f)) := by
  simp only [ren_comp]
  apply congrArg (fun s : Equiv.Perm (Fin n) => ren s f)
  ext i
  by_cases h : i = a <;> by_cases k : i = b <;> by_cases l : i = c <;>
    simp_all [sw, Equiv.swap_apply_def, Equiv.trans_apply, hab.symm, hbc.symm, hac.symm]

lemma braid_scalar {K : Type*} [Field K] (a b c f g h i j k : K)
    (r : a*b = (a+b-1)*c) :
    a*(b*(a*f+(1-a)*g)+(1-b)*(c*h+(1-c)*j)) +
      (1-a)*(c*((1-a)*g+a*f)+(1-c)*(b*i+(1-b)*k)) =
    b*(a*(b*f+(1-b)*h)+(1-a)*(c*g+(1-c)*i)) +
      (1-b)*(c*((1-b)*h+b*f)+(1-c)*(a*j+(1-a)*k)) := by
  linear_combination ((a-b)*f+(1-a)*g-(1-b)*h)*r

lemma D_braid {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (f : F n) :
    D a b (D b c (D a b f)) = D b c (D a b (D b c f)) := by
  simp only [D, map_add, map_mul, ren_coef, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne hab hac,
    RR, R_three hab hbc hac]
  simp only [coef_rev hab, coef_rev hbc, coef_rev hac]
  exact braid_scalar (coef a b) (coef b c) (coef a c) f (R a b f) (R b c f) (R a b (R b c f)) (R b c (R a b f)) (R b c (R a b (R b c f))) (coef_three hab hbc hac)

end OperatorRelations

section AdjacentSorting

variable {n : ℕ}

structure Adj (n : ℕ) where
  l : Fin n
  r : Fin n
  step : l.val + 1 = r.val

namespace Adj
variable (j : Adj n)
abbrev s := sw j.l j.r
abbrev op := D j.l j.r
def flip {A : Type*} (v : Fin n → A) := v ∘ j.s
lemma ne : j.l ≠ j.r := by have := j.step; intro e; rw [e] at this; omega
@[simp] lemma s_l : j.s j.l = j.r := Equiv.swap_apply_left ..
@[simp] lemma s_r : j.s j.r = j.l := Equiv.swap_apply_right ..
@[simp] lemma flip_l {A : Type*} (v : Fin n → A) : j.flip v j.l = v j.r := by simp [flip]
@[simp] lemma flip_r {A : Type*} (v : Fin n → A) : j.flip v j.r = v j.l := by simp [flip]
@[simp] lemma flip_flip {A : Type*} (v : Fin n → A) : j.flip (j.flip v) = v := by
  funext i
  simp [flip, s, sw]
lemma flip_other {A : Type*} (v : Fin n → A) {i : Fin n} (h : i ≠ j.l) (k : i ≠ j.r) :
    j.flip v i = v i := congrArg v (Equiv.swap_apply_of_ne_of_ne h k)
lemma eq_of_l {k : Adj n} (h : j.l = k.l) : j = k := by
  have h' : j.r = k.r := Fin.ext (by rw [← j.step, ← k.step, h])
  cases j; cases k; congr
end Adj

-- Each swap of a strict ascent lowers the position-weighted sum.
def moment (a : Comp n) := ∑ i, i.val * a i
lemma sum_pair {M : Type*} [AddCommMonoid M] (j : Adj n) (f : Fin n → M) :
    ∑ i, f i = (∑ i ∈ (Finset.univ.erase j.l).erase j.r, f i) + f j.r + f j.l := by
  rw [Finset.sum_erase_add _ _ (by simp [j.ne.symm]), Finset.sum_erase_add _ _ (by simp)]
lemma moment_flip (j : Adj n) (a : Comp n) (h : a j.l < a j.r) :
    moment (j.flip a) < moment a := by
  unfold moment
  rw [sum_pair j, sum_pair j (fun i => i.val * a i)]
  have he : ∀ i ∈ (Finset.univ.erase j.l).erase j.r, j.flip a i = a i := by
    intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    exact j.flip_other _ hi.2 hi.1
  simp only [Finset.sum_congr rfl (fun i hi => congrArg (i.val * ·) (he i hi)),
    Adj.flip_l, Adj.flip_r]
  rw [← j.step]
  simp only [Nat.add_mul, one_mul]
  omega

lemma sorted_or_step (a : Comp n) :
    Antitone a ∨ ∃ j : Adj n, a j.l < a j.r := by
  by_contra! h
  apply h.1
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n => exact Fin.antitone_iff_succ_le.mpr fun i => h.2 ⟨i.castSucc,i.succ,rfl⟩

lemma sort_induction {P : Comp n → Prop}
    (base : ∀ a, Antitone a → P a)
    (step : ∀ a (j : Adj n), a j.l < a j.r → P (j.flip a) → P a)
    (a : Comp n) : P a := by
  induction a using (measure moment).wf.induction with
  | h a ih =>
    rcases sorted_or_step a with ha | ⟨j,h⟩
    · exact base a ha
    · exact step a j h (ih _ (moment_flip j a h))

lemma weight_flip (j : Adj n) (a : Comp n) : weight (j.flip a) = weight a :=
  Equiv.sum_comp j.s a

def mon (a : Comp n) : F n := emb (baseMonomial a)
lemma mon_eq (a : Comp n) : mon a = ∏ i, x i ^ a i := by
  simp [mon, baseMonomial, x, map_prod]
lemma ren_mon (j : Adj n) (a : Comp n) : ren j.s (mon a) = mon (j.flip a) := by
  simp only [mon_eq, map_prod, map_pow, ren_x]
  rw [← Equiv.prod_comp j.s (fun i => x i ^ j.flip a i)]
  simp [Adj.flip, Adj.s, sw]

end AdjacentSorting

section BasisAction

namespace Adj
variable {n : ℕ} {j k : Adj n}

def Far (j k : Adj n) := j.l ≠ k.l ∧ j.l ≠ k.r ∧ j.r ≠ k.l ∧ j.r ≠ k.r
def Touch (j k : Adj n) := j.r = k.l ∨ k.r = j.l
lemma classify (j k : Adj n) : j = k ∨ j.Far k ∨ j.Touch k := by
  by_cases a : j.l = k.l
  · exact Or.inl (j.eq_of_l a)
  by_cases b : j.r = k.l
  · exact Or.inr (.inr (.inl b))
  by_cases c : k.r = j.l
  · exact Or.inr (.inr (.inr c))
  exact Or.inr (.inl ⟨a, Ne.symm c,b, fun e => a (Fin.ext (by
    have := j.step; have := k.step; have := congrArg Fin.val e; omega))⟩)
lemma Far.op_comm (h : j.Far k) (f : F n) : j.op (k.op f) = k.op (j.op f) :=
  D_far h.1 h.2.1 h.2.2.1 h.2.2.2 f
lemma Far.flip_l {A : Type*} (h : j.Far k) (v : Fin n → A) : k.flip v j.l = v j.l :=
  k.flip_other _ h.1 h.2.1
lemma Far.flip_r {A : Type*} (h : j.Far k) (v : Fin n → A) : k.flip v j.r = v j.r :=
  k.flip_other _ h.2.2.1 h.2.2.2
lemma Far.symm (h : j.Far k) : k.Far j := ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩
lemma Far.flip_comm {A : Type*} (h : j.Far k) (v : Fin n → A) :
    j.flip (k.flip v) = k.flip (j.flip v) := by
  funext i
  by_cases jl : i=j.l
  · simp [jl,h.flip_l,h.flip_r]
  by_cases jr : i=j.r
  · simp [jr,h.flip_l,h.flip_r]
  by_cases kl : i=k.l
  · simp [kl,h.symm.flip_l,h.symm.flip_r]
  by_cases kr : i=k.r
  · simp [kr,h.symm.flip_l,h.symm.flip_r]
  simp [flip_other _ _ jl jr, flip_other _ _ kl kr]

lemma Touch.symm (h : j.Touch k) : k.Touch j := h.elim Or.inr Or.inl

lemma Touch.op_braid (h : j.Touch k) (f : F n) :
    j.op (k.op (j.op f)) = k.op (j.op (k.op f)) := by
  rcases j with ⟨a,b,ab⟩
  rcases k with ⟨c,d,cd⟩
  rcases h with (h|h) <;> dsimp at h <;> subst_vars
  · exact D_braid (by grind) (by grind) (by grind) f
  · exact (D_braid (by grind) (by grind) (by grind) f).symm

lemma Touch.pairs {A : Type*} (h : j.Touch k) (v : Fin n → A) :
    j.flip (k.flip v) k.l = v j.l ∧ j.flip (k.flip v) k.r = v j.r := by
  rcases j with ⟨a,b,ab⟩
  rcases k with ⟨c,d,cd⟩
  rcases h with (h|h) <;> dsimp at h <;> subst_vars <;>
    simp [flip,s,sw, Equiv.swap_apply_def] <;> grind
lemma Touch.middle (h : j.Touch k) (a : Comp n) (hj : a j.l ≤ a j.r)
    (hk : a k.l < a k.r) : k.flip a j.l < k.flip a j.r := by
  rcases j with ⟨u,v,uv⟩
  rcases k with ⟨w,z,wz⟩
  rcases h with (h|h) <;> dsimp at h hj hk <;> subst_vars <;>
    simp [flip,s,sw, Equiv.swap_apply_def] <;> grind
lemma Touch.middleDown (h : j.Touch k) (a : Comp n) (hj : a j.l > a j.r)
    (hk : a k.l > a k.r) : k.flip a j.l > k.flip a j.r := by
  rcases j with ⟨u,v,uv⟩
  rcases k with ⟨w,z,wz⟩
  rcases h with (h|h) <;> dsimp at h hj hk <;> subst_vars <;>
    simp [flip,s,sw, Equiv.swap_apply_def] <;> grind
lemma Touch.flip_braid {A : Type*} (h : j.Touch k) (v : Fin n → A) :
    j.flip (k.flip (j.flip v)) = k.flip (j.flip (k.flip v)) := by
  rcases j with ⟨a,b,ab⟩
  rcases k with ⟨c,d,cd⟩
  rcases h with (h|h) <;> dsimp at h <;> subst_vars <;> funext i <;>
    simp only [flip,Function.comp_apply,s,sw,Equiv.swap_apply_def] <;> grind
end Adj

lemma flip_equal {n : ℕ} {A : Type*} (j : Adj n) (v : Fin n → A) (h : v j.l = v j.r) :
    j.flip v = v := by
  funext i
  by_cases e : i = j.l
  · simp [e,h]
  by_cases b : i = j.r
  · simp [b,h]
  exact j.flip_other _ e b

lemma adjRec {n : ℕ} {L : Comp n → Poly n} (hL : IsLascoux L) {a : Comp n}
    (j : Adj n) (h : a j.l < a j.r) : emb (L a) = j.op (emb (L (j.flip a))) :=
  recurrence hL a j.step h

-- For equal neighboring entries, move a strict ascent past the pair using the braid relation.
lemma op_tie {n : ℕ} {L : Comp n → Poly n} (hL : IsLascoux L) (a : Comp n) :
    ∀ j : Adj n, a j.l = a j.r → j.op (emb (L a)) = emb (L a) := by
  induction a using (measure moment).wf.induction with
  | h a ih =>
    intro j he
    rcases sorted_or_step a with ha | ⟨k,hk⟩
    · rw [hL.1 a ha]
      apply D_fixed j.ne
      change ren j.s (mon a) = mon a
      rw [ren_mon, flip_equal _ _ he]
    rcases j.classify k with rfl | hf | ht
    · omega
    · rw [adjRec hL k hk, hf.op_comm, ih _ (moment_flip k a hk) j (by
        rw [hf.flip_l,hf.flip_r,he])]
    · have h2 := ht.middle a he.le hk
      have h3 := ht.pairs a
      have h4 := ih _ (lt_trans (moment_flip j _ h2) (moment_flip k a hk)) k
        (h3.1.trans (he.trans h3.2.symm))
      rw [adjRec hL k hk, adjRec hL j h2, ht.op_braid, h4]

lemma op_basis {n : ℕ} {L : Comp n → Poly n} (hL : IsLascoux L) (j : Adj n) (a : Comp n) :
    ∃ b, weight b = weight a ∧ j.op (emb (L a)) = emb (L b) := by
  rcases lt_trichotomy (a j.l) (a j.r) with h | h | h
  · exact ⟨a,rfl,by rw [adjRec hL j h]; exact D_idem j.ne _⟩
  · exact ⟨a,rfl,op_tie hL a j h⟩
  · exact ⟨j.flip a,weight_flip j a,by
      have eq := adjRec hL (a := j.flip a) j (by simpa using h)
      simpa only [Adj.flip_flip] using eq.symm⟩

end BasisAction

section ReducedWords

variable {n : ℕ}

/-- A permutation built from increasing adjacent swaps, together with the corresponding
    product of divided-difference operators. The natural number counts the swaps. -/
inductive Rep (n : ℕ) : ℕ → Comp n → (F n → F n) → Prop where
  | start : Rep n 0 Fin.val id
  | step {m u T} (p : Rep n m u T) (j : Adj n) (h : u j.l < u j.r) :
      Rep n (m+1) (j.flip u) (T ∘ j.op)

-- A descent can be moved to the end of the word. The overlapping case rewrites three swaps.
lemma exchange {m : ℕ} {u : Comp n} {T} (rep : Rep n m u T) (j : Adj n) (d : u j.l > u j.r) :
    ∃ b U, m = b+1 ∧ Rep n b (j.flip u) U ∧ T = U ∘ j.op := by
  induction m using Nat.strong_induction_on generalizing u T j with
  | h m ih =>
    cases rep with
    | start => have := j.step; omega
    | @step p v V prev k hk =>
      rcases j.classify k with rfl | hf | ht
      · exact ⟨p,V,rfl,by simpa using prev,rfl⟩
      · have d' : v j.l > v j.r := by simpa only [hf.flip_l,hf.flip_r] using d
        obtain ⟨b,U,rfl,pu,rfl⟩ := ih p (by omega) prev j d'
        have hk' : j.flip v k.l < j.flip v k.r := by simpa only [hf.symm.flip_l,hf.symm.flip_r] using hk
        exact ⟨b+1,U ∘ k.op,rfl,hf.flip_comm v ▸ (pu.step k hk'),by
          funext f
          exact congrArg U (hf.op_comm f)⟩
      · have downK : k.flip v k.l > k.flip v k.r := by simpa only [Adj.flip_l,Adj.flip_r] using hk
        have d' := ht.middleDown (k.flip v) d downK
        rw [Adj.flip_flip] at d'
        obtain ⟨b,U,rfl,pu,rfl⟩ := ih p (by omega) prev j d'
        have hpair := ht.pairs (k.flip v)
        rw [Adj.flip_flip] at hpair
        have d'' : j.flip v k.l > j.flip v k.r := by rw [hpair.1,hpair.2]; exact d
        obtain ⟨c,W,rfl,pw,rfl⟩ := ih b (by omega) pu k d''
        have h1 := ht.symm.pairs v
        have h2 := ht.pairs (j.flip v)
        have first := pw.step j (by rw [h1.1,h1.2]; exact hk)
        have next := first.step k (by rw [h2.1,h2.2,Adj.flip_l,Adj.flip_r]; exact d')
        have e : k.flip (j.flip (k.flip (j.flip v))) = j.flip (k.flip v) := by
          rw [← ht.flip_braid,Adj.flip_flip]
        rw [e] at next
        exact ⟨c+2,(W ∘ j.op) ∘ k.op,rfl,next,by
          funext f
          exact congrArg W (ht.op_braid f).symm⟩

lemma Rep.absorb {m : ℕ} {u : Comp n} {T} (p : Rep n m u T) (j : Adj n) (d : u j.l > u j.r)
    (f : F n) : T (j.op f) = T f := by
  obtain ⟨_,U,_,_,rfl⟩ := exchange p j d
  exact congrArg U (D_idem j.ne f)

lemma Rep.inj {m : ℕ} {u : Comp n} {T} (p : Rep n m u T) : Function.Injective u := by
  induction p with
  | start => exact Fin.val_injective
  | step _ j _ ih => exact ih.comp j.s.injective

lemma Rep.add {m : ℕ} {u : Comp n} {T} (p : Rep n m u T) (f g : F n) :
    T (f+g) = T f + T g := by
  induction p generalizing f g with
  | start => rfl
  | step _ j _ ih => exact (congrArg _ (D_add j.l j.r f g)).trans (ih _ _)
lemma Rep.sub {m : ℕ} {u : Comp n} {T} (p : Rep n m u T) (f g : F n) :
    T (f-g) = T f - T g := by
  induction p generalizing f g with
  | start => rfl
  | step _ j _ ih => exact (congrArg _ (D_sub j.l j.r f g)).trans (ih _ _)
lemma Rep.zero {m : ℕ} {u : Comp n} {T} (p : Rep n m u T) : T 0 = 0 := by
  simpa using p.sub 0 0

end ReducedWords

section Multipliers

variable {n : ℕ}

def fac (u : Comp n) (i : ℕ) (j : Fin n) : F n := if u j < i then x j else 1 - x j
def M (u : Comp n) (i : ℕ) : F n := ∏ j, fac u i j
lemma M_ren (j : Adj n) (u : Comp n) (i : ℕ) : ren j.s (M u i) = M (j.flip u) i := by
  simp only [M, map_prod]
  rw [← Equiv.prod_comp j.s (fac (j.flip u) i)]
  apply Finset.prod_congr rfl
  intro t _
  by_cases h : u t < i <;> simp [fac,Adj.flip,Adj.s,sw,h]

def outsidePair (j : Adj n) := (Finset.univ.erase j.l).erase j.r
lemma prod_pair {A : Type*} [CommMonoid A] (j : Adj n) (f : Fin n → A) :
    ∏ k, f k = (∏ k ∈ outsidePair j, f k) * f j.r * f j.l := by
  unfold outsidePair
  rw [Finset.prod_erase_mul _ _ (by simp [j.ne.symm]), Finset.prod_erase_mul _ _ (by simp)]

lemma M_parts (j : Adj n) (u : Comp n) (i : ℕ) :
    ∃ z, M u i = z * fac u i j.r * fac u i j.l ∧
      M (j.flip u) i = z * fac (j.flip u) i j.r * fac (j.flip u) i j.l := by
  use ∏ k ∈ outsidePair j, fac u i k
  refine ⟨prod_pair j _,?_⟩
  rw [M,prod_pair j]
  congr 2
  apply Finset.prod_congr rfl
  intro t ht
  simp only [outsidePair,Finset.mem_erase,Finset.mem_univ,and_true] at ht
  rw [fac,fac,j.flip_other u ht.2 ht.1]

-- Moving the multiplier past one operator produces a correction supported on the swapped pair.
lemma M_D (j : Adj n) (u : Comp n) (i : ℕ) (f : F n) :
    M u i * j.op f = j.op (M (j.flip u) i * f) +
      coef j.l j.r * (M u i - M (j.flip u) i) * f := by
  simp only [D,map_mul,M_ren,Adj.flip_flip]
  ring
lemma M_10 (j : Adj n) (u : Comp n) (i : ℕ) (hl : u j.l < i) (hr : ¬u j.r < i) (f : F n) :
    M u i * j.op f = j.op (M (j.flip u) i * f) + M u i * f := by
  rw [M_D]
  congr 1
  obtain ⟨z,h,h'⟩ := M_parts j u i
  rw [h,h']
  simp only [fac,Adj.flip_l,Adj.flip_r,if_pos hl,if_neg hr,coef]
  field_simp [diff_ne j.ne]
  ring
lemma M_01 (j : Adj n) (u : Comp n) (i : ℕ) (hl : ¬u j.l < i) (hr : u j.r < i) (f : F n) :
    M u i * j.op f = j.op (M (j.flip u) i * f) - M (j.flip u) i * f := by
  rw [M_D,sub_eq_add_neg]
  congr 1
  obtain ⟨z,h,h'⟩ := M_parts j u i
  rw [h,h']
  simp only [fac,Adj.flip_l,Adj.flip_r,if_pos hr,if_neg hl,coef]
  field_simp [diff_ne j.ne]
  ring
lemma M_same (j : Adj n) (u : Comp n) (i : ℕ) (h : u j.l < i ↔ u j.r < i) :
    M (j.flip u) i = M u i := by
  obtain ⟨z,hu,hv⟩ := M_parts j u i
  rw [hv,hu]
  by_cases hl : u j.l < i
  · simp [fac,hl,h.mp hl]
  · simp [fac,hl,mt h.mpr hl]
lemma M_comm (j : Adj n) (u : Comp n) (i : ℕ) (h : u j.l < i ↔ u j.r < i) (f : F n) :
    M u i * j.op f = j.op (M u i * f) := by
  rw [M_D,M_same j u i h]
  ring

end Multipliers

section SignedSums

variable {n : ℕ}

def term (L : Comp n → Poly n) (w : ℕ) (b : Comp n) : F n :=
  (-1)^(weight b + w) * emb (L b)

/-- Finite sums of basis terms carrying the sign prescribed by the reference weight. -/
inductive Pos (L : Comp n → Poly n) (w : ℕ) : F n → Prop where
  | zero : Pos L w 0
  | gen (b) : Pos L w (term L w b)
  | add {f g} : Pos L w f → Pos L w g → Pos L w (f+g)

namespace Pos
variable {L : Comp n → Poly n} {w : ℕ} {f g : F n}
lemma basis (b : Comp n) : Pos L (weight b) (emb (L b)) := by
  simpa [term,← two_mul,pow_mul] using (gen (L := L) (w := weight b) b)
lemma next_neg (h : Pos L (w+1) f) : Pos L w (-f) := by
  induction h with
  | zero => simpa using (zero (L := L) (w := w))
  | gen b => simpa [term,← Nat.add_assoc,pow_succ] using (gen (L := L) (w := w) b)
  | add _ _ h1 h2 => simpa [neg_add] using h2.add h1
lemma diff (h : Pos L w f) (k : Pos L (w+1) g) : Pos L w (f-g) := by
  simpa only [sub_eq_add_neg] using h.add k.next_neg
lemma op (hL : IsLascoux L) (j : Adj n) (h : Pos L w f) : Pos L w (j.op f) := by
  induction h with
  | zero =>
    have e : j.op 0 = 0 := by simp [Adj.op,D]
    rw [e]
    exact zero
  | gen b =>
    obtain ⟨c,hc,eq⟩ := op_basis hL j b
    change Pos L w (D j.l j.r ((-1)^(weight b+w) * emb (L b)))
    rw [D_factor (by simp : R j.l j.r ((-1 : F n)^(weight b+w)) = _)]
    change Pos L w (_ * j.op (emb (L b)))
    rw [eq,← hc]
    exact gen c
  | add _ _ h1 h2 =>
    change Pos L w (D j.l j.r (_ + _))
    rw [D_add]
    exact h1.add h2
lemma rep (hL : IsLascoux L) {m u T} (p : Rep n m u T) (h : Pos L w f) : Pos L w (T f) := by
  induction p generalizing f with
  | start => exact h
  | step _ j _ ih => exact ih (h.op hL j)
lemma outputs (h : Pos L w f) : ∃ bs : List (Comp n), (bs.map (term L w)).sum = f := by
  induction h with
  | zero => exact ⟨[],rfl⟩
  | gen b => exact ⟨[b],by simp⟩
  | add _ _ h1 h2 =>
    obtain ⟨b,rfl⟩ := h1
    obtain ⟨c,rfl⟩ := h2
    exact ⟨b++c,by simp⟩

lemma witnesses {i : ℕ} {a : Comp n} (h : Pos L (weight a + i) (emb (initialProduct i * L a))) :
    ∃ (support : Finset (Comp n)) (c : Comp n → ℕ),
      initialProduct i * L a =
        ∑ b ∈ support, MvPolynomial.C ((-1 : ℤ)^(weight b + weight a + i) * c b) * L b := by
  classical
  obtain ⟨bs,eq⟩ := h.outputs
  use bs.toFinset,bs.count
  apply IsFractionRing.injective (Poly n) (F n)
  rw [← eq,Finset.sum_list_map_count]
  simp only [map_sum,map_mul,map_pow,map_neg,map_one,term,Nat.add_assoc,nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp [mul_assoc,mul_comm,mul_left_comm]
end Pos

end SignedSums

section ConstantBlocks

variable {n : ℕ}

def tailProd (T : Finset (Fin n)) : F n := ∏ t ∈ T, (1-x t)
def Compatible (g : Comp n) (T : Finset (Fin n)) :=
  ∀ j : Adj n, g j.l = g j.r → j.r ∈ T → j.l ∈ T

def bump (g : Comp n) (k : Fin n) : Comp n := fun i => g i + if i=k then 1 else 0
lemma weight_bump (g : Comp n) (k : Fin n) : weight (bump g k) = weight g + 1 := by
  simp [weight,bump,Finset.sum_add_distrib]
lemma mon_bump (g : Comp n) (k : Fin n) : mon (bump g k) = mon g * x k := by
  simp only [mon_eq,bump,pow_add,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single k (fun i _ hik => by simp [hik]) (by simp)]
  simp

lemma D_left (j : Adj n) : j.op (1-x j.l) = (1-x j.l)*(1-x j.r) := by
  rw [Adj.op,D_frac]
  simp only [map_sub,map_one,ren_x,Equiv.swap_apply_left]
  field_simp [diff_ne j.ne]

lemma tail_erase {T : Finset (Fin n)} {k : Fin n} (hk : k ∈ T) :
    tailProd T = tailProd (T.erase k) * (1-x k) :=
  (Finset.prod_erase_mul _ _ hk).symm

-- In a constant run, applying the left operator supplies the next missing factor.
lemma extend_block (j : Adj n) (g : Comp n) (he : g j.l = g j.r) (T : Finset (Fin n))
    (hl : j.l ∈ T) (hr : j.r ∈ T) :
    j.op (mon g * tailProd (T.erase j.r)) = mon g * tailProd T := by
  have hl' : j.l ∈ T.erase j.r := Finset.mem_erase.mpr ⟨j.ne,hl⟩
  let V := (T.erase j.r).erase j.l
  have hV : ren j.s (tailProd V) = tailProd V := by
    simp only [tailProd,map_prod,map_sub,map_one,ren_x]
    apply Finset.prod_congr rfl
    intro t ht
    simp only [V,Finset.mem_erase] at ht
    rw [show j.s t=t from Equiv.swap_apply_of_ne_of_ne ht.1 ht.2.1]
  have fixed : ren j.s (mon g * tailProd V) = mon g * tailProd V := by
    rw [map_mul,hV,ren_mon,flip_equal _ _ he]
  rw [tail_erase hr,tail_erase hl']
  change j.op (mon g * (tailProd V * (1-x j.l))) =
    mon g * (tailProd V * (1-x j.l) * (1-x j.r))
  rw [← mul_assoc,show j.op (mon g * tailProd V * (1-x j.l)) =
    (mon g * tailProd V) * j.op (1-x j.l) from D_factor fixed _,D_left]
  ring

lemma bump_sorted (g : Comp n) (hg : Antitone g) (k : Fin n)
    (h : ¬∃ j : Adj n, j.r = k ∧ g j.l = g k) : Antitone (bump g k) := by
  rcases sorted_or_step (bump g k) with hs | ⟨j,hj⟩
  · exact hs
  have hle : j.l ≤ j.r := Fin.le_iff_val_le_val.mpr (by have := j.step; omega)
  have := hg hle
  by_cases e : j.r=k
  · have ne := fun hh : g j.l = g k => h ⟨j,e,hh⟩
    simp [bump,e] at hj
    rw [e] at this
    exact False.elim (ne (by omega))
  · simp only [bump,if_neg e,Nat.add_zero] at hj
    omega

lemma compatible_erase {g : Comp n} {T : Finset (Fin n)} {k : Fin n}
    (hm : ∀ t ∈ T, t ≤ k) (hc : Compatible g T) :
    Compatible g (T.erase k) ∧ Compatible (bump g k) (T.erase k) := by
  have aux (j : Adj n) (hr : j.r ∈ T.erase k) : j.l ≠ k := by
    have := hm _ (Finset.mem_of_mem_erase hr)
    have := j.step
    intro eq
    subst k
    omega
  constructor
  · intro j he hr
    exact Finset.mem_erase.mpr ⟨aux j hr,hc j he (Finset.mem_of_mem_erase hr)⟩
  · intro j he hr
    have nl := aux j hr
    have nr := (Finset.mem_erase.mp hr).1
    simp only [bump,if_neg nl,if_neg nr,Nat.add_zero] at he
    exact Finset.mem_erase.mpr ⟨nl,hc j he (Finset.mem_of_mem_erase hr)⟩

-- Peel the rightmost complement factor. Inside a run use the operator. At its first
-- position split off a monomial of weight one higher.
lemma block_pos {L : Comp n → Poly n} (hL : IsLascoux L) (T : Finset (Fin n)) (g : Comp n)
    (hg : Antitone g) (hc : Compatible g T) :
    Pos L (weight g) (mon g * tailProd T) := by
  classical
  induction T using Finset.strongInductionOn generalizing g with
  | _ T ih =>
    by_cases hn : T.Nonempty
    · let k := T.max' hn
      have hk : k ∈ T := Finset.max'_mem _ _
      have hm : ∀ t ∈ T, t ≤ k := fun t ht => T.le_max' t ht
      have ss := Finset.erase_ssubset hk
      obtain ⟨h0,h1⟩ := compatible_erase hm hc
      have p := ih _ ss g hg h0
      by_cases hj : ∃ j : Adj n, j.r=k ∧ g j.l=g k
      · obtain ⟨j,ej,eq⟩ := hj
        have hr : j.r ∈ T := ej ▸ hk
        have he : g j.l=g j.r := ej ▸ eq
        rw [← extend_block j g he T (hc j he hr) hr, ej]
        exact p.op hL j
      · have q := ih _ ss (bump g k) (bump_sorted g hg k hj) h1
        rw [weight_bump,mon_bump] at q
        rw [tail_erase hk,show mon g * (tailProd (T.erase k)*(1-x k)) =
          mon g * tailProd (T.erase k) - mon g * x k * tailProd (T.erase k) by ring]
        exact p.diff q
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simpa [tailProd,mon,hL.1 g hg] using (Pos.basis (L := L) g)

end ConstantBlocks

section Positivity

variable {n : ℕ}

def raised (a u : Comp n) (i : ℕ) : Comp n := fun j => a j + if u j < i then 1 else 0
def rest (u : Comp n) (i : ℕ) := Finset.univ.filter fun k => ¬u k < i

lemma factor_mon (a u : Comp n) (i : ℕ) :
    M u i * mon a = mon (raised a u i) * tailProd (rest u i) := by
  simp only [M,mon_eq,tailProd,rest,Finset.prod_filter,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  by_cases h : u t < i <;> simp [fac,raised,h,pow_succ,mul_comm]

lemma Rep.prefixCount {u : Comp n} {m T} (p : Rep n m u T) {i : ℕ} (hi : i ≤ n) :
    (∑ k, if u k < i then 1 else 0 : ℕ) = i := by
  induction p with
  | start => simp [Finset.sum_boole,Fin.card_filter_val_lt,Nat.min_eq_right hi]
  | @step m u T _ j _ ih =>
    exact (Equiv.sum_comp j.s (fun k => if u k < i then 1 else 0)).trans ih
lemma raised_weight {u : Comp n} {m T} (p : Rep n m u T) {i : ℕ} (hi : i ≤ n) (a : Comp n) :
    weight (raised a u i) = weight a + i := by
  simp only [weight,raised,Finset.sum_add_distrib,p.prefixCount hi]

lemma terminal {L : Comp n → Poly n} (hL : IsLascoux L) (a : Comp n) (ha : Antitone a)
    {i : ℕ} (hi : i ≤ n) {m u T} (p : Rep n m u T) :
    Pos L (weight a + i) (T (M u i * emb (L a))) := by
  rw [hL.1 a ha]
  change Pos L _ (T (M u i * mon a))
  have le (j : Adj n) : a j.r ≤ a j.l := ha (Fin.le_iff_val_le_val.mpr (by have := j.step; omega))
  rcases sorted_or_step (raised a u i) with hg | ⟨j,hj⟩
  · rw [factor_mon,← raised_weight p hi a]
    apply Pos.rep hL p
    apply block_pos hL _ _ hg
    intro j he hr
    simp only [rest,Finset.mem_filter,Finset.mem_univ,true_and] at hr ⊢
    intro hl
    have := le j
    simp only [raised,if_pos hl,if_neg hr,Nat.add_zero] at he
    omega
  · have hle := le j
    have hs : ¬u j.l < i ∧ u j.r < i ∧ a j.l = a j.r := by
      unfold raised at hj
      split at hj <;> split at hj <;> omega
    obtain ⟨hl,hr,he⟩ := hs
    have fixed : ren j.s (mon a) = mon a := by rw [ren_mon,flip_equal _ _ he]
    have eq := M_10 j (j.flip u) i (by simpa using hr) (by simpa using hl) (mon a)
    have e : j.op (mon a) = mon a := D_fixed j.ne fixed
    rw [Adj.flip_flip,e] at eq
    have zz : j.op (M u i * mon a) = 0 := by linear_combination -eq
    rw [← p.absorb j (by omega) (M u i * mon a),zz,p.zero]
    exact .zero

-- Induction on the input composition, allowing any reduced word already to its left.
lemma positive {L : Comp n → Poly n} (hL : IsLascoux L) (a : Comp n) (i : ℕ) (hi : i ≤ n) :
    ∀ {m u T}, Rep n m u T → Pos L (weight a + i) (T (M u i * emb (L a))) := by
  induction a using sort_induction with
  | base a ha => exact fun p => terminal hL a ha hi p
  | step a j h ih =>
    intro m u T p
    rw [adjRec hL j h,← weight_flip j a]
    let f := emb (L (j.flip a))
    change Pos L _ (T (M u i * j.op f))
    by_cases same : u j.l < i ↔ u j.r < i
    · rw [M_comm j u i same]
      rcases lt_or_gt_of_ne (fun he => j.ne (p.inj he)) with hu | hu
      · rw [← M_same j u i same]
        exact ih (p.step j hu)
      · rw [p.absorb j hu]
        exact ih p
    · by_cases hl : u j.l < i
      · have hr : ¬u j.r < i := fun hr => same ⟨fun _ => hr, fun _ => hl⟩
        rw [M_10 j u i hl hr,p.add]
        exact (ih (p.step j (by omega))).add (ih p)
      · have hr : u j.r < i := by by_contra hr; exact same (iff_of_false hl hr)
        rw [M_01 j u i hl hr,p.sub,p.absorb j (by omega),sub_self]
        exact .zero

lemma initial_in_field (i : ℕ) : emb (initialProduct (n := n) i) = M Fin.val i := by
  simp only [initialProduct,M,map_prod,fac]
  apply Finset.prod_congr rfl
  intro t _
  split <;> simp [x]

end Positivity

end
end Arxiv241008038

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_08038.main := by
  intro n L hL a i _ hi
  apply Arxiv241008038.Pos.witnesses
  rw [map_mul,Arxiv241008038.initial_in_field]
  exact Arxiv241008038.positive hL a i hi (Arxiv241008038.Rep.start)
