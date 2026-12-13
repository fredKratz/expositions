import OMAStatements.S_arxiv_2005_06162

namespace X1Muir
structure Chart (I K : Type*) [DecidableEq I] [Field K] where
  der : I → Derivation ℤ K K
  comm : ∀ i j, Function.Commute (der i) (der j)
  coord : I → K
  coord_inj : Function.Injective coord
  coord_ne : ∀ i, coord i ≠ 0
  coord_der : ∀ i j, der i (coord j) = if i=j then 1 else 0


end X1Muir

namespace X1Muir.IntScalars
scoped instance (priority := 9999) integerScalars (R : Type*) [Ring R] : Algebra ℤ R :=
  Ring.toIntAlgebra R
end X1Muir.IntScalars

namespace X1Muir.ClassicalProps
noncomputable scoped instance decidableProposition (p : Prop) : Decidable p := Classical.propDecidable p
end X1Muir.ClassicalProps

namespace X1Muir.Commutator
scoped instance (priority := 100) lieOfRing {R : Type*} [Ring R] : LieRing R :=
  LieRing.ofAssociativeRing
end X1Muir.Commutator

namespace X1Muir
noncomputable section
open OMA.S_arxiv_2005_06162
section Jets
variable {I V W : Type*} [DecidableEq I]

def bump (α : I → ℕ) (i : I) (j : I) := α j + if j=i then 1 else 0

def jetL (D : I → V → V) (α : I → ℕ) (l : List I) (v : V) : V :=
  l.foldl (fun u i => (D i)^[α i] u) v

theorem jetL_nil (D : I → V → V) (α : I → ℕ) (v : V) : jetL D α [] v = v := rfl
theorem jetL_cons (D : I → V → V) (α : I → ℕ) (i : I) (l : List I) (v : V) :
    jetL D α (i::l) v = jetL D α l ((D i)^[α i] v) := rfl

theorem jetL_intertwines (D : I → V → V) (E : I → W → W) (T : V → W)
    (h : ∀ i, Function.Semiconj T (D i) (E i)) (α : I → ℕ) (l : List I) (v : V) :
    T (jetL D α l v) = jetL E α l (T v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => rw [jetL_cons,jetL_cons,ih,(h i).iterate_right (α i) v]

theorem jetL_congr (D : I → V → V) {α β : I → ℕ} (l : List I)
    (h : ∀ i ∈ l, α i = β i) (v : V) : jetL D α l v = jetL D β l v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    rw [jetL_cons,jetL_cons,h _ List.mem_cons_self]
    apply ih (fun _ hi => h _ (List.mem_cons_of_mem i hi))

theorem jetL_bump (D : I → V → V) (hc : ∀ i j, Function.Commute (D i) (D j))
    (α : I → ℕ) (i : I) (l : List I) (hn : l.Nodup) (hi : i ∈ l) (v : V) :
    jetL D (bump α i) l v = D i (jetL D α l v) := by
  induction l generalizing v with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hn
    rw [jetL_cons,jetL_cons]
    rcases List.mem_cons.mp hi with e | hi
    · subst j
      rw [jetL_congr D (α := bump α i) (β := α) l (fun j hm => by
        have hji : j ≠ i := fun e => hj (e ▸ hm)
        simp [bump,hji])]
      simpa [bump,Function.iterate_succ_apply'] using
        (jetL_intertwines D D (D i) (hc i) α l ((D i)^[α i] v)).symm
    · have hji : j ≠ i := fun e => hj (e ▸ hi)
      simp only [bump,hji,if_false,Nat.add_zero]
      exact ih hn hi _

theorem jetL_zero (D : I → V → V) (l : List I) (v : V) : jetL D 0 l v = v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => simpa [jetL_cons] using ih v

end Jets

abbrev WOp (m : ℕ) (K : Type*) [Zero K] := (Fin m → ℕ) →₀ K
def jet {m : ℕ} {V : Type*} (D : Fin m → V → V) (α : Fin m → ℕ) :=
  jetL D α (List.finRange m)

theorem jet_bump {m : ℕ} {V : Type*} (D : Fin m → V → V)
    (hc : ∀ i j, Function.Commute (D i) (D j)) (α : Fin m → ℕ) (i : Fin m) (v : V) :
    jet D (bump α i) v = D i (jet D α v) :=
  jetL_bump D hc α i _ (List.nodup_finRange _) (List.mem_finRange _) v

section Operators
variable {m : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

def oper (D : Fin m → V → V) (v : V) : WOp m K →ₗ[K] V :=
  Finsupp.linearCombination K (fun α => jet D α v)

theorem oper_one (D : Fin m → V → V) (v : V) :
    oper D v (Finsupp.single 0 (1 : K)) = v := by
  simp [oper,jet,jetL_zero]

def opD (d : Fin m → Derivation ℤ K K) (i : Fin m) (P : WOp m K) : WOp m K :=
  P.sum fun α c => Finsupp.single α (d i c) + Finsupp.single (bump α i) c

theorem oper_derivative (d : Fin m → Derivation ℤ K K) (D : Fin m → V →+ V)
    (hc : ∀ i j, Function.Commute (D i) (D j))
    (hl : ∀ i (c : K) (u : V), D i (c • u) = d i c • u + c • D i u)
    (P : WOp m K) (i : Fin m) (v : V) :
    oper (fun j => D j) v (opD d i P) = D i (oper (fun j => D j) v P) := by
  classical
  simp only [opD,map_finsuppSum,map_add]
  simp only [oper,Finsupp.linearCombination_single]
  rw [Finsupp.linearCombination_apply,map_finsuppSum]
  simp only [hl,jet_bump _ hc]

theorem apply_site (P : Operator m) (f : Coefficients m) :
    applyOperator P f = oper differentiate f P := rfl

end Operators
end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {m : ℕ}

def phase (ξ : Fin m → ℂ) (α : Fin m → ℕ) : ℂ := ∏ i, ξ i ^ α i

theorem phase_bump (ξ : Fin m → ℂ) (α : Fin m → ℕ) (i : Fin m) :
    phase ξ (bump α i) = phase ξ α * ξ i := by
  unfold phase
  rw [←prod_erase_mul univ _ (mem_univ i),←prod_erase_mul univ (fun j => ξ j ^ α j) (mem_univ i)]
  have eq : (∏ j ∈ univ.erase i, ξ j ^ bump α i j) = ∏ j ∈ univ.erase i, ξ j ^ α j :=
    prod_congr rfl fun j hj => by simp [bump,ne_of_mem_erase hj]
  rw [eq]
  simp [bump,pow_succ,mul_assoc]

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
variable {m : ℕ}

def wfMon (β : Fin m → ℕ) (c : ℂ) := MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm β) c

theorem wfMon_zero (β : Fin m → ℕ) : wfMon β 0 = 0 := by simp [wfMon]

theorem step_wfMon (β : Fin m → ℕ) (c : ℂ) (i : Fin m) :
    differentiate i (wfMon β c) = wfMon (Function.update β i (β i - 1)) (c * β i) := by
  simp only [differentiate,wfMon,MvPolynomial.pderiv_monomial]
  congr 2
  ext j
  by_cases h : j = i <;> simp [h,Function.update_apply,Finsupp.single_apply]

theorem iter_wfMon (β : Fin m → ℕ) (c : ℂ) (i : Fin m) (d : ℕ) :
    (differentiate i)^[d] (wfMon β c) =
      wfMon (Function.update β i (β i - d)) (c * (β i).descFactorial d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply',ih,step_wfMon]
    simp [Nat.descFactorial_succ,Nat.sub_add_eq, mul_comm, mul_assoc, mul_left_comm]

theorem jetList_mon (α β : Fin m → ℕ) (c : ℂ) (l : List (Fin m)) (hn : l.Nodup) :
    jetL differentiate α l (wfMon β c) =
      wfMon (fun i => if i ∈ l then β i - α i else β i)
        (c * ∏ i ∈ l.toFinset, ((β i).descFactorial (α i) : ℂ)) := by
  induction l generalizing β c with
  | nil => simp [jetL_nil]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hn
    rw [jetL_cons,iter_wfMon,ih _ _ hl]
    have pr : ∏ i ∈ l.toFinset, (((Function.update β j (β j-α j)) i).descFactorial (α i) : ℂ) =
        ∏ i ∈ l.toFinset, ((β i).descFactorial (α i) : ℂ) := by
      apply prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (show i ≠ j by intro e; subst i; exact hj (by simpa using hi))]
    rw [pr]
    congr 1
    · funext i
      by_cases e : i = j <;> simp_all [Function.update_apply]
    · simp [List.toFinset_cons,Finset.prod_insert,hj,mul_assoc]

theorem jet_mon (α β : Fin m → ℕ) (c : ℂ) : jet differentiate α (wfMon β c) =
    wfMon (fun i => β i - α i) (c * ∏ i, ((β i).descFactorial (α i) : ℂ)) := by
  have hl : (List.finRange m).toFinset = univ := by ext; simp
  simpa [jet,List.mem_finRange,hl] using jetList_mon α β c _ (List.nodup_finRange m)

theorem polynomial_faithful (P : Operator m) (h : ∀ f, applyOperator P f = 0) : P = 0 := by
  classical
  have recn (n : ℕ) (β : Fin m → ℕ) (hb : ∑ i, β i = n) : P β = 0 := by
    induction n using Nat.strong_induction_on generalizing β with
    | h n ih =>
      have hz := h (wfMon β 1)
      change (∑ α ∈ P.support, P α * jet differentiate α (wfMon β 1)) = 0 at hz
      rw [sum_eq_single β] at hz
      · rw [jet_mon] at hz
        have he : (fun i => β i - β i) = (0 : Fin m → ℕ) := by ext; simp
        rw [he] at hz
        have hnz : wfMon (0 : Fin m → ℕ) (1 * ∏ i, ((β i).descFactorial (β i) : ℂ)) ≠ 0 := by
          simp [wfMon,Nat.descFactorial_self,Finset.prod_ne_zero_iff,Nat.factorial_ne_zero]
        exact (mul_eq_zero.mp hz).resolve_right hnz
      · intro α _ he
        by_cases hh : ∀ i, α i ≤ β i
        · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
          have lt : (∑ j, α j) < n := hb ▸
            sum_lt_sum (fun j _ => hh j) ⟨i,mem_univ i,lt_of_le_of_ne (hh i) hi⟩
          rw [ih _ lt α rfl,zero_mul]
        · push_neg at hh
          obtain ⟨i,hi⟩ := hh
          have ep : ∏ j, ((β j).descFactorial (α j) : ℂ) = 0 :=
            prod_eq_zero (mem_univ i) (by simp [Nat.descFactorial_of_lt hi])
          rw [jet_mon,ep,mul_zero,wfMon_zero,mul_zero]
      · intro hm
        rw [Finsupp.notMem_support_iff.mp hm,zero_mul]
  apply Finsupp.ext
  intro α
  exact recn _ α rfl

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {m : ℕ} {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

theorem opD_zero (d : Fin m → Derivation ℤ K K) (i : Fin m) : opD d i 0 = 0 := by simp [opD]

theorem opD_add (d : Fin m → Derivation ℤ K K) (i : Fin m) (P Q : WOp m K) :
    opD d i (P+Q) = opD d i P + opD d i Q := by
  classical
  apply Finsupp.sum_add_index'
  · simp
  · intro α x y
    simp only [map_add,Finsupp.single_add]
    abel

def opDA (d : Fin m → Derivation ℤ K K) (i : Fin m) : WOp m K →+ WOp m K where
  toFun := opD d i
  map_zero' := opD_zero d i
  map_add' := opD_add d i

@[simp] theorem opD_single (d : Fin m → Derivation ℤ K K) (i : Fin m) (α : Fin m → ℕ) (c : K) :
    opD d i (Finsupp.single α c) = Finsupp.single α (d i c) + Finsupp.single (bump α i) c := by
  classical
  exact Finsupp.sum_single_index (by simp)

theorem bump_comm (α : Fin m → ℕ) (i j : Fin m) : bump (bump α i) j = bump (bump α j) i := by
  funext t
  simp only [bump]
  omega

theorem opD_commutes (d : Fin m → Derivation ℤ K K) (hd : ∀ i j, Function.Commute (d i) (d j))
    (i j : Fin m) : Function.Commute (opD d i) (opD d j) := by
  intro P
  induction P using Finsupp.induction_linear with
  | zero => simp [opD_zero]
  | add p q hp hq => simp only [opD_add,hp,hq]
  | single α c =>
    simp only [opD_single,opD_add,hd i j c,bump_comm α i j]
    abel

theorem opD_leibniz (d : Fin m → Derivation ℤ K K) (i : Fin m) (c : K) (P : WOp m K) :
    opD d i (c • P) = (d i c) • P + c • opD d i P := by
  induction P using Finsupp.induction_linear with
  | zero => simp [opD_zero]
  | add p q hp hq => simp only [smul_add,opD_add,hp,hq]; abel
  | single α b =>
    simp only [Finsupp.smul_single,opD_single,smul_eq_mul,Derivation.leibniz,
      smul_add,Finsupp.single_add]
    simp only [mul_comm b (d i c)]
    abel

theorem oper_intertwine {W : Type*} [AddCommGroup W] [Module K W]
    (D : Fin m → V → V) (E : Fin m → W → W) (f : V →ₗ[K] W)
    (h : ∀ i, Function.Semiconj f (D i) (E i)) (P : WOp m K) (v : V) :
    f (oper D v P) = oper E (f v) P := by
  change f (P.sum fun α c => c • jetL D α _ v) = P.sum _
  rw [map_finsuppSum]
  apply Finset.sum_congr rfl
  intro α _
  change f (P α • jetL D α _ v) = P α • jetL E α _ (f v)
  rw [map_smul,jetL_intertwines D E f h]

def opComp (d : Fin m → Derivation ℤ K K) (P Q : WOp m K) : WOp m K :=
  oper (opD d) Q P

theorem oper_comp (d : Fin m → Derivation ℤ K K) (D : Fin m → V →+ V)
    (hc : ∀ i j, Function.Commute (D i) (D j))
    (hl : ∀ i (c : K) (u : V), D i (c • u) = d i c • u + c • D i u)
    (P Q : WOp m K) (v : V) :
    oper (fun i => D i) v (opComp d P Q) = oper (fun i => D i) (oper (fun i => D i) v Q) P :=
  oper_intertwine _ _ _ (fun i p => oper_derivative d D hc hl p i v) P Q

def coeffMap {L : Type*} [CommRing L] (f : K →+* L) :
    WOp m K →+ WOp m L := Finsupp.mapRange.addMonoidHom f.toAddMonoidHom

@[simp] theorem coeffMap_single {L : Type*} [CommRing L] (f : K →+* L) (α : Fin m → ℕ) (c : K) :
    coeffMap f (Finsupp.single α c) = Finsupp.single α (f c) := by simp [coeffMap]

theorem coeffMap_smul {L : Type*} [CommRing L] (f : K →+* L) (c : K) (P : WOp m K) :
    coeffMap f (c • P) = f c • coeffMap f P := by
  ext α
  change f (c * P α) = f c * f (P α)
  exact map_mul _ _ _

theorem coeffMap_opD {L : Type*} [CommRing L] (f : K →+* L)
    (d : Fin m → Derivation ℤ K K) (e : Fin m → Derivation ℤ L L)
    (h : ∀ i, Function.Semiconj f (d i) (e i)) (i : Fin m) (P : WOp m K) :
    coeffMap f (opD d i P) = opD e i (coeffMap f P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [opD_zero]
  | add p q hp hq => simp [opD_add,hp,hq]
  | single α c => simp [h i c]

theorem coeffMap_comp {L : Type*} [CommRing L] (f : K →+* L)
    (d : Fin m → Derivation ℤ K K) (e : Fin m → Derivation ℤ L L)
    (h : ∀ i, Function.Semiconj f (d i) (e i)) (P Q : WOp m K) :
    coeffMap f (opComp d P Q) = opComp e (coeffMap f P) (coeffMap f Q) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [opComp]
  | add p q hp hq => simpa only [opComp,map_add] using congrArg₂ (·+·) hp hq
  | single α c =>
    simp only [opComp,oper,Finsupp.linearCombination_single,coeffMap_single,coeffMap_smul]
    exact congrArg _ (jetL_intertwines (opD d) (opD e) (coeffMap f)
      (fun i p => coeffMap_opD f d e h i p) α _ Q)

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {m : ℕ} {K : Type*} [CommRing K]

def wt (α : Fin m → ℕ) := ∑ i, α i
theorem wt_zero : wt (0 : Fin m → ℕ) = 0 := by simp [wt]
theorem wt_bump (α : Fin m → ℕ) (i : Fin m) : wt (bump α i) = wt α + 1 := by
  simp [wt,bump,Finset.sum_add_distrib]

theorem exp_ind (p : (Fin m → ℕ) → Prop) (h0 : p 0)
    (hs : ∀ α i, p α → p (bump α i)) (α : Fin m → ℕ) : p α := by
  induction h : wt α using Nat.strong_induction_on generalizing α with
  | h n ih =>
    by_cases he : α = 0
    · simpa [he] using h0
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      let β := Function.update α i (α i - 1)
      have e : bump β i = α := by
        funext j
        by_cases hj : j=i
        · subst j; change α i ≠ 0 at hi; simp [bump,β]; omega
        · simp [bump,β,hj]
      rw [← e] at h ⊢
      exact hs _ i (ih _ (by rw [wt_bump] at h; omega) β rfl)

def unitOp (α : Fin m → ℕ) : WOp m K := Finsupp.single α 1
def stage (n : ℕ) : Submodule K (WOp m K) := Finsupp.supported K K {α | wt α ≤ n}
def squares : Submodule K (WOp m K) := Finsupp.supported K K {α | ∀ i, α i ≤ 1}

theorem in_submodule_of_units (S : Submodule K (WOp m K)) (P : WOp m K)
    (h : ∀ α ∈ P.support, unitOp α ∈ S) : P ∈ S := by
  rw [← Finsupp.sum_single P]
  apply S.sum_mem
  intro α hα
  simpa [unitOp] using S.smul_mem (P α) (h α hα)

theorem opD_stage (d : Fin m → Derivation ℤ K K) (i : Fin m) {P : WOp m K} {n : ℕ}
    (hP : P ∈ stage n) : opD d i P ∈ stage (n+1) := by
  classical
  apply Submodule.sum_mem
  intro α hα
  have hα' : wt α ≤ n := hP hα
  apply Submodule.add_mem
  · exact Finsupp.single_mem_supported _ _ (Nat.le_succ_of_le hα')
  · apply Finsupp.single_mem_supported
    change wt (bump α i) ≤ n+1
    rw [wt_bump]
    omega

theorem jet_stage (d : Fin m → Derivation ℤ K K) (hd : ∀ i j, Function.Commute (d i) (d j))
    (α : Fin m → ℕ) {P : WOp m K} {n : ℕ} (hP : P ∈ stage n) :
    jet (opD d) α P ∈ stage (n + wt α) := by
  apply exp_ind (fun β => jet (opD d) β P ∈ stage (n+wt β)) _ _ α
  · simpa [jet,jetL_zero,wt_zero] using hP
  · intro β i ih
    rw [jet_bump _ (opD_commutes d hd),wt_bump,←Nat.add_assoc]
    exact opD_stage d i ih

theorem jet_unitOp (d : Fin m → Derivation ℤ K K) (hd : ∀ i j, Function.Commute (d i) (d j))
    (α γ : Fin m → ℕ) : jet (opD d) α (unitOp γ) = unitOp (γ+α) := by
  apply exp_ind (fun β => jet (opD d) β (unitOp γ) = unitOp (γ+β)) _ _ α
  · simp [jet,jetL_zero]
  · intro β i ih
    rw [jet_bump _ (opD_commutes d hd),ih]
    simp only [unitOp,opD_single,Derivation.map_one_eq_zero,Finsupp.single_zero,zero_add]
    congr 1
    funext j
    simp [bump,add_assoc]

theorem jet_sub_op (d : Fin m → Derivation ℤ K K) (hd : ∀ i j, Function.Commute (d i) (d j))
    (α : Fin m → ℕ) (P Q : WOp m K) :
    jet (opD d) α (P-Q) = jet (opD d) α P - jet (opD d) α Q := by
  apply exp_ind (fun β => jet (opD d) β (P-Q) = jet (opD d) β P - jet (opD d) β Q) _ _ α
  · simp [jet,jetL_zero]
  · intro β i ih
    simp only [jet_bump _ (opD_commutes d hd),ih]
    exact map_sub (opDA d i) _ _

def diffIdeal (d : Fin m → Derivation ℤ K K) (g : Fin m → WOp m K) : Submodule K (WOp m K) :=
  Submodule.span K (Set.range fun e : Fin m × (Fin m → ℕ) => jet (opD d) e.2 (g e.1))

theorem gen_mem (d : Fin m → Derivation ℤ K K) (g : Fin m → WOp m K) (i : Fin m) :
    g i ∈ diffIdeal d g := by
  apply Submodule.subset_span
  exact ⟨(i,0),jetL_zero _ _ _⟩

theorem ideal_D (d : Fin m → Derivation ℤ K K) (hd : ∀ i j, Function.Commute (d i) (d j))
    (g : Fin m → WOp m K) (i : Fin m) {P : WOp m K} (hP : P ∈ diffIdeal d g) :
    opD d i P ∈ diffIdeal d g := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨j,β⟩,rfl⟩ := hx
    apply Submodule.subset_span
    exact ⟨(j,bump β i),jet_bump _ (opD_commutes d hd) _ _ _⟩
  | zero => rw [opD_zero]; exact Submodule.zero_mem _
  | add x y hx hy h1 h2 => rw [opD_add]; exact Submodule.add_mem _ h1 h2
  | smul c x hx ih =>
    rw [opD_leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ih)

theorem ideal_jet (d : Fin m → Derivation ℤ K K) (hd : ∀ i j, Function.Commute (d i) (d j))
    (g : Fin m → WOp m K) {P : WOp m K} (hP : P ∈ diffIdeal d g) (α : Fin m → ℕ) :
    jet (opD d) α P ∈ diffIdeal d g := by
  apply exp_ind (fun β => jet (opD d) β P ∈ diffIdeal d g) _ _ α
  · simpa [jet,jetL_zero] using hP
  · intro β i ih
    rw [jet_bump _ (opD_commutes d hd)]
    exact ideal_D d hd g i ih

def two (i : Fin m) := bump (bump 0 i) i

theorem square_reduction (d : Fin m → Derivation ℤ K K) (hd : ∀ i j, Function.Commute (d i) (d j))
    (g : Fin m → WOp m K) (hg : ∀ i, ∃ p ∈ stage 1, unitOp (two i) - p ∈ diffIdeal d g) :
    diffIdeal d g ⊔ squares = ⊤ := by
  classical
  let S := diffIdeal d g ⊔ squares
  have alln (n : ℕ) (α : Fin m → ℕ) (e : wt α = n) : unitOp α ∈ S := by
    induction n using Nat.strong_induction_on generalizing α with
    | h n ih =>
      by_cases hα : ∀ i, α i ≤ 1
      · exact (show squares ≤ S from le_sup_right) (Finsupp.single_mem_supported _ _ hα)
      · push_neg at hα
        obtain ⟨i,hi⟩ := hα
        let β := Function.update α i (α i-2)
        have he : two i + β = α := by
          funext j
          by_cases hh : j=i <;> simp [two,bump,β,hh] <;> omega
        have hw : wt β+2=n := by
          rw [←he] at e
          simp only [wt,Pi.add_apply,Finset.sum_add_distrib] at e
          have ht : wt (two i) = 2 := by simp [two,wt_bump,wt_zero]
          change wt (two i)+wt β=n at e
          omega
        obtain ⟨p,hp,hg⟩ := hg i
        have hx := ideal_jet d hd g hg β
        rw [jet_sub_op d hd,jet_unitOp d hd,he] at hx
        have hp' := jet_stage d hd β hp
        have hy : jet (opD d) β p ∈ S := by
          apply in_submodule_of_units
          intro γ hγ
          have hγ' : wt γ ≤ 1+wt β := hp' hγ
          exact ih _ (by omega) γ rfl
        have hm : unitOp α - jet (opD d) β p ∈ S := (show diffIdeal d g ≤ S from le_sup_left) hx
        simpa using S.add_mem hm hy
  apply top_unique
  intro P _
  exact in_submodule_of_units S P fun α _ => alln _ α rfl

end
end X1Muir

namespace X1Muir
noncomputable section
open OMA.S_arxiv_2005_06162
section Fractions
variable {A : Type*} [CommRing A] [IsDomain A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K]

def dualPolynomial (d : Derivation ℤ A A) : A →+* TrivSqZeroExt K K where
  toFun p := ⟨algebraMap A K p, algebraMap A K (d p)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [d.map_one_eq_zero]
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change algebraMap A K (x+y) = algebraMap A K x + algebraMap A K y
      simp
    · change algebraMap A K (d (x+y)) = algebraMap A K (d x) + algebraMap A K (d y)
      simp
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · change algebraMap A K (x*y) = algebraMap A K x * algebraMap A K y
      simp
    · change algebraMap A K (d (x*y)) = algebraMap A K x * algebraMap A K (d y) +
        algebraMap A K (d x) * algebraMap A K y
      simp [d.leibniz,smul_eq_mul,mul_comm]

def dualFraction (d : Derivation ℤ A A) : K →+* TrivSqZeroExt K K :=
  IsLocalization.lift (M := nonZeroDivisors A) (g := dualPolynomial K d) fun y =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units K y)

theorem dualFraction_map (d : Derivation ℤ A A) (p : A) :
    dualFraction K d (algebraMap A K p) = dualPolynomial K d p :=
  IsLocalization.lift_eq _ _

theorem dualFraction_fst (d : Derivation ℤ A A) (z : K) : (dualFraction K d z).fst = z := by
  let f := (TrivSqZeroExt.fstHom K K K).toRingHom.comp (dualFraction K d)
  have h : f = RingHom.id K := IsFractionRing.ringHom_ext (A := A) fun a => by
    change (dualFraction K d (algebraMap A K a)).fst = _
    rw [dualFraction_map]
    rfl
  exact RingHom.congr_fun h z

def extendD (d : Derivation ℤ A A) : Derivation ℤ K K where
  toFun z := (dualFraction K d z).snd
  map_add' x y := by simp
  map_smul' n z := by
    change (dualFraction K d (n • z)).snd = n • (dualFraction K d z).snd
    rw [map_zsmul]
    rfl
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (dualFraction K d (x*y)).snd = _
    simp [TrivSqZeroExt.snd_mul, dualFraction_fst, op_smul_eq_smul, smul_eq_mul, mul_comm]

@[simp] theorem extendD_map (d : Derivation ℤ A A) (p : A) :
    extendD K d (algebraMap A K p) = algebraMap A K (d p) := by
  change (dualFraction K d (algebraMap A K p)).snd = _
  rw [dualFraction_map]
  rfl

theorem field_derivation_zero (d : Derivation ℤ K K)
    (h : ∀ p : A, d (algebraMap A K p) = 0) : d = 0 := by
  apply Derivation.ext
  intro z
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective A z
  rw [d.leibniz_div, h, h]
  simp [Derivation.zero_apply]

theorem extendD_commutes (d e : Derivation ℤ A A) (h : Function.Commute d e) :
    Function.Commute (extendD K d) (extendD K e) := by
  have heq : ⁅extendD K d, extendD K e⁆ = 0 := by
    apply field_derivation_zero (A := A)
    intro p
    simp only [Derivation.commutator_apply, extendD_map, h p, sub_self]
  intro z
  exact sub_eq_zero.mp ((congrArg (fun v : Derivation ℤ K K => v z) heq) :
    extendD K d (extendD K e z) - extendD K e (extendD K d z) = 0)

end Fractions

theorem pderivs_commute {ι : Type*} {F : Type*} [CommRing F] (i j : ι) :
    Function.Commute (MvPolynomial.pderiv (R := F) i) (MvPolynomial.pderiv (R := F) j) := by
  classical
  have h : ⁅MvPolynomial.pderiv (R := F) i, MvPolynomial.pderiv (R := F) j⁆ = 0 := by
    apply MvPolynomial.derivation_ext
    intro k
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp_all [Derivation.commutator_apply,MvPolynomial.pderiv_X,Pi.single_apply,
        Derivation.zero_apply,Derivation.map_one_eq_zero] <;>
      split <;> simp [Derivation.map_one_eq_zero]
  intro p
  exact sub_eq_zero.mp ((congrArg (fun v : Derivation F (MvPolynomial ι F) _ => v p) h) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) -
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) = 0)

open scoped X1Muir.IntScalars

abbrev RF (m : ℕ) := FractionRing (Coefficients m)
def rationalD {m : ℕ} (i : Fin m) : Derivation ℤ (RF m) (RF m) :=
  extendD (A := Coefficients m) (RF m) ((MvPolynomial.pderiv (R := ℂ) i).restrictScalars ℤ)

theorem rationalD_commute {m : ℕ} (i j : Fin m) :
    Function.Commute (rationalD i) (rationalD j) :=
  extendD_commutes (RF m) ((MvPolynomial.pderiv (R := ℂ) i).restrictScalars ℤ)
    ((MvPolynomial.pderiv (R := ℂ) j).restrictScalars ℤ) (pderivs_commute i j)

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.IntScalars
variable {m : ℕ}

def polyD (i : Fin m) : Derivation ℤ (Coefficients m) (Coefficients m) :=
  (MvPolynomial.pderiv (R := ℂ) i).restrictScalars ℤ
def pdAdd (i : Fin m) : Coefficients m →+ Coefficients m := (polyD i).toLinearMap.toAddMonoidHom

def uOne {K : Type*} [CommRing K] (i : Fin m) : WOp m K := unitOp (bump 0 i)
def uTwo {K : Type*} [CommRing K] (i : Fin m) : WOp m K := unitOp (two i)

def gen (a c : ℂ) (i : Fin m) : Operator m :=
  let x : Fin m → Coefficients m := MvPolynomial.X
  let s := univ.erase i
  (∏ j ∈ s, (x i - x j)) • (x i • uTwo (K := Coefficients m) i + (MvPolynomial.C c - x i) • uOne (K := Coefficients m) i -
    (MvPolynomial.C a : Coefficients m) • unitOp (K := Coefficients m) (m := m) 0) + (MvPolynomial.C (1/2 : ℂ) : Coefficients m) • ∑ j ∈ s,
      ((∏ k ∈ s.erase j, (x i-x k))*x j) • (uOne (K := Coefficients m) i - uOne (K := Coefficients m) j : Operator m)

theorem oper_gen (a c : ℂ) (i : Fin m) (f : Coefficients m) :
    oper differentiate f (gen a c i) = muirhead a c i f := by
  have hc : ∀ i j : Fin m, Function.Commute (differentiate i) (differentiate j) :=
    fun i j => pderivs_commute i j
  simp only [gen,map_smul,map_add,map_sub,map_sum,uOne,uTwo,two,unitOp,oper,
    Finsupp.linearCombination_single,one_smul,jet_bump _ hc]
  simp [muirhead,jet,jetL_zero,smul_eq_mul]

theorem comp_poly_act (P Q : Operator m) (f : Coefficients m) :
    oper differentiate f (opComp polyD P Q) =
      applyOperator P (applyOperator Q f) :=
  oper_comp polyD pdAdd (fun i j => pderivs_commute i j)
    (fun i c u => MvPolynomial.pderiv_mul) P Q f

theorem closure_eq (a c : ℂ) (P : Operator m) :
    InWeylClosure a c P ↔ ∃ h : Coefficients m, ∃ Q : Fin m → Operator m,
      h ≠ 0 ∧ h • P = ∑ i, opComp polyD (Q i) (gen a c i) := by
  constructor
  · rintro ⟨h,Q,hn,he⟩
    refine ⟨h,Q,hn,sub_eq_zero.mp (polynomial_faithful _ fun f => ?_)⟩
    rw [apply_site,map_sub,map_smul,map_sum]
    simp only [comp_poly_act,apply_site (gen _ _ _) _,oper_gen]
    exact sub_eq_zero.mpr (he f)
  · rintro ⟨h,Q,hn,he⟩
    refine ⟨h,Q,hn,fun f => ?_⟩
    have eq := congrArg (oper differentiate f) he
    simpa only [map_smul,smul_eq_mul,map_sum,comp_poly_act,apply_site (gen _ _ _) _,oper_gen,
      apply_site] using eq

section Generic
variable {K : Type*} [CommRing K]

def compMap (d : Fin m → Derivation ℤ K K) (g : Fin m → WOp m K) :
    (Fin m → WOp m K) →ₗ[K] WOp m K :=
  ∑ i, (oper (opD d) (g i)).comp (LinearMap.proj i)

theorem compMap_apply (d : Fin m → Derivation ℤ K K) (g Q : Fin m → WOp m K) :
    compMap d g Q = ∑ i, opComp d (Q i) (g i) := by
  simp [compMap,opComp,LinearMap.sum_apply]

theorem diffIdeal_range (d : Fin m → Derivation ℤ K K) (g : Fin m → WOp m K) :
    diffIdeal d g = LinearMap.range (compMap d g) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,α⟩,rfl⟩
    refine ⟨Pi.single i (unitOp α),?_⟩
    rw [compMap_apply,sum_eq_single i]
    · simp [opComp,oper,unitOp]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj,opComp]
    · simp
  · rintro P ⟨Q,rfl⟩
    rw [compMap_apply]
    apply Submodule.sum_mem
    intro i _
    change (Q i).sum (fun α c => c • jet (opD d) α (g i)) ∈ _
    apply Submodule.sum_mem
    intro α _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,α),rfl⟩)

end Generic
end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.IntScalars
variable {m : ℕ}
section Den
variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

theorem clear_family (Q : Fin m → WOp m K) :
    ∃ h : A, h ≠ 0 ∧ ∃ U : Fin m → WOp m A,
      ∀ i, coeffMap (algebraMap A K) (U i) = algebraMap A K h • Q i := by
  classical
  let s := univ.biUnion (fun i => (Q i).support)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A)
    (univ ×ˢ s) (fun z : Fin m × (Fin m → ℕ) => Q z.1 z.2)
  have he (i : Fin m) (α : Fin m → ℕ) : ∃ a : A, algebraMap A K a = algebraMap A K b * Q i α := by
    by_cases hα : α ∈ (Q i).support
    · have hm : (i,α) ∈ univ ×ˢ s := mem_product.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨i,mem_univ _,hα⟩⟩
      obtain ⟨z,hz⟩ := hb (i,α) hm
      exact ⟨z,by simpa [Algebra.smul_def] using hz⟩
    · exact ⟨0,by simp [Finsupp.notMem_support_iff.mp hα]⟩
  choose p hp using he
  have support (i : Fin m) (α : Fin m → ℕ) (hn : p i α ≠ 0) : α ∈ (Q i).support := by
    by_contra h
    apply hn
    apply IsFractionRing.injective A K
    rw [hp,Finsupp.notMem_support_iff.mp h,mul_zero,map_zero]
  refine ⟨b,mem_nonZeroDivisors_iff_ne_zero.mp b.2,fun i => Finsupp.onFinset
    (Q i).support (p i) (support i),?_⟩
  intro i
  apply Finsupp.ext
  intro α
  exact hp i α
end Den

abbrev inc (m : ℕ) : Coefficients m →+* RF m := algebraMap _ _
abbrev rgen (a c : ℂ) (i : Fin m) := coeffMap (inc m) (gen a c i)
theorem inc_partial (i : Fin m) : Function.Semiconj (inc m) (polyD i) (rationalD i) :=
  fun f => (extendD_map _ _ _).symm

theorem inc_compMap (Q : Fin m → Operator m) (a c : ℂ) :
    coeffMap (inc m) (compMap polyD (gen a c) Q) =
      compMap rationalD (rgen a c) (fun i => coeffMap (inc m) (Q i)) := by
  simp only [compMap_apply,map_sum,coeffMap_comp _ _ _ inc_partial]

theorem closure_rational (a c : ℂ) (P : Operator m) :
    InWeylClosure a c P ↔ coeffMap (inc m) P ∈ diffIdeal rationalD (rgen a c) := by
  rw [closure_eq,diffIdeal_range]
  constructor
  · rintro ⟨h,Q,hn,he⟩
    have hm := congrArg (coeffMap (inc m)) he
    rw [coeffMap_smul,← compMap_apply,inc_compMap] at hm
    have nz : inc m h ≠ 0 := fun z => hn ((IsFractionRing.injective (Coefficients m) (RF m))
      (z.trans (map_zero _).symm))
    refine ⟨(inc m h)⁻¹ • (fun i => coeffMap (inc m) (Q i)),?_⟩
    rw [map_smul,←hm,inv_smul_smul₀ nz]
  · rintro ⟨Q,he⟩
    obtain ⟨h,hn,U,hU⟩ := clear_family (A := Coefficients m) Q
    refine ⟨h,U,hn,?_⟩
    have inj : Function.Injective (coeffMap (inc m) : Operator m →+ _) := by
      intro p q ep
      apply Finsupp.ext
      intro α
      apply IsFractionRing.injective (Coefficients m) (RF m)
      exact congrArg (fun v : WOp m (RF m) => v α) ep
    apply inj
    rw [coeffMap_smul,←compMap_apply,inc_compMap,←he,←map_smul]
    apply congrArg
    funext i
    exact (hU i).symm

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
variable {m : ℕ} {K L V : Type*} [CommRing K] [CommRing L] [AddCommGroup V] [Module K V]
open scoped X1Muir.IntScalars

theorem jet_zero {A : Type*} [Zero A] (D : Fin m → A → A) (hz : ∀ i, D i 0=0)
    (α : Fin m → ℕ) : jet D α 0=0 := by
  have hh (l : List (Fin m)) : jetL D α l 0=0 := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [jetL_cons,Function.iterate_fixed (hz i),ih]
  exact hh _

theorem ideal_ann (d : Fin m → Derivation ℤ K K) (D : Fin m → V →+ V)
    (hc : ∀ i j, Function.Commute (D i) (D j))
    (hl : ∀ i (c : K) (u : V), D i (c • u) = d i c • u + c • D i u)
    (g : Fin m → WOp m K) (v : V) (hv : ∀ i, oper (fun j => D j) v (g i)=0) :
    diffIdeal d g ≤ LinearMap.ker (oper (fun j => D j) v) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,α⟩,rfl⟩
  change oper (fun j => D j) v (jet (opD d) α (g i)) = 0
  have he := jetL_intertwines (opD d) (fun j => ⇑(D j)) (oper (fun j => D j) v)
    (fun i p => oper_derivative d D hc hl p i v) α (List.finRange m) (g i)
  change _ = jet (fun j => D j) α (oper (fun j => D j) v (g i)) at he
  exact he.trans (by rw [hv,jet_zero _ (fun j => map_zero (D j))])


theorem square_kernel (d : Fin m → Derivation ℤ K K)
    (hd : ∀ i j, Function.Commute (d i) (d j)) (g : Fin m → WOp m K)
    (herm : ∀ i, ∃ p ∈ stage 1, unitOp (two i)-p ∈ diffIdeal d g)
    (f : WOp m K →ₗ[K] V) (hker : diffIdeal d g ≤ LinearMap.ker f)
    (hsq : ∀ q ∈ squares, f q=0 → q=0) : diffIdeal d g = LinearMap.ker f := by
  apply le_antisymm hker
  intro p hp
  have hmem : p ∈ diffIdeal d g ⊔ squares := square_reduction d hd g herm ▸ Submodule.mem_top
  obtain ⟨u,hu,q,hq,rfl⟩ := Submodule.mem_sup.mp hmem
  have hz : f q = 0 := by
    change f (u+q)=0 at hp
    simpa [map_add,show f u=0 from hker hu] using hp
  simpa [hsq q hq hz] using hu

theorem map_ideal (f : K →+* L) (d : Fin m → Derivation ℤ K K) (e : Fin m → Derivation ℤ L L)
    (h : ∀ i, Function.Semiconj f (d i) (e i)) (g : Fin m → WOp m K) {P : WOp m K}
    (hp : P ∈ diffIdeal d g) : coeffMap f P ∈ diffIdeal e (fun i => coeffMap f (g i)) := by
  rw [diffIdeal_range] at hp ⊢
  obtain ⟨Q,rfl⟩ := hp
  refine ⟨fun i => coeffMap f (Q i),?_⟩
  simp only [compMap_apply,map_sum,coeffMap_comp _ _ _ h]

theorem map_squares (f : K →+* L) {P : WOp m K} (hp : P ∈ squares) : coeffMap f P ∈ squares := by
  intro α hα
  apply hp
  apply Finsupp.mem_support_iff.mpr
  intro z
  apply Finsupp.mem_support_iff.mp hα
  change f (P α) = 0
  rw [z,map_zero]

theorem monic_descent (f : K →+* L) (hf : Function.Injective f)
    (d : Fin m → Derivation ℤ K K) (e : Fin m → Derivation ℤ L L)
    (h : ∀ i, Function.Semiconj f (d i) (e i))
    (hd : ∀ i j, Function.Commute (d i) (d j)) (g : Fin m → WOp m K)
    (herm : ∀ i, ∃ p ∈ stage 1, unitOp (two i)-p ∈ diffIdeal d g)
    (hi : ∀ q ∈ squares, q ∈ diffIdeal e (fun i => coeffMap f (g i)) → q=0)
    (P : WOp m K) (hp : coeffMap f P ∈ diffIdeal e (fun i => coeffMap f (g i))) :
    P ∈ diffIdeal d g := by
  have hmem : P ∈ diffIdeal d g ⊔ squares := square_reduction d hd g herm ▸ Submodule.mem_top
  obtain ⟨u,hu,q,hq,rfl⟩ := Submodule.mem_sup.mp hmem
  rw [map_add] at hp
  have hu' := map_ideal f d e h g hu
  have hq' : coeffMap f q ∈ diffIdeal e (fun i => coeffMap f (g i)) := by
    simpa using Submodule.sub_mem _ hp hu'
  have eq := hi _ (map_squares f hq) hq'
  have z : q=0 := by
    apply Finsupp.ext
    intro α
    apply hf
    change f (q α) = f 0
    rw [map_zero]
    exact congrArg (fun p : WOp m L => p α) eq
  simpa [z] using hu

theorem ideal_inclusion (d : Fin m → Derivation ℤ K K) (hd : ∀ i j, Function.Commute (d i) (d j))
    {g f : Fin m → WOp m K} (h : ∀ i, g i ∈ diffIdeal d f) : diffIdeal d g ≤ diffIdeal d f := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,α⟩,rfl⟩
  exact ideal_jet d hd f (h i) α

def firstOrder (i : Fin m) (a b : K) (e : Fin m → K) : WOp m K :=
  a • unitOp 0 + b • uOne i + ∑ j ∈ univ.erase i, e j • (uOne i - uOne j)

def systemOp (a b : Fin m → K) (e : Fin m → Fin m → K) (i : Fin m) : WOp m K :=
  uTwo i - firstOrder i (a i) (b i) (e i)

theorem system_monic (d : Fin m → Derivation ℤ K K) (a b : Fin m → K) (e : Fin m → Fin m → K) :
    ∀ i, ∃ p ∈ stage 1, unitOp (two i)-p ∈ diffIdeal d (systemOp a b e) := by
  intro i
  have h0 : unitOp (K := K) (0 : Fin m → ℕ) ∈ stage 1 :=
    Finsupp.single_mem_supported K _ (show wt (0 : Fin m → ℕ) ≤ 1 by simp [wt_zero])
  have h1 (j : Fin m) : uOne (K := K) j ∈ stage 1 :=
    Finsupp.single_mem_supported K _ (show wt (bump 0 j) ≤ 1 by simp [wt_bump,wt_zero])
  exact ⟨_,Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ (h1 i)))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.sub_mem _ (h1 i) (h1 j))),
    gen_mem d (systemOp a b e) i⟩

theorem eval_system (D : Fin m → V → V) (hd : ∀ i j, Function.Commute (D i) (D j))
    (a b : Fin m → K) (e : Fin m → Fin m → K) (i : Fin m) (v : V) :
    oper D v (systemOp a b e i) = D i (D i v) -
      (a i • v + b i • D i v + ∑ j ∈ univ.erase i, e i j • (D i v - D j v)) := by
  simp only [systemOp,firstOrder,map_sub,map_smul,map_sum,map_add,uTwo,uOne,two,unitOp,oper,
    Finsupp.linearCombination_single,one_smul,jet_bump _ hd]
  simp only [jet,jetL_zero]

def rSys {F : Type*} [Field F] (z : Fin m → F) (a c k : F) := systemOp
  (fun i => a*(z i)⁻¹) (fun i => 1-c*(z i)⁻¹)
  (fun i j => k*((z i)⁻¹-(z i-z j)⁻¹))

def depar (m : ℕ) (c k : K) := -c + k*((m-1 : ℕ) : K)


end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {I K : Type*} [DecidableEq I] [CommRing K]

abbrev State (I : Type*) := I → Bool
abbrev Fib (I K : Type*) := State I → K

def oneSite (i : I) (A : Matrix Bool Bool K) : Module.End K (Fib I K) where
  toFun v s := ∑ b, A (s i) b * v (Function.update s i b)
  map_add' v w := by
    funext s
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext s
    simp [smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_add]

theorem oneSite_ap (i : I) (A : Matrix Bool Bool K) (v : Fib I K) (s : State I) :
    oneSite i A v s = ∑ b, A (s i) b * v (Function.update s i b) := rfl

theorem oneSite_comm {i j : I} (h : i ≠ j) (A B : Matrix Bool Bool K) :
    Commute (oneSite i A) (oneSite j B) := by
  apply LinearMap.ext
  intro v
  funext s
  change oneSite i A (oneSite j B v) s = oneSite j B (oneSite i A v) s
  simp only [oneSite_ap,Finset.mul_sum,Function.update_of_ne h,Function.update_of_ne h.symm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  rw [Function.update_comm h]
  ring

def twoUpdate (s : State I) (i j : I) (b : Bool × Bool) :=
  Function.update (Function.update s i b.1) j b.2

theorem twoUpdate_self {i j : I} (h : i ≠ j) (s : State I) (b c : Bool × Bool) :
    twoUpdate (twoUpdate s i j b) i j c = twoUpdate s i j c := by
  funext z
  by_cases hi : z = i <;> by_cases hj : z = j <;> simp_all [twoUpdate,Function.update_apply]

def twoSite (i j : I) (A : Matrix (Bool × Bool) (Bool × Bool) K) : Module.End K (Fib I K) where
  toFun v s := ∑ b, A (s i,s j) b * v (twoUpdate s i j b)
  map_add' v w := by
    funext s
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    funext s
    simp [smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_add]

theorem twoSite_ap (i j : I) (A : Matrix (Bool × Bool) (Bool × Bool) K) (v : Fib I K) (s : State I) :
    twoSite i j A v s = ∑ b, A (s i,s j) b * v (twoUpdate s i j b) := rfl

theorem twoSite_mul {i j : I} (h : i ≠ j) (A B : Matrix (Bool × Bool) (Bool × Bool) K) :
    twoSite i j (A*B) = twoSite i j A * twoSite i j B := by
  apply LinearMap.ext
  intro v
  funext s
  change twoSite i j (A*B) v s = twoSite i j A (twoSite i j B v) s
  simp only [twoSite_ap,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,twoUpdate_self h]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  simp [twoUpdate,Function.update_of_ne h, mul_assoc]

def swapSite (e : Equiv.Perm I) : Module.End K (Fib I K) where
  toFun v s := v (s ∘ e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem swapSite_mul (a b : Equiv.Perm I) :
    swapSite (K := K) (a*b) = swapSite a * swapSite b := by rfl

theorem swapSite_one : swapSite (K := K) (1 : Equiv.Perm I) = 1 := rfl

theorem update_comp (s : State I) (i : I) (e : Equiv.Perm I) (b : Bool) :
    (Function.update s (e i) b) ∘ e = Function.update (s ∘ e) i b := by
  funext j
  by_cases hj : j=i <;> simp [Function.comp_apply,Function.update_apply,hj]

theorem swapSite_oneSite (e : Equiv.Perm I) (i : I) (A : Matrix Bool Bool K) :
    swapSite e * oneSite i A = oneSite (e i) A * swapSite e := by
  apply LinearMap.ext
  intro v
  funext s
  change (oneSite i A v) (s ∘ e) = oneSite (e i) A (swapSite e v) s
  simp only [oneSite_ap,Function.comp_apply]
  apply sum_congr rfl
  intro b _
  change _ = _ * v ((Function.update s (e i) b) ∘ e)
  rw [update_comp]

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {I K : Type*} [DecidableEq I] [CommRing K]
abbrev PairB := Bool × Bool
abbrev PairM (K : Type*) [CommRing K] := Matrix PairB PairB K
abbrev BitM (K : Type*) [CommRing K] := Matrix Bool Bool K

def leftBit (A : BitM K) : PairM K := fun r c => if c.2 = r.2 then A r.1 c.1 else 0
def rightBit (A : BitM K) : PairM K := fun r c => if c.1 = r.1 then A r.2 c.2 else 0
def flipBit : PairM K := fun r c => if c = (r.2,r.1) then 1 else 0

def createBit : BitM K := fun r _ => if r then 1 else 0
def lowerBit : BitM K := fun r c => if r = false ∧ c = true then 1 else 0
def occBit : BitM K := fun r c => if r = true ∧ c = true then 1 else 0

def twoRep {i j : I} (h : i ≠ j) : PairM K →ₐ[K] Module.End K (Fib I K) where
  toFun := twoSite i j
  map_zero' := by
    apply LinearMap.ext
    intro v
    funext s
    simp [twoSite_ap]
  map_one' := by
    apply LinearMap.ext
    intro v
    funext s
    change twoSite i j 1 v s = v s
    simp [twoSite_ap,Matrix.one_apply,ite_mul,twoUpdate]
  map_add' A B := by
    apply LinearMap.ext
    intro v
    funext s
    simp [twoSite_ap,add_mul,Finset.sum_add_distrib]
  map_mul' := twoSite_mul h
  commutes' c := by
    apply LinearMap.ext
    intro v
    funext s
    change twoSite i j (algebraMap K (PairM K) c) v s = c * v s
    rw [Algebra.algebraMap_eq_smul_one]
    simp [twoSite_ap,Matrix.one_apply,ite_mul,twoUpdate]

theorem twoRep_left {i j : I} (h : i ≠ j) (A : BitM K) :
    twoRep h (leftBit A) = oneSite i A := by
  apply LinearMap.ext
  intro v
  funext s
  change twoSite i j (leftBit A) v s = oneSite i A v s
  simp only [twoSite_ap,oneSite_ap,Fintype.sum_prod_type,leftBit,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  apply sum_congr rfl
  intro b _
  have hx : (Function.update s i b) j = s j := Function.update_of_ne h.symm _ _
  rw [twoUpdate,← hx,Function.update_eq_self]

theorem twoRep_right {i j : I} (h : i ≠ j) (A : BitM K) :
    twoRep h (rightBit A) = oneSite j A := by
  apply LinearMap.ext
  intro v
  funext s
  change twoSite i j (rightBit A) v s = oneSite j A v s
  rw [twoSite_ap,oneSite_ap,Fintype.sum_prod_type,sum_comm]
  simp [rightBit,ite_mul,twoUpdate]

theorem twoRep_flip {i j : I} (h : i ≠ j) :
    twoRep h (flipBit : PairM K) = swapSite (Equiv.swap i j) := by
  apply LinearMap.ext
  intro v
  funext s
  change twoSite i j flipBit v s = v (s ∘ Equiv.swap i j)
  simp only [twoSite_ap,flipBit,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true]
  congr 1
  funext z
  by_cases hi : z = i <;> by_cases hj : z = j <;>
    simp_all [twoUpdate,Function.update_apply,Equiv.swap_apply_def,Function.comp_apply]

def uLeft (d k : K) : PairM K :=
  d • leftBit occBit - k • (rightBit createBit * leftBit lowerBit)
def uRight (d k : K) : PairM K :=
  d • rightBit occBit - k • (leftBit createBit * rightBit lowerBit)
def rFlip (k : K) : PairM K := k • (flipBit - 1)

theorem pair_constant (d k : K) :
    uLeft d k * (uRight d k + rFlip k) = (uRight d k + rFlip k) * uLeft d k := by
  ext ⟨a,b⟩ ⟨c,e⟩
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp [uLeft,uRight,rFlip,Matrix.mul_apply,Fintype.sum_prod_type,leftBit,rightBit,
      createBit,lowerBit,occBit,flipBit,Matrix.one_apply,smul_eq_mul] <;> ring

theorem pair_linear (d k : K) :
    leftBit lowerBit * (uRight d k + rFlip k) + uLeft d k * rightBit lowerBit =
      (uRight d k + rFlip k) * leftBit lowerBit + rightBit lowerBit * uLeft d k := by
  ext ⟨a,b⟩ ⟨c,e⟩
  cases a <;> cases b <;> cases c <;> cases e <;>
    simp [uLeft,uRight,rFlip,Matrix.mul_apply,Fintype.sum_prod_type,leftBit,rightBit,
      createBit,lowerBit,occBit,flipBit,Matrix.one_apply,smul_eq_mul] <;> ring

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset

theorem central_product {A : Type*} [Ring A] (p l q r z : A) (hp : Commute p z) (hl : Commute l z) :
    (p+z*l)*(q+z*r) = p*q + z*(p*r+l*q) + z*(z*(l*r)) := by
  simp only [add_mul,mul_add,mul_assoc,hp.left_comm,hl.left_comm]
  abel

theorem central_pencil {A : Type*} [Ring A] {p q l r z : A}
    (hp : Commute p z) (hq : Commute q z) (hl : Commute l z) (hr : Commute r z)
    (hc : p*q=q*p) (hlin : l*q+p*r=q*l+r*p) (hll : l*r=r*l) :
    Commute (p+z*l) (q+z*r) := by
  change _*_ = _*_
  rw [central_product _ _ _ _ _ hp hl,central_product _ _ _ _ _ hq hr,hc,hll,
    add_comm (p*r) (l*q),hlin]

variable {I K : Type*} [DecidableEq I] [CommRing K]

theorem twoRep_outside {i j : I} (h : i ≠ j) (z : I) (hi : z ≠ i) (hj : z ≠ j)
    (A : PairM K) (B : BitM K) : Commute (twoRep h A) (oneSite z B) := by
  apply LinearMap.ext
  intro v
  funext s
  change twoSite i j A (oneSite z B v) s = oneSite z B (twoSite i j A v) s
  simp only [twoSite_ap,oneSite_ap,Finset.mul_sum,twoUpdate,Function.update_of_ne hi,
    Function.update_of_ne hj,Function.update_of_ne hi.symm,Function.update_of_ne hj.symm]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  rw [Function.update_comm hj.symm,Function.update_comm hi.symm]
  ring

abbrev Cbit (i : I) : Module.End K (Fib I K) := oneSite i createBit
abbrev Hbit (i : I) : Module.End K (Fib I K) := oneSite i occBit
abbrev Lbit (i : I) : Module.End K (Fib I K) := oneSite i lowerBit
def diagBit (k : K) (i j : I) : Module.End K (Fib I K) :=
  k • (swapSite (Equiv.swap i j) - 1)

variable [Fintype I]
def zeroBit (a d k : K) (i : I) : Module.End K (Fib I K) :=
  d • Hbit i + (algebraMap K _ a - k • ∑ z ∈ univ.erase i, Cbit z) * Lbit i

theorem zdiag_commutes (a d k : K) {i j : I} (h : i ≠ j) :
    Commute (zeroBit a d k i) (zeroBit a d k j + diagBit k i j) := by
  let s := (univ.erase i).erase j
  let z : Module.End K (Fib I K) := algebraMap K _ a - k • ∑ l ∈ s, Cbit l
  have zcom (M : PairM K) : Commute (twoRep h M) z := by
    apply (Algebra.commute_algebraMap_right a _).sub_right
    apply Commute.smul_right
    apply Commute.sum_right
    intro l hl
    have eh : l ≠ j ∧ l ≠ i := by simpa [s] using hl
    exact twoRep_outside h l eh.2 eh.1 _ _
  have left : zeroBit a d k i = twoRep h (uLeft d k) + z * twoRep h (leftBit lowerBit) := by
    simp only [uLeft,map_sub,map_smul,map_mul,twoRep_left,twoRep_right]
    rw [zeroBit,←sum_erase_add (univ.erase i) Cbit (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
    dsimp only [z,s,Cbit,Lbit,Hbit]
    simp only [smul_add,sub_mul,add_mul,smul_mul_assoc]
    abel
  have right : zeroBit a d k j+diagBit k i j =
      twoRep h (uRight d k+rFlip k) + z * twoRep h (rightBit lowerBit) := by
    simp only [uRight,rFlip,map_add,map_sub,map_smul,map_mul,twoRep_left,twoRep_right,
      map_one,twoRep_flip,diagBit]
    rw [zeroBit,←sum_erase_add (univ.erase j) Cbit (mem_erase.mpr ⟨h,mem_univ i⟩)]
    dsimp only [z,s,Cbit,Lbit,Hbit]
    rw [Finset.erase_right_comm (a := j) (b := i)]
    simp only [smul_add,sub_mul,add_mul,smul_mul_assoc]
    abel
  rw [left,right]
  apply central_pencil (zcom _) (zcom _) (zcom _) (zcom _)
  · simpa only [map_mul] using congrArg (twoRep h) (pair_constant d k)
  · simpa only [map_add,map_mul] using congrArg (twoRep h) (pair_linear d k)
  · simpa only [twoRep_left,twoRep_right] using (oneSite_comm h
      (lowerBit : BitM K) lowerBit).eq

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {I K : Type*} [DecidableEq I] [CommRing K]

theorem move_smul {A : Type*} [Ring A] [Algebra K A] {u x y : A} (h : SemiconjBy u x y) (k : K) :
    SemiconjBy u (k • x) (k • y) := by
  change _*_ = _*_
  rw [mul_smul_comm,smul_mul_assoc,h.eq]

theorem move_swap (e : Equiv.Perm I) (i j : I) :
    SemiconjBy (swapSite (K := K) e) (swapSite (Equiv.swap i j)) (swapSite (Equiv.swap (e i) (e j))) := by
  change _*_ = _*_
  rw [←swapSite_mul,←swapSite_mul]
  congr 1
  ext z
  by_cases hi : z=i <;> by_cases hj : z=j <;>
    simp_all [Equiv.Perm.mul_apply,Equiv.swap_apply_def]

theorem move_diag (e : Equiv.Perm I) (i j : I) (k : K) :
    SemiconjBy (swapSite e) (diagBit k i j) (diagBit k (e i) (e j)) :=
  move_smul ((move_swap (K := K) e i j).sub_right (SemiconjBy.one_right _)) k

theorem diag_symmetric (k : K) (i j : I) : diagBit k i j = diagBit k j i := by
  simp only [diagBit,Equiv.swap_comm i j]

theorem diag_comm_of_move (k : K) (i j : I) (v : Module.End K (Fib I K))
    (h : Commute (swapSite (Equiv.swap i j)) v) : Commute (diagBit k i j) v :=
  (h.sub_left (Commute.one_left _)).smul_left k

theorem C_comm (i j : I) : Commute (Cbit i : Module.End K (Fib I K)) (Cbit j) := by
  by_cases h : i=j
  · subst j; exact Commute.refl _
  exact oneSite_comm h _ _

variable [Fintype I]

theorem sum_except (f : I → Module.End K (Fib I K)) (i : I) :
    ∑ j ∈ univ.erase i, f j = (∑ j, f j)-f i :=
  eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))

theorem move_zero (e : Equiv.Perm I) (a d k : K) (i : I) :
    SemiconjBy (swapSite e) (zeroBit a d k i) (zeroBit a d k (e i)) := by
  have allc : Commute (swapSite e) (∑ z : I, (Cbit z : Module.End K (Fib I K))) := by
    change _*_ = _*_
    rw [mul_sum,sum_mul]
    simp only [Cbit,swapSite_oneSite]
    exact Equiv.sum_comp e (fun z => oneSite z (createBit : BitM K) * swapSite e)
  have hs : SemiconjBy (swapSite e) (Cbit i : Module.End K (Fib I K)) (Cbit (e i)) :=
    swapSite_oneSite e i _
  simp only [zeroBit,sum_except]
  have hH : SemiconjBy (swapSite e) (Hbit (K := K) i) (Hbit (e i)) := swapSite_oneSite e i _
  have hL : SemiconjBy (swapSite e) (Lbit (K := K) i) (Lbit (e i)) := swapSite_oneSite e i _
  have hSum : SemiconjBy (swapSite e) _ _ := allc.eq
  have hA : SemiconjBy (swapSite e) (algebraMap K (Module.End K (Fib I K)) a)
      (algebraMap K _ a) := (Algebra.commute_algebraMap_right a _).eq
  exact (move_smul hH d).add_right ((hA.sub_right (move_smul (hSum.sub_right hs) k)).mul_right hL)

theorem C_zero_comm (a d k : K) {i j : I} (h : i ≠ j) :
    Commute (Cbit i) (zeroBit a d k j) :=
  ((oneSite_comm h createBit occBit).smul_right d).add_right
    (((Algebra.commute_algebraMap_right a _).sub_right ((Commute.sum_right _ _ _ fun z _ =>
      C_comm i z).smul_right k)).mul_right (oneSite_comm h createBit lowerBit))

theorem diag_disj (k : K) {i j p q : I} (hp : p ≠ i) (hp' : p ≠ j) (hq : q ≠ i) (hq' : q ≠ j) :
    Commute (diagBit k i j) (diagBit k p q) := by
  apply diag_comm_of_move
  simpa [Commute,SemiconjBy,Equiv.swap_apply_of_ne_of_ne,hp,hp',hq,hq'] using move_diag (Equiv.swap i j) p q k

theorem diag_zero_disj (a d k : K) {i j p : I} (hp : p ≠ i) (hp' : p ≠ j) :
    Commute (diagBit k i j) (zeroBit a d k p) := by
  apply diag_comm_of_move
  simpa [Commute,SemiconjBy,Equiv.swap_apply_of_ne_of_ne,hp,hp'] using move_zero (Equiv.swap i j) a d k p

theorem diag_C_disj (k : K) {i j p : I} (hp : p ≠ i) (hp' : p ≠ j) :
    Commute (diagBit k i j) (Cbit p) := by
  apply diag_comm_of_move
  simpa [Commute,SemiconjBy,Cbit,Equiv.swap_apply_of_ne_of_ne,hp,hp'] using swapSite_oneSite (K := K) (Equiv.swap i j) p createBit

theorem diag_triangle (k : K) {i j t : I} (hti : t ≠ i) (htj : t ≠ j) :
    Commute (diagBit k i j) (diagBit k i t + diagBit k j t) := by
  apply diag_comm_of_move
  simpa only [Commute,SemiconjBy,Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hti htj,
    add_comm (diagBit k j t) (diagBit k i t)] using
    (move_diag (Equiv.swap i j) i t k).add_right (move_diag (Equiv.swap i j) j t k)

theorem diag_zero_triangle (a d k : K) (i j : I) :
    Commute (diagBit k i j) (zeroBit a d k i + zeroBit a d k j) := by
  apply diag_comm_of_move
  simpa only [Commute,SemiconjBy,Equiv.swap_apply_left,Equiv.swap_apply_right,
    add_comm (zeroBit a d k j) (zeroBit a d k i)] using
    (move_zero (Equiv.swap i j) a d k i).add_right (move_zero (Equiv.swap i j) a d k j)

theorem diag_C_pair (k : K) (i j : I) : Commute (diagBit k i j) (Cbit i + Cbit j) := by
  apply diag_comm_of_move
  have x (t : I) : SemiconjBy (swapSite (Equiv.swap i j)) (Cbit (K := K) t) (Cbit ((Equiv.swap i j) t)) :=
    swapSite_oneSite _ _ _
  simpa only [Commute,SemiconjBy,Equiv.swap_apply_left,Equiv.swap_apply_right,
    add_comm (Cbit j) (Cbit i)] using (x i).add_right (x j)

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
section Curvature
variable {T K E : Type*} [Field K] [LieRing E] [LieAlgebra K E]

theorem weighted_residues (s : Finset T) (r : E) (a b : T → E)
    (w : K) (u v : T → K)
    (har : ∀ i ∈ s, ⁅a i,r⁆ = ⁅r,b i⁆)
    (hab : ∀ i ∈ s, ⁅a i,b i⁆ = -⁅r,b i⁆)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⁅a i,b j⁆ = 0)
    (hw : ∀ i ∈ s, w*v i - w*u i - u i*v i = 0) :
    ⁅w • r + ∑ i ∈ s, u i • a i, (-w) • r + ∑ i ∈ s, v i • b i⁆ = 0 := by
  classical
  have inner (i : T) (hi : i ∈ s) : (∑ j ∈ s, (u i*v j) • ⁅a i,b j⁆) =
      (u i*v i) • (-⁅r,b i⁆) := by
    rw [sum_eq_single_of_mem i hi,hab i hi]
    intro j hj hji
    rw [hsep i hi j hj hji.symm,smul_zero]
  have aa : ⁅∑ i ∈ s, u i • a i, ∑ j ∈ s, v j • b j⁆ =
      ∑ i ∈ s, (u i*v i) • (-⁅r,b i⁆) := by
    simp only [sum_lie,lie_sum,smul_lie,lie_smul,smul_smul]
    simp only [smul_sum,smul_smul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    simpa only [mul_comm] using inner i hi
  rw [add_lie,lie_add,lie_add,aa]
  simp only [smul_lie,lie_smul,lie_self,smul_zero,zero_add,lie_sum,sum_lie,smul_lie,lie_smul,
    smul_sum,smul_smul]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  rw [har i hi]
  simp only [neg_mul,mul_neg,neg_smul,smul_neg]
  rw [mul_comm (v i) w,show w*v i = w*u i+u i*v i by linear_combination hw i hi,add_smul]
  module

theorem constant_residues (s : Finset T) (c e r : E) (a b : T → E)
    (w : K) (u v : T → K)
    (hc : ⁅c,e⁆ = 0) (hr : ⁅c+e,r⁆ = 0)
    (ha : ∀ i ∈ s, ⁅a i,e⁆ = 0) (hb : ∀ i ∈ s, ⁅c,b i⁆ = 0)
    (hz : ⁅w • r + ∑ i ∈ s, u i • a i, (-w) • r + ∑ i ∈ s, v i • b i⁆ = 0) :
    ⁅c + (w • r + ∑ i ∈ s, u i • a i), e + ((-w) • r + ∑ i ∈ s, v i • b i)⁆ = 0 := by
  have haz : ⁅∑ i ∈ s, u i • a i,e⁆ = 0 := by
    rw [sum_lie]
    exact sum_eq_zero fun i hi => by rw [smul_lie,ha i hi,smul_zero]
  have hbz : ⁅c,∑ i ∈ s, v i • b i⁆ = 0 := by
    rw [lie_sum]
    exact sum_eq_zero fun i hi => by rw [lie_smul,hb i hi,smul_zero]
  have four (x y z t : E) : ⁅x+y,z+t⁆ = (⁅x,z⁆+⁅x,t⁆)+(⁅y,z⁆+⁅y,t⁆) := by
    rw [add_lie,lie_add x,lie_add y]
  rw [four,hc,hz,lie_add,add_lie,haz,hbz,smul_lie,lie_smul]
  rw [add_lie] at hr
  have he : ⁅r,e⁆ = ⁅c,r⁆ := by
    exact (lie_skew r e).symm.trans (eq_neg_of_add_eq_zero_left hr).symm
  rw [he]
  simp

end Curvature
end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
open scoped X1Muir.Commutator
variable {I K : Type*} [DecidableEq I] [Fintype I] [Field K]

def pole (a d k : K) (i : I) : Option I → Module.End K (Fib I K)
  | none => zeroBit a d k i
  | some j => diagBit k i j

def loc (z : I → K) : Option I → K := fun p => p.elim 0 z
def amat (a d k : K) (z : I → K) (i : I) : Module.End K (Fib I K) :=
  Cbit i + ∑ p ∈ univ.erase (some i), (z i - loc z p)⁻¹ • pole a d k i p

theorem eqzero_lie {A : Type*} [Ring A] {v w : A} : ⁅v,w⁆ = 0 ↔ Commute v w := sub_eq_zero

theorem triple_brackets {A : Type*} [Ring A] {r a b : A} (h : Commute r (a+b))
    (g : Commute a (r+b)) : ⁅a,r⁆ = ⁅r,b⁆ ∧ ⁅a,b⁆ = -⁅r,b⁆ := by
  have h1 := eqzero_lie.mpr h
  have h2 := eqzero_lie.mpr g
  rw [lie_add] at h1 h2
  have e : ⁅a,r⁆ = ⁅r,b⁆ := (lie_skew a r).symm.trans (neg_eq_of_add_eq_zero_right h1)
  exact ⟨e,(eq_neg_of_add_eq_zero_right h2).trans (congrArg Neg.neg e)⟩

theorem pole_triple (a d k : K) {i j : I} (h : i ≠ j) (p : Option I)
    (hi : p ≠ some i) (hj : p ≠ some j) :
    ⁅pole a d k i p,diagBit k i j⁆ = ⁅diagBit k i j,pole a d k j p⁆ ∧
    ⁅pole a d k i p,pole a d k j p⁆ = -⁅diagBit k i j,pole a d k j p⁆ := by
  apply triple_brackets
  · cases p with
    | none => exact diag_zero_triangle a d k i j
    | some t => exact diag_triangle k (fun eq => hi (congrArg some eq)) (fun eq => hj (congrArg some eq))
  · cases p with
    | none => exact (add_comm (diagBit k i j) (zeroBit a d k j)) ▸ zdiag_commutes a d k h
    | some t =>
      change Commute (diagBit k i t) (diagBit k i j + diagBit k j t)
      rw [diag_symmetric k j t]
      exact diag_triangle k (Ne.symm h) (fun eq => hj (congrArg some eq.symm))

theorem pole_disj (a d k : K) {i j : I} (h : i ≠ j) (p q : Option I)
    (hi : p ≠ some i) (hj : p ≠ some j) (gi : q ≠ some i) (gj : q ≠ some j) (hne : p ≠ q) :
    Commute (pole a d k i p) (pole a d k j q) := by
  cases p with
  | none =>
    cases q with
    | none => contradiction
    | some u => exact (diag_zero_disj a d k h (fun e => gi (congrArg some e.symm))).symm
  | some t =>
    cases q with
    | none => exact diag_zero_disj a d k (Ne.symm h) (fun e => hj (congrArg some e.symm))
    | some u =>
      exact diag_disj k (Ne.symm h) (fun e => hj (congrArg some e.symm))
        (fun e => gi (congrArg some e)) (fun e => hne (congrArg some e.symm))

theorem pole_C (a d k : K) {i j : I} (h : i ≠ j) (p : Option I) (hj : p ≠ some j) :
    Commute (pole a d k i p) (Cbit j) := by
  cases p with
  | none => exact (C_zero_comm a d k (Ne.symm h)).symm
  | some u => exact diag_C_disj k (Ne.symm h) (fun e => hj (congrArg some e.symm))

theorem loc_inj (z : I → K) (hi : Function.Injective z) (hn : ∀ i, z i ≠ 0) :
    Function.Injective (loc z) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact (hn j h.symm).elim
  · exact (hn i h).elim
  · exact congrArg some (hi h)

theorem amat_comm (a d k : K) (z : I → K) (hi : Function.Injective z) (hn : ∀ i, z i ≠ 0)
    (i j : I) : Commute (amat a d k z i) (amat a d k z j) := by
  by_cases h : i=j
  · subst j; exact Commute.refl _
  classical
  let s : Finset (Option I) := (univ.erase (some i)).erase (some j)
  let u (p : Option I) := (z i - loc z p)⁻¹
  let v (p : Option I) := (z j - loc z p)⁻¹
  let w := (z i - z j)⁻¹
  have sep (p : Option I) (hp : p ∈ s) : p ≠ some j ∧ p ≠ some i := by simpa [s] using hp
  have fei : amat a d k z i = Cbit i + (w • diagBit k i j + ∑ p ∈ s, u p • pole a d k i p) := by
    rw [amat,←sum_erase_add _ _ (show some j ∈ univ.erase (some i) by simp [Ne.symm h])]
    exact congrArg _ (add_comm _ _)
  have fej : amat a d k z j = Cbit j + ((-w) • diagBit k i j + ∑ p ∈ s, v p • pole a d k j p) := by
    rw [amat,←sum_erase_add _ _ (show some i ∈ univ.erase (some j) by simp [h])]
    rw [erase_right_comm (a := some j) (b := some i)]
    change Cbit j + (_ + (z j-z i)⁻¹ • diagBit k j i) = _
    rw [←neg_sub (z i) (z j),inv_neg,diag_symmetric k j i]
    exact congrArg _ (add_comm _ _)
  apply eqzero_lie.mp
  rw [fei,fej]
  apply constant_residues s (Cbit i) (Cbit j) (diagBit k i j) (pole a d k i) (pole a d k j) w u v
  · exact eqzero_lie.mpr (C_comm _ _)
  · exact eqzero_lie.mpr (diag_C_pair k i j).symm
  · exact fun p hp => eqzero_lie.mpr (pole_C a d k h p (sep p hp).1)
  · exact fun p hp => eqzero_lie.mpr (pole_C a d k (Ne.symm h) p (sep p hp).2).symm
  apply weighted_residues s (diagBit k i j) (pole a d k i) (pole a d k j) w u v
  · exact fun p hp => (pole_triple a d k h p (sep p hp).2 (sep p hp).1).1
  · exact fun p hp => (pole_triple a d k h p (sep p hp).2 (sep p hp).1).2
  · exact fun p hp q hq e => eqzero_lie.mpr
      (pole_disj a d k h p q (sep p hp).2 (sep p hp).1 (sep q hq).2 (sep q hq).1 e)
  · intro p hp
    have hz : z i-z j ≠ 0 := sub_ne_zero.mpr (hi.ne h)
    have h1 : z i-loc z p ≠ 0 := sub_ne_zero.mpr ((loc_inj z hi hn).ne (sep p hp).2.symm)
    have h2 : z j-loc z p ≠ 0 := sub_ne_zero.mpr ((loc_inj z hi hn).ne (sep p hp).1.symm)
    dsimp only [u,v,w]
    field_simp
    ring

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {I K : Type*} [DecidableEq I] [Fintype I] [Field K]

def ket (s : State I) : Fib I K := fun t => if t=s then 1 else 0
def vac : State I := fun _ => false
def ins (s : State I) (i : I) := Function.update s i true
def dropBit (s : State I) (i : I) := Function.update s i false
def occupancy (s : State I) := ∑ i, (s i).toNat

theorem update_match (s t : State I) (i : I) (b : Bool) :
    Function.update t i b = s ↔ b=s i ∧ Function.update s i (t i)=t := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl,e⟩
    funext j
    by_cases h : j=i
    · simp [h]
    · simpa [h] using (congrFun e j).symm

theorem site_entry (A : BitM K) (s t : State I) (i : I) :
    oneSite i A (ket s) t = if Function.update s i (t i)=t then A (t i) (s i) else 0 := by
  classical
  rw [oneSite_ap]
  simp only [Fintype.sum_bool,ket]
  simp only [update_match s t i true,update_match s t i false]
  by_cases e : Function.update s i (t i)=t <;> cases b : s i <;> simp [e,b]

theorem C_ket (s : State I) (i : I) : Cbit i (ket (K := K) s) = ket (ins s i) := by
  funext t
  rw [site_entry]
  cases h : t i with
  | false =>
    have ne : t ≠ ins s i := fun e => by simpa [ins,h] using congrFun e i
    simp [createBit,h,ket,ne]
  | true =>
    by_cases e : t = Function.update s i true <;> simp [createBit,ket,ins,e,eq_comm]

theorem H_ket (s : State I) (i : I) :
    Hbit i (ket (K := K) s) = if s i then ket s else 0 := by
  funext t
  rw [site_entry]
  by_cases h : t=s
  · subst t; cases e : s i <;> simp [e,ket,occBit,Function.update_eq_self]
  · cases ti : t i <;> cases si : s i <;> simp_all [ket,occBit,Function.update_eq_self]
    rw [← si,Function.update_eq_self]
    exact fun e => (h e.symm).elim

theorem L_ket (s : State I) (i : I) :
    Lbit i (ket (K := K) s) = if s i then ket (dropBit s i) else 0 := by
  funext t
  rw [site_entry]
  cases ti : t i <;> cases si : s i
  · simp [si,ti,lowerBit]
  · by_cases e : t = Function.update s i false <;> simp [si,ti,lowerBit,dropBit,ket,e,eq_comm]
  · simp [si,ti,lowerBit]
  · have ne : t ≠ dropBit s i := fun e => by simpa [dropBit,ti] using congrFun e i
    simp [si,ti,lowerBit,ket,ne]

theorem perm_ket (s : State I) (e : Equiv.Perm I) :
    swapSite e (ket (K := K) s) = ket (s ∘ e.symm) := by
  funext t
  change (if t ∘ e=s then (1:K) else 0) = if t=s ∘ e.symm then 1 else 0
  have h : t ∘ e=s ↔ t=s ∘ e.symm := by
    constructor
    · intro h; funext j; simpa [Function.comp_apply] using congrFun h (e.symm j)
    · intro h; rw [h]; ext j; simp
  simp only [h]

theorem occ_perm (s : State I) (e : Equiv.Perm I) : occupancy (s ∘ e) = occupancy s :=
  Equiv.sum_comp e (fun i => (s i).toNat)

theorem occ_update (s : State I) (i : I) (b : Bool) :
    occupancy (Function.update s i b) + (s i).toNat = occupancy s + b.toNat := by
  unfold occupancy
  rw [←sum_erase_add univ _ (mem_univ i),←sum_erase_add univ (fun j => (s j).toNat) (mem_univ i)]
  have e : (∑ j ∈ univ.erase i, (Function.update s i b j).toNat) =
      ∑ j ∈ univ.erase i, (s j).toNat := sum_congr rfl fun j hj => by simp [ne_of_mem_erase hj]
  rw [e,Function.update_self]
  omega

def low (n : ℕ) : Submodule K (Fib I K) where
  carrier := {v | ∀ s, n ≤ occupancy s → v s = 0}
  zero_mem' := by simp
  add_mem' hv hw s h := by simp [hv s h,hw s h]
  smul_mem' c v hv s h := by simp [hv s h]

theorem low_mono {n k : ℕ} (h : n ≤ k) : low (I := I) (K := K) n ≤ low k :=
  fun _ hv s e => hv s (h.trans e)

theorem ket_low (s : State I) (n : ℕ) (h : occupancy s < n) : ket (K := K) s ∈ low n := by
  intro t ht
  exact if_neg fun e => by subst t; omega

theorem ket_expansion (v : Fib I K) : v = ∑ s, v s • ket s := by
  funext t
  simp [Finset.sum_apply,ket,smul_eq_mul,mul_ite]

theorem zket_low (s : State I) (a d k : K) (i : I) : zeroBit a d k i (ket s) ∈ low (occupancy s+1) := by
  have hbase : ket (K := K) s ∈ low (occupancy s+1) := ket_low _ _ (Nat.lt_succ_self _)
  rw [zeroBit,LinearMap.add_apply,LinearMap.smul_apply,H_ket,Module.End.mul_apply,L_ket]
  apply Submodule.add_mem
  · apply Submodule.smul_mem
    split <;> simp_all [Submodule.zero_mem]
  · split
    · rename_i hi
      rw [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply]
      apply Submodule.sub_mem
      · change a • ket (dropBit s i) ∈ _
        apply Submodule.smul_mem
        apply ket_low
        have hh := occ_update s i false
        simp [hi,dropBit] at hh ⊢
        omega
      · apply Submodule.smul_mem
        apply Submodule.sum_mem
        intro j hj
        rw [C_ket]
        apply ket_low
        have h1 := occ_update s i false
        have h2 := occ_update (dropBit s i) j true
        simp [hi,dropBit,ins] at h1 h2 ⊢
        omega
    · simp [Submodule.zero_mem]

theorem amat_ket_low (s : State I) (a d k : K) (z : I → K) (i : I) :
    amat a d k z i (ket s) - ket (ins s i) ∈ low (occupancy s+1) := by
  rw [amat,LinearMap.add_apply,C_ket,add_sub_cancel_left,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro p _
  rw [LinearMap.smul_apply]
  apply Submodule.smul_mem
  cases p with
  | none => exact zket_low s a d k i
  | some j =>
    change ((k • (swapSite (Equiv.swap i j) - 1)) : Module.End K (Fib I K)) (ket s) ∈ _
    rw [LinearMap.smul_apply,LinearMap.sub_apply,perm_ket]
    apply Submodule.smul_mem
    exact Submodule.sub_mem _ (ket_low _ _ (by rw [occ_perm]; omega)) (ket_low _ _ (by omega))

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {I K : Type*} [DecidableEq I] [Fintype I]

section Constants
variable [CommRing K]

def dVec (D : Derivation ℤ K K) : Fib I K →+ Fib I K where
  toFun v s := D (v s)
  map_zero' := by funext s; exact map_zero D
  map_add' v w := by funext s; exact map_add D _ _

theorem dVec_smul (D : Derivation ℤ K K) (c : K) (v : Fib I K) :
    dVec D (c • v) = D c • v + c • dVec D v := by
  funext s
  change D (c*v s) = D c * v s + c * D (v s)
  rw [D.leibniz]
  simp [smul_eq_mul,mul_comm,add_comm]

def constMat (D : Derivation ℤ K K) (A : Module.End K (Fib I K)) :=
  Function.Commute (dVec D) A

theorem const_add {D : Derivation ℤ K K} {A B : Module.End K (Fib I K)}
    (h : constMat D A) (g : constMat D B) : constMat D (A+B) := by
  intro v
  simp only [LinearMap.add_apply,map_add,h v,g v]

theorem const_sub {D : Derivation ℤ K K} {A B : Module.End K (Fib I K)}
    (h : constMat D A) (g : constMat D B) : constMat D (A-B) := by
  intro v
  simp only [LinearMap.sub_apply,map_sub,h v,g v]

theorem const_mul {D : Derivation ℤ K K} {A B : Module.End K (Fib I K)}
    (h : constMat D A) (g : constMat D B) : constMat D (A*B) := fun v => by
  change dVec D (A (B v)) = A (B (dVec D v))
  rw [h _,g _]

theorem const_smul {D : Derivation ℤ K K} {A : Module.End K (Fib I K)} {c : K}
    (hc : D c=0) (h : constMat D A) : constMat D (c • A) := by
  intro v
  rw [LinearMap.smul_apply,dVec_smul,hc,zero_smul,zero_add,h _,LinearMap.smul_apply]

theorem const_sum {T : Type*} {D : Derivation ℤ K K} (s : Finset T)
    (A : T → Module.End K (Fib I K)) (h : ∀ i ∈ s, constMat D (A i)) :
    constMat D (∑ i ∈ s, A i) := by
  intro v
  rw [LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  exact sum_congr rfl fun i hi => h i hi v

theorem const_site (D : Derivation ℤ K K) (i : I) (A : BitM K) (h : ∀ r c, D (A r c) = 0) :
    constMat D (oneSite i A) := by
  intro v
  funext s
  change D (∑ b, A (s i) b * v (Function.update s i b)) =
    ∑ b, A (s i) b * D (v (Function.update s i b))
  rw [map_sum]
  exact sum_congr rfl fun b _ => by simp [D.leibniz,h,smul_eq_mul]

theorem const_C (D : Derivation ℤ K K) (i : I) : constMat D (Cbit i) :=
  const_site D i _ fun r c => by cases r <;> simp [createBit,Derivation.map_one_eq_zero]

theorem const_zeroBit (D : Derivation ℤ K K) {a d k : K} (ha : D a=0) (hd : D d=0)
    (hk : D k=0) (i : I) : constMat D (zeroBit a d k i) := by
  apply const_add
  · apply const_smul hd
    exact const_site D i _ fun r c => by cases r <;> cases c <;> simp [occBit,Derivation.map_one_eq_zero]
  · apply const_mul
    · apply const_sub
      · intro v
        change dVec D (a • v) = a • dVec D v
        rw [dVec_smul,ha,zero_smul,zero_add]
      · exact const_smul hk (const_sum _ _ fun z _ => const_C D z)
    · exact const_site D i _ fun r c => by cases r <;> cases c <;> simp [lowerBit,Derivation.map_one_eq_zero]

end Constants

variable [Field K]

theorem const_pole (D : Derivation ℤ K K) {a d k : K} (ha : D a=0) (hd : D d=0)
    (hk : D k=0) (i : I) (p : Option I) : constMat D (pole a d k i p) := by
  cases p with
  | none => exact const_zeroBit D ha hd hk i
  | some j => exact const_smul hk (const_sub (fun _ => rfl) (fun _ => rfl))

theorem dVec_amat (ch : Chart I K) {a d k : K} (i j : I) (h : i ≠ j)
    (ha : ch.der i a=0) (hd : ch.der i d=0) (hk : ch.der i k=0) (v : Fib I K) :
    dVec (ch.der i) (amat a d k ch.coord j v) =
      (ch.coord j-ch.coord i)⁻¹^2 • (diagBit k j i v) + amat a d k ch.coord j (dVec (ch.der i) v) := by
  let D := ch.der i
  let s := univ.erase (some j)
  let r (p : Option I) := (ch.coord j-loc ch.coord p)⁻¹
  have single (p : Option I) (hp : p ≠ some i) : D (r p) = 0 := by
    cases p with
    | none => simp [D,r,loc,Derivation.leibniz_inv,ch.coord_der,h]
    | some t =>
      have ht : i ≠ t := fun e => hp (congrArg some e.symm)
      simp [D,r,loc,Derivation.leibniz_inv,ch.coord_der,h,ht]
  have own : D (r (some i)) = (ch.coord j-ch.coord i)⁻¹^2 := by
    simp [D,r,loc,Derivation.leibniz_inv,ch.coord_der,h,smul_eq_mul]
  have de : (∑ p ∈ s, D (r p) • (pole a d k j p v)) =
      (ch.coord j-ch.coord i)⁻¹^2 • diagBit k j i v := by
    rw [sum_eq_single_of_mem (some i) (by simp [s,h]),own]
    · rfl
    · intro p _ hp
      rw [single p hp,zero_smul]
  change dVec D (amat a d k ch.coord j v) = _
  simp only [amat,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,map_add,map_sum,
    dVec_smul,(const_C D j) v,(const_pole D ha hd hk j _) v,Finset.sum_add_distrib]
  change _ + ((∑ p ∈ s, D (r p) • _) + _) = _
  rw [de]
  abel

def conn (ch : Chart I K) (a d k : K) (i : I) : Fib I K →+ Fib I K :=
  dVec (ch.der i) + (amat a d k ch.coord i).toAddMonoidHom

theorem conn_scalar (ch : Chart I K) (a d k : K) (i : I) (r : K) (v : Fib I K) :
    conn ch a d k i (r • v) = ch.der i r • v + r • conn ch a d k i v := by
  simp only [conn,AddMonoidHom.add_apply,LinearMap.toAddMonoidHom_coe,map_smul,dVec_smul,smul_add]
  abel

theorem conn_flat (ch : Chart I K) {a d k : K} (ha : ∀ i, ch.der i a=0)
    (hd : ∀ i, ch.der i d=0) (hk : ∀ i, ch.der i k=0) (i j : I) :
    Function.Commute (conn ch a d k i) (conn ch a d k j) := by
  intro v
  by_cases e : i=j
  · rw [e]
  have e' : j ≠ i := Ne.symm e
  have dc : dVec (ch.der i) (dVec (ch.der j) v) = dVec (ch.der j) (dVec (ch.der i) v) :=
    funext fun s => ch.comm i j (v s)
  have ac := congrArg (fun A : Module.End K (Fib I K) => A v)
    (amat_comm a d k ch.coord ch.coord_inj ch.coord_ne i j).eq
  change amat a d k ch.coord i (amat a d k ch.coord j v) = _ at ac
  simp only [conn,AddMonoidHom.add_apply,LinearMap.toAddMonoidHom_coe,map_add,
    dVec_amat ch i j e (ha i) (hd i) (hk i),dVec_amat ch j i e' (ha j) (hd j) (hk j),dc,ac]
  rw [←neg_sub (ch.coord i) (ch.coord j),inv_neg,even_two.neg_pow,diag_symmetric k j i]
  abel

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {m : ℕ} {K : Type*} [Field K]
open scoped X1Muir.IntScalars

theorem dVec_ket (d : Derivation ℤ K K) (s : State (Fin m)) : dVec d (ket s) = 0 := by
  funext t
  change d (if t=s then 1 else 0) = 0
  split <;> simp [Derivation.map_one_eq_zero]

theorem amat_lifts (ch : Chart (Fin m) K) (a d k : K) (i : Fin m) (n : ℕ)
    (v : Fib (Fin m) K) (hv : v ∈ low n) : amat a d k ch.coord i v ∈ low (n+1) := by
  rw [ket_expansion v,map_sum]
  apply Submodule.sum_mem
  intro s _
  rw [map_smul]
  by_cases h : occupancy s < n
  · apply Submodule.smul_mem
    have h1 := amat_ket_low s a d k ch.coord i
    have h2 : ket (K := K) (ins s i) ∈ low (n+1) := ket_low _ _ (by
      have e := occ_update s i true
      simp only [ins,Bool.toNat_true] at e ⊢
      omega)
    have h3 := (low_mono (K := K) (show occupancy s+1 ≤ n+1 by omega)) h1
    simpa using (low (I := Fin m) (K := K) (n+1)).add_mem h3 h2
  · rw [hv s (Nat.le_of_not_lt h),zero_smul]; exact Submodule.zero_mem _

theorem conn_lifts (ch : Chart (Fin m) K) (a d k : K) (i : Fin m) (n : ℕ)
    (v : Fib (Fin m) K) (hv : v ∈ low n) : conn ch a d k i v ∈ low (n+1) := by
  apply Submodule.add_mem
  · intro s hs
    change ch.der i (v s) = 0
    rw [hv s (by omega),map_zero]
  · exact amat_lifts ch a d k i n v hv

def mask (α : Fin m → ℕ) : State (Fin m) := fun i => decide (α i=1)

theorem mask_val {α : Fin m → ℕ} (h : ∀ i, α i ≤ 1) (i : Fin m) :
    ((mask α) i).toNat = α i := by
  have := h i
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with e | e <;> simp [mask,e]

theorem mask_wt {α : Fin m → ℕ} (h : ∀ i, α i ≤ 1) : occupancy (mask α) = wt α :=
  sum_congr rfl fun i _ => mask_val h i

theorem square_triangular (ch : Chart (Fin m) K) (a d k : K)
    (hc : ∀ i j, Function.Commute (conn ch a d k i) (conn ch a d k j))
    (α : Fin m → ℕ) (hs : ∀ i, α i ≤ 1) :
    jet (fun j => conn ch a d k j) α (ket vac) - ket (mask α) ∈ low (wt α) := by
  apply exp_ind (fun β => (∀ i, β i ≤ 1) →
    jet (fun j => conn ch a d k j) β (ket vac) - ket (mask β) ∈ low (wt β)) _ _ α hs
  · intro _
    have he : mask (0 : Fin m → ℕ) = vac := by funext; simp [mask,vac]
    simp [jet,jetL_zero,he,Submodule.zero_mem]
  · intro β i ih hb
    have hβ (j : Fin m) : β j ≤ 1 := le_trans (Nat.le_add_right _ _) (hb j)
    have hi : β i=0 := by have h := hb i; simp [bump] at h; exact h
    have he : mask (bump β i) = ins (mask β) i := by
      funext t
      by_cases ht : t=i <;> simp [mask,ins,bump,ht,hi]
    rw [jet_bump _ hc,he,wt_bump]
    have h1 := conn_lifts ch a d k i (wt β) _ (ih hβ)
    have h2 := amat_ket_low (mask β) a d k ch.coord i
    rw [mask_wt hβ] at h2
    rw [map_sub] at h1
    have hv : conn ch a d k i (ket (mask β)) = amat a d k ch.coord i (ket (mask β)) := by
      simp [conn,dVec_ket]
    rw [hv] at h1
    simpa using Submodule.add_mem _ h1 h2

theorem square_independent (ch : Chart (Fin m) K) (a d k : K)
    (hc : ∀ i j, Function.Commute (conn ch a d k i) (conn ch a d k j))
    (P : WOp m K) (hs : P ∈ squares) (hz : oper (fun i => conn ch a d k i) (ket vac) P = 0) :
    P = 0 := by
  classical
  by_contra hn
  have hp : P.support.Nonempty := Finsupp.support_nonempty_iff.mpr hn
  obtain ⟨α,hα,hm⟩ := exists_max_image P.support wt hp
  have hbin {β} (hb : β ∈ P.support) : ∀ i, β i ≤ 1 := hs hb
  have hval {β} (hb : β ∈ P.support) :
      jet (fun i => conn ch a d k i) β (ket vac) (mask α) = ket (K := K) (mask β) (mask α) := by
    have h := square_triangular ch a d k hc β (hbin hb) (mask α) (by
      rw [mask_wt (hbin hα)]; exact hm β hb)
    exact sub_eq_zero.mp h
  have sum := congrFun hz (mask α)
  change (∑ β ∈ P.support, P β • jet (fun i => conn ch a d k i) β (ket vac)) (mask α) = 0 at sum
  rw [Finset.sum_apply,sum_eq_single_of_mem α hα] at sum
  · simp only [Pi.smul_apply,smul_eq_mul,hval hα,ket,if_true,mul_one] at sum
    exact Finsupp.mem_support_iff.mp hα sum
  · intro β hb hne
    have ne : mask α ≠ mask β := by
      intro e
      apply hne
      funext i
      rw [←mask_val (hbin hb) i,←mask_val (hbin hα) i,e]
    simp [hval hb,ket,ne]

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {m : ℕ} {K : Type*} [Field K]
def firstKet (i : Fin m) : Fib (Fin m) K := ket (ins vac i)

theorem sum_options {A : Type*} [AddCommGroup A] (f : Option (Fin m) → A) (i : Fin m) :
    ∑ t ∈ univ.erase (some i), f t = f none + ∑ j ∈ univ.erase i, f (some j) := by
  have h1 := sum_erase_add univ f (mem_univ (some i))
  have h2 := sum_erase_add univ (fun j => f (some j)) (mem_univ i)
  rw [Fintype.sum_option] at h1
  apply add_right_cancel (b := f (some i))
  rw [h1,add_assoc,h2]

theorem diag_vac (k : K) (i j : Fin m) : diagBit k i j (ket vac) = 0 := by
  rw [diagBit,LinearMap.smul_apply,LinearMap.sub_apply,perm_ket]
  have h : (vac : State (Fin m)) ∘ (Equiv.swap i j).symm = vac := rfl
  rw [h]
  simp

theorem diag_first (k : K) (i j : Fin m) :
    diagBit k i j (firstKet i) = k • (firstKet j - firstKet i) := by
  rw [firstKet,diagBit,LinearMap.smul_apply,LinearMap.sub_apply,perm_ket]
  have he : ins vac i ∘ (Equiv.swap i j).symm = ins vac j := by
    funext t
    by_cases e : i=j
    · subst j; simp
    · by_cases ht : t=j
      · subst t; simp [ins,vac,e,Ne.symm e]
      · by_cases hu : t=i
        · subst t; simp [ins,vac,e,Ne.symm e]
        · simp [ins,vac,Equiv.swap_apply_def,ht,hu]
  rw [he]
  rfl

theorem zero_vac (a d k : K) (i : Fin m) : zeroBit a d k i (ket vac) = 0 := by
  rw [zeroBit,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,H_ket,L_ket]
  simp [vac]

theorem zero_first (a d k : K) (i : Fin m) : zeroBit a d k i (firstKet i) =
    d • firstKet i + (a • ket vac - k • ∑ j ∈ univ.erase i, firstKet j) := by
  rw [firstKet,zeroBit,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,H_ket,L_ket]
  have e : dropBit (ins (vac : State (Fin m)) i) i = vac := by
    funext t; by_cases ht : t=i <;> simp [dropBit,ins,vac,ht]
  simp only [show ins (vac : State (Fin m)) i i=true by simp [ins],if_true,e,LinearMap.sub_apply,
    LinearMap.smul_apply,LinearMap.sum_apply,C_ket]
  rfl

theorem conn_vac (ch : Chart (Fin m) K) (a d k : K) (i : Fin m) :
    conn ch a d k i (ket vac) = firstKet i := by
  rw [conn,AddMonoidHom.add_apply,dVec_ket,zero_add]
  change amat a d k ch.coord i (ket vac) = _
  rw [amat,sum_options,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply,C_ket]
  simp [pole,zero_vac,diag_vac,firstKet,LinearMap.smul_apply]

theorem conn_first (ch : Chart (Fin m) K) (a d k : K) (i : Fin m) :
    conn ch a d k i (firstKet i) = firstKet i +
      (ch.coord i)⁻¹ • (d • firstKet i + (a • ket vac - k • ∑ j ∈ univ.erase i, firstKet j)) +
      ∑ j ∈ univ.erase i, (ch.coord i-ch.coord j)⁻¹ • (k • (firstKet j-firstKet i)) := by
  rw [conn,AddMonoidHom.add_apply,show dVec (ch.der i) (firstKet i) = 0 from dVec_ket _ _,zero_add]
  change amat a d k ch.coord i (firstKet i) = _
  rw [amat,sum_options,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sum_apply]
  have hC : Cbit i (firstKet (K := K) i) = firstKet i := by
    rw [firstKet,C_ket]; simp [ins]
  simp only [hC,loc,Option.elim_none,Option.elim_some,sub_zero,pole,zero_first,diag_first,
    LinearMap.smul_apply,add_assoc]

theorem cross_sum {V : Type*} [AddCommGroup V] [Module K V] (s : Finset (Fin m))
    (x : V) (y : Fin m → V) (k u : K) (v : Fin m → K) :
    ∑ j ∈ s, (k*(u - v j)) • (x-y j) =
      (k*u) • (s.card • x - ∑ j ∈ s, y j) + ∑ j ∈ s, v j • (k • (y j-x)) := by
  rw [←sum_const,←sum_sub_distrib,smul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [mul_sub,sub_smul,smul_sub,smul_smul]
  rw [mul_comm (v j) k]
  abel

theorem vacuum_gen (ch : Chart (Fin m) K) (a c k : K)
    (hf : ∀ i j, Function.Commute (conn ch a (depar m c k) k i) (conn ch a (depar m c k) k j))
    (i : Fin m) : oper (fun j => conn ch a (depar m c k) k j) (ket vac) (rSys ch.coord a c k i) = 0 := by
  rw [rSys,eval_system _ hf]
  simp only [conn_vac,conn_first]
  rw [cross_sum,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  simp only [depar,smul_add,add_smul,smul_sub,sub_smul,neg_smul,one_smul,
    ← Nat.cast_smul_eq_nsmul K,smul_smul]
  module

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.IntScalars
variable {m : ℕ} {K : Type*} [Field K]

def leading (z : Fin m → K) (i : Fin m) := (∏ j ∈ univ.erase i, (z i-z j))*z i

theorem leading_ne (z : Fin m → K) (hz : ∀ i, z i ≠ 0) (hi : Function.Injective z) (i : Fin m) :
    leading z i ≠ 0 := mul_ne_zero (prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr (hi.ne (ne_of_mem_erase hj).symm)) (hz i)

theorem gen_normal (f : Coefficients m →+* K) (a c : ℂ) (i : Fin m)
    (z : Fin m → K) (hf : ∀ j, f (MvPolynomial.X j)=z j)
    (hi : Function.Injective z) (hz : ∀ j, z j ≠ 0) :
    coeffMap f (gen a c i) = leading z i • rSys z (f (MvPolynomial.C a))
      (f (MvPolynomial.C c)) (f (MvPolynomial.C (1/2 : ℂ))) i := by
  classical
  let s := univ.erase i
  let den := ∏ j ∈ s, (z i-z j)
  let k := f (MvPolynomial.C (1/2 : ℂ))
  let A := f (MvPolynomial.C a)
  let C := f (MvPolynomial.C c)
  have pot : leading z i*(A*(z i)⁻¹) = den*A := by
    unfold leading
    change den*z i*(A*(z i)⁻¹)=_
    field_simp [hz i]
  have drift : leading z i*(1-C*(z i)⁻¹) = -(den*(C-z i)) := by
    change den*z i*(1-C*(z i)⁻¹) = _
    field_simp [hz i]
    ring
  have cross (j : Fin m) (hj : j ∈ s) : leading z i *
      (k*((z i)⁻¹-(z i-z j)⁻¹)) = -(k*((∏ l ∈ s.erase j,(z i-z l))*z j)) := by
    have hn : z i-z j ≠ 0 := sub_ne_zero.mpr (hi.ne (ne_of_mem_erase hj).symm)
    change (∏ l ∈ s,(z i-z l))*z i*_ = _
    rw [←prod_erase_mul s _ hj]
    field_simp [hz i,hn]
    ring
  simp only [gen,map_add,map_sub,map_sum,map_prod,map_mul,coeffMap_smul,uOne,uTwo,unitOp,
    coeffMap_single,map_one,hf]
  change den • (z i • uTwo i + (C-z i) • uOne i - A • unitOp 0) +
    k • (∑ j ∈ s, ((∏ l ∈ s.erase j, (z i-z l))*z j) • (uOne i - uOne j)) =
    leading z i • rSys z A C k i
  simp only [rSys,systemOp,firstOrder,smul_add,smul_sub,smul_sum,smul_smul,pot,drift,neg_smul]
  have es : ∑ j ∈ s, (leading z i * (k*((z i)⁻¹-(z i-z j)⁻¹))) •
      (uOne (K := K) i - uOne j) =
      -(∑ j ∈ s, (k*((∏ l ∈ s.erase j,(z i-z l))*z j)) • (uOne i - uOne j)) := by
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun j hj => by rw [cross j hj,neg_smul]
  change _ = leading z i • uTwo i - (_ + _ + ∑ j ∈ s, _)
  simp only [smul_sub] at es
  rw [es]
  change leading z i • uTwo i + _ - _ + _ = _
  abel

theorem ideal_rescale (d : Fin m → Derivation ℤ K K) (hd : ∀ i j, Function.Commute (d i) (d j))
    (g : Fin m → WOp m K) (u : Fin m → K) (hu : ∀ i, u i ≠ 0) :
    diffIdeal d (fun i => u i • g i) = diffIdeal d g := by
  apply le_antisymm
  · exact ideal_inclusion d hd fun i => Submodule.smul_mem _ _ (gen_mem d g i)
  · apply ideal_inclusion d hd
    intro i
    have e := (diffIdeal d (fun i => u i • g i)).smul_mem (u i)⁻¹ (gen_mem d _ i)
    simpa [inv_smul_smul₀ (hu i)] using e

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.IntScalars
variable {m : ℕ} {K : Type*} [Field K]

def atChart (ch : Chart (Fin m) K) (f : ℂ →+* K) : Coefficients m →+* K :=
  MvPolynomial.eval₂Hom f ch.coord

theorem at_C (ch : Chart (Fin m) K) (f : ℂ →+* K) (c : ℂ) :
    atChart ch f (MvPolynomial.C c) = f c := MvPolynomial.eval₂Hom_C _ _ _
theorem at_X (ch : Chart (Fin m) K) (f : ℂ →+* K) (i : Fin m) :
    atChart ch f (MvPolynomial.X i) = ch.coord i := MvPolynomial.eval₂Hom_X' _ _ _

theorem at_der (ch : Chart (Fin m) K) (f : ℂ →+* K) (h : ∀ i c, ch.der i (f c)=0) (i : Fin m) :
    Function.Semiconj (atChart ch f) (polyD i) (ch.der i) := by
  classical
  intro p
  change atChart ch f (MvPolynomial.pderiv i p) = ch.der i (atChart ch f p)
  induction p using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.pderiv_C,at_C,h]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j ih =>
    by_cases he : i=j
    · subst j; simp [ch.coord_der,Derivation.leibniz,smul_eq_mul,at_X,ih,mul_comm,add_comm]
    · simp [MvPolynomial.pderiv_mul,ch.coord_der,MvPolynomial.pderiv_X,Pi.single_apply,
        Derivation.leibniz,smul_eq_mul,at_X,ih,he,mul_comm,add_comm]

theorem poly_jet_sum {T : Type*} (s : Finset T) (u : T → Coefficients m) (α : Fin m → ℕ) :
    jet differentiate α (∑ j ∈ s,u j) = ∑ j ∈ s,jet differentiate α (u j) := by
  apply exp_ind (fun β => jet differentiate β (∑ j ∈ s,u j) = ∑ j ∈ s,jet differentiate β (u j)) _ _ α
  · simp [jet,jetL_zero]
  · intro β i ih
    have hc (i j : Fin m) : Function.Commute (differentiate i) (differentiate j) := pderivs_commute i j
    simp only [jet_bump _ hc,ih,differentiate,map_sum]

theorem differential_injective (f : Coefficients m →+* K) (d : Fin m → Derivation ℤ K K)
    (h : ∀ i, Function.Semiconj f (polyD i) (d i)) : Function.Injective f := by
  classical
  have hz (p : Coefficients m) (hp : f p=0) : p=0 := by
    by_contra hn
    have ne : p.support.Nonempty := by simpa using hn
    obtain ⟨α,hα,hm⟩ := exists_max_image p.support (fun u => wt (u : Fin m → ℕ)) ne
    have kill : f (jet differentiate α p) = 0 := by
      have e := jetL_intertwines differentiate (fun i => ⇑(d i)) f h (α : Fin m → ℕ) (List.finRange m) p
      exact e.trans (by rw [hp]; exact jet_zero _ (fun i => map_zero (d i)) _)
    have mon (β : Fin m →₀ ℕ) (c : ℂ) : MvPolynomial.monomial β c = wfMon β c := by
      unfold wfMon
      have hβ : Finsupp.equivFunOnFinite.symm (β : Fin m → ℕ) = β := by ext; rfl
      rw [hβ]
    rw [p.as_sum,poly_jet_sum,sum_eq_single_of_mem α hα] at kill
    · rw [mon,jet_mon] at kill
      have e : (fun j => α j-α j) = (0 : Fin m → ℕ) := by ext; simp
      rw [e] at kill
      let c := MvPolynomial.coeff α p * ∏ j, ((α j).factorial : ℂ)
      have ee : wfMon (0 : Fin m → ℕ) (MvPolynomial.coeff α p * ∏ j, ((α j).descFactorial (α j) : ℂ)) =
          MvPolynomial.C c := by
        have e0 : Finsupp.equivFunOnFinite.symm (0 : Fin m → ℕ) = 0 := by ext; rfl
        simp only [wfMon,e0,Nat.descFactorial_self,MvPolynomial.monomial_zero',c]
      rw [ee] at kill
      have hc : c ≠ 0 := mul_ne_zero (MvPolynomial.mem_support_iff.mp hα)
        (Finset.prod_ne_zero_iff.mpr (fun j _ => by exact_mod_cast Nat.factorial_ne_zero (α j)))
      exact hc ((f.comp MvPolynomial.C).injective (kill.trans (map_zero _).symm))
    · intro β hβ eb
      obtain ⟨j,hj⟩ : ∃ j, β j < α j := by
        by_contra! hh
        have lt : ∃ j, α j < β j := by
          by_contra! nn
          exact eb (Finsupp.ext (fun j => Nat.le_antisymm (nn j) (hh j)))
        obtain ⟨j,hj⟩ := lt
        exact (Nat.not_lt_of_ge (hm β hβ)) (sum_lt_sum (fun j _ => hh j) ⟨j,mem_univ _,hj⟩)
      have ep : ∏ j, ((β j).descFactorial (α j) : ℂ) = 0 :=
        prod_eq_zero (mem_univ j) (by simp [Nat.descFactorial_of_lt hj])
      rw [mon,jet_mon,ep,mul_zero,wfMon_zero]
  intro p q eq
  exact sub_eq_zero.mp (hz (p-q) (by rw [map_sub,eq,sub_self]))

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {I A B : Type*} [DecidableEq I] [Fintype I] [CommRing A] [CommRing B]

def vMap (f : A →+* B) : Fib I A →+ Fib I B where
  toFun v s := f (v s)
  map_zero' := by funext s; exact map_zero f
  map_add' v w := by funext s; exact map_add f _ _

theorem vMap_smul (f : A →+* B) (c : A) (v : Fib I A) : vMap f (c • v) = f c • vMap f v := by
  funext s
  exact map_mul f _ _

theorem vMap_site (f : A →+* B) (i : I) (M : BitM A) (N : BitM B)
    (h : ∀ r c, f (M r c) = N r c) (v : Fib I A) : vMap f (oneSite i M v) = oneSite i N (vMap f v) := by
  funext s
  change f (∑ b, M (s i) b * v (Function.update s i b)) =
    ∑ b, N (s i) b * f (v (Function.update s i b))
  simp only [map_sum,map_mul,h]

theorem vMap_C (f : A →+* B) (i : I) (v : Fib I A) : vMap f (Cbit i v) = Cbit i (vMap f v) :=
  vMap_site f i _ _ (fun r _ => by cases r <;> simp [createBit]) v

theorem vMap_zeroBit (f : A →+* B) (a d k : A) (i : I) (v : Fib I A) :
    vMap f (zeroBit a d k i v) = zeroBit (f a) (f d) (f k) i (vMap f v) := by
  have hH (v : Fib I A) : vMap f (Hbit i v) = Hbit i (vMap f v) :=
    vMap_site f i _ _ (fun r c => by cases r <;> cases c <;> simp [occBit]) v
  have hL (v : Fib I A) : vMap f (Lbit i v) = Lbit i (vMap f v) :=
    vMap_site f i _ _ (fun r c => by cases r <;> cases c <;> simp [lowerBit]) v
  simp only [zeroBit,LinearMap.add_apply,LinearMap.smul_apply,Module.End.mul_apply,LinearMap.sub_apply,
    LinearMap.sum_apply,map_add,map_sub,map_sum,vMap_smul,hH,vMap_C,hL]
  congr 2
  exact (vMap_smul f a (Lbit i v)).trans (congrArg _ (hL v))

theorem vMap_diag (f : A →+* B) (k : A) (i j : I) (v : Fib I A) :
    vMap f (diagBit k i j v) = diagBit (f k) i j (vMap f v) := by
  simp only [diagBit,LinearMap.smul_apply,LinearMap.sub_apply,vMap_smul,map_sub]
  rfl

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem half_pairs (w z : I → K) (u : I → I → V) (hu : ∀ i j, u i j = u j i) :
    (∑ i, ∑ j, (w i*(z i-z j)⁻¹) • u i j) =
      (1/2 : K) • ∑ i, ∑ j, ((w i-w j)*(z i-z j)⁻¹) • u i j := by
  let v (i j : I) := (w i*(z i-z j)⁻¹) • u i j
  have hh (i j : I) : v i j + v j i = ((w i-w j)*(z i-z j)⁻¹) • u i j := by
    dsimp only [v]
    rw [hu j i,←neg_sub (z i) (z j),inv_neg,mul_neg,neg_smul,sub_mul,sub_smul]
    abel
  have he : (∑ i, ∑ j, v i j) + (∑ j, ∑ i, v j i) = ∑ i, ∑ j, ((w i-w j)*(z i-z j)⁻¹) • u i j := by
    conv_lhs => rhs; rw [sum_comm]
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [←sum_add_distrib]; exact sum_congr rfl fun j _ => hh i j
  rw [←he,←two_smul K,smul_smul]
  norm_num [v]

theorem weighted_amat (a d k : K) (z w : I → K) (v : Fib I K) :
    (∑ i, w i • amat a d k z i v) =
      (∑ i, w i • Cbit i v) + (∑ i, (w i*(z i)⁻¹) • zeroBit a d k i v) +
        (1/2 : K) • ∑ i, ∑ j, ((w i-w j)*(z i-z j)⁻¹) • diagBit k i j v := by
  have cut (i : I) : ∑ j ∈ univ.erase i, (w i*(z i-z j)⁻¹) • diagBit k i j v =
      ∑ j, (w i*(z i-z j)⁻¹) • diagBit k i j v := by
    simpa using sum_erase_add univ (fun j => (w i*(z i-z j)⁻¹) • diagBit k i j v) (mem_univ i)
  have er (i : I) : (∑ p ∈ univ.erase (some i), (z i-loc z p)⁻¹ • pole a d k i p) =
      (z i)⁻¹ • zeroBit a d k i + ∑ j ∈ univ.erase i, (z i-z j)⁻¹ • diagBit k i j := by
    have he := sum_erase_add univ (fun p => (z i-loc z p)⁻¹ • pole a d k i p) (mem_univ (some i))
    rw [Fintype.sum_option] at he
    apply add_right_cancel (b := (z i-loc z (some i))⁻¹ • pole a d k i (some i))
    rw [he,add_assoc]
    simp only [loc,Option.elim_none,Option.elim_some,sub_zero,pole,sum_erase_add _ _ (mem_univ i)]
  simp only [amat,er,LinearMap.add_apply,smul_add,LinearMap.smul_apply,LinearMap.sum_apply,smul_sum,smul_smul,
    cut,sum_add_distrib]
  rw [half_pairs w z (fun i j => diagBit k i j v) (fun i j => by rw [diag_symmetric k i j])]
  simp only [smul_sum,smul_smul,add_assoc]

end
end X1Muir

namespace X1Muir
noncomputable section
open OMA.S_arxiv_2005_06162 Finset
variable {m : ℕ}

theorem partition_iff (x ξ : Fin m → ℂ) :
    InPartitionConormal x ξ ↔
      ∀ z : ℂ, z ≠ 0 → ∑ i ∈ univ.filter (fun i => x i = z), ξ i = 0 := by
  classical
  constructor
  · rintro ⟨b, h0, he, hs⟩ z hz
    let f := univ.filter (fun i => x i = z)
    change ∑ i ∈ f, ξ i = 0
    rw [← sum_fiberwise_of_maps_to (s := f) (t := univ) (g := b)
      (fun _ _ => mem_univ _) ξ]
    apply sum_eq_zero
    intro t _
    by_cases h : ∃ i, x i = z ∧ b i = t
    · obtain ⟨i, hi, ht⟩ := h
      have hne : t ≠ 0 := fun h => hz (hi.symm.trans (h0 i (ht.trans h)))
      convert hs t hne using 2
      ext j
      simp only [f, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun e => (he j i (e.trans ht.symm)).trans hi
    · have hnone : f.filter (fun i => b i = t) = ∅ := by
        ext i
        simp only [f, mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun hi => h ⟨i, hi⟩
      rw [hnone, sum_empty]
  · intro h
    let rep (z : ℂ) (hz : ∃ i, x i = z) := Classical.choose hz
    let b (i : Fin m) : Fin (m+1) :=
      if x i = 0 then 0 else (rep (x i) ⟨i, rfl⟩).succ
    have hb (i j : Fin m) : b i = b j ↔ x i = x j := by
      by_cases hi : x i = 0 <;> by_cases hj : x j = 0
      · simp [b,hi,hj]
      · simp [b,hi,hj,Ne.symm hj,Ne.symm (Fin.succ_ne_zero _)]
      · simp [b,hi,hj]
      · simp only [b,hi,hj,if_false,Fin.succ_inj]
        constructor
        · intro eq
          have hxi : x (rep (x i) ⟨i,rfl⟩) = x i := Classical.choose_spec (show ∃ t, x t = x i from ⟨i, rfl⟩)
          have hxj : x (rep (x j) ⟨j,rfl⟩) = x j := Classical.choose_spec (show ∃ t, x t = x j from ⟨j, rfl⟩)
          exact hxi.symm.trans ((congrArg x eq).trans hxj)
        · intro eq
          congr 1
    refine ⟨b, ?_, fun i j => (hb i j).mp, ?_⟩
    · intro i
      by_cases hi : x i = 0 <;> simp [b,hi]
    · intro t ht
      by_cases htaken : ∃ i, b i = t
      · obtain ⟨i,hi⟩ := htaken
        have hn : x i ≠ 0 := fun hx => ht (hi.symm.trans (by simp [b,hx]))
        rw [← hi]
        simpa only [hb] using h (x i) hn
      · simp [show ∀ i, b i ≠ t from fun i hi => htaken ⟨i,hi⟩]

theorem conormal_of_weighted (x ξ : Fin m → ℂ)
    (h : ∀ p : Polynomial ℂ, p.eval 0 = 0 → ∑ i, p.eval (x i) * ξ i = 0) :
    InPartitionConormal x ξ := by
  classical
  apply (partition_iff x ξ).mpr
  intro z hz
  let vals := univ.image x
  let p : Polynomial ℂ := Polynomial.X * ∏ w ∈ vals.erase z, (Polynomial.X - Polynomial.C w)
  have pe (v : ℂ) : p.eval v = v * ∏ w ∈ vals.erase z, (v-w) := by simp [p,Polynomial.eval_prod]
  have hp := h p (by simp [pe])
  have pn : p.eval z ≠ 0 := by
    rw [pe]
    exact mul_ne_zero hz (prod_ne_zero_iff.mpr fun w hw => sub_ne_zero.mpr (Ne.symm (ne_of_mem_erase hw)))
  have vanish (i : Fin m) (hi : x i ≠ z) : p.eval (x i) = 0 := by
    rw [pe]
    apply mul_eq_zero_of_right
    exact prod_eq_zero (i := x i) (mem_erase.mpr ⟨hi, mem_image_of_mem x (mem_univ i)⟩) (sub_self (x i))
  have hi : ∑ i ∈ univ.filter (fun i => x i = z), p.eval z * ξ i = 0 := by
    rw [sum_filter]
    convert hp using 1
    apply sum_congr rfl
    intro i _
    by_cases hi : x i = z <;> simp [hi,vanish]
  rw [← mul_sum] at hi
  exact (mul_eq_zero.mp hi).resolve_left pn

theorem admiss_shift {m s : ℕ} (hs : 0 < s) (hsm : s ≤ m) {c : ℂ}
    (hc : Admissible m c) (n : ℕ) : c - (m-s : ℕ)/2 + n ≠ 0 := by
  intro e
  by_cases hm : m = 1
  · subst m
    have es : s = 1 := by omega
    subst s
    apply (show ∀ n : ℕ, c ≠ -(n : ℂ) by simpa [Admissible] using hc) n
    norm_num at e
    linear_combination e
  · simp [Admissible, hm] at hc
    let k : ℤ := (m-s : ℕ) - 2*(n : ℤ)
    apply hc k (by dsimp [k]; omega)
    dsimp [k]
    push_cast
    push_cast at e
    linear_combination e

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.IntScalars
variable {m : ℕ}

theorem finite_recurrence {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [IsNoetherian R V] (v : ℕ → V) :
    ∃ n, ∃ c : Fin n → R, v n = ∑ i, c i • v i := by
  let u (n : ℕ) := Submodule.span R (Set.range (fun i : Fin n => v i))
  have mono : Monotone u := by
    intro a b hab
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.castLE hab,rfl⟩
  obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R V)
    (⟨u,mono⟩ : ℕ →o Submodule R V)
  have hv : v n ∈ u (n+1) := Submodule.subset_span ⟨⟨n,Nat.lt_succ_self _⟩,rfl⟩
  have he : u n = u (n+1) := hn (n+1) (Nat.le_succ _)
  rw [←he] at hv
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hv
  exact ⟨n,c,hc.symm⟩

def piece (n : ℕ) (x ξ : Fin m → ℂ) : Operator m →+ ℂ :=
  Finsupp.liftAddHom fun α => if wt α=n then
    (AddMonoidHom.mulRight (phase ξ α)).comp (MvPolynomial.eval x).toAddMonoidHom else 0

theorem piece_apply (n : ℕ) (x ξ : Fin m → ℂ) (P : Operator m) :
    piece n x ξ P = ∑ α ∈ P.support, if wt α=n then MvPolynomial.eval x (P α)*phase ξ α else 0 := by
  classical
  change (∑ α ∈ P.support, _) = _
  apply sum_congr rfl
  intro α _
  by_cases he : wt α=n <;> simp [piece,he,AddMonoidHom.mulRight_apply]

theorem piece_single (n : ℕ) (x ξ : Fin m → ℂ) (α : Fin m → ℕ) (c : Coefficients m) :
    piece n x ξ (Finsupp.single α c) = if wt α=n then MvPolynomial.eval x c * phase ξ α else 0 := by
  by_cases h : wt α=n <;> simp [piece,h]

theorem piece_smul (n : ℕ) (x ξ : Fin m → ℂ) (c : Coefficients m) (P : Operator m) :
    piece n x ξ (c • P) = MvPolynomial.eval x c * piece n x ξ P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp [smul_add,hp,hq,mul_add]
  | single α f =>
    rw [Finsupp.smul_single,piece_single,piece_single]
    by_cases h : wt α=n <;> simp [h,smul_eq_mul,mul_assoc]

theorem piece_symbol (P : Operator m) (x ξ : Fin m → ℂ) :
    piece (order P) x ξ P = symbolValue P x ξ := by
  classical
  simp only [piece_apply,symbolValue,sum_filter,wt,phase]
  apply sum_congr rfl
  intro α _
  by_cases h : (∑ i, α i) = order P <;> simp [h]

theorem piece_high (n d : ℕ) (h : d < n) (x ξ : Fin m → ℂ) (P : Operator m) (hp : P ∈ stage d) :
    piece n x ξ P = 0 := by
  rw [piece_apply]
  apply sum_eq_zero
  intro α hα
  exact if_neg (ne_of_lt (lt_of_le_of_lt (hp hα) h))

theorem piece_vanish (x ξ : Fin m → ℂ) (a c : ℂ)
    (hx : ∀ P : Operator m, InWeylClosure a c P → symbolValue P x ξ=0)
    (n : ℕ) (P : Operator m) (hp : P ∈ stage n) (hc : InWeylClosure a c P) :
    piece n x ξ P=0 := by
  have ho : order P ≤ n := Finset.sup_le fun α hα => hp hα
  rcases ho.lt_or_eq with hl | he
  · exact piece_high _ _ hl x ξ P (fun α hα => Finset.le_sup (f := wt) hα)
  · rw [←he,piece_symbol,hx P hc]

theorem piece_D (n : ℕ) (x ξ : Fin m → ℂ) (P : Operator m) (hp : P ∈ stage n) (i : Fin m) :
    piece (n+1) x ξ (opD polyD i P) = piece n x ξ P * ξ i := by
  classical
  unfold opD
  rw [map_finsuppSum,piece_apply,Finset.sum_mul]
  apply sum_congr rfl
  intro α hα
  change piece (n+1) x ξ (Finsupp.single α _ + Finsupp.single (bump α i) _) = _
  have hw : wt α ≤ n := hp hα
  by_cases h : wt α = n <;>
    simp [map_add,piece_single,h,wt_bump,phase_bump,show wt α ≠ n+1 by omega,mul_assoc]

def logOp (w : Fin m → Coefficients m) (P : Operator m) := ∑ i, w i • opD polyD i P
def powers (w : Fin m → Coefficients m) (n : ℕ) : Operator m := (logOp w)^[n] (unitOp 0)

theorem powers_succ (w : Fin m → Coefficients m) (n : ℕ) : powers w (n+1) = logOp w (powers w n) :=
  Function.iterate_succ_apply' _ _ _

theorem power_stage (w : Fin m → Coefficients m) (n : ℕ) : powers w n ∈ stage n := by
  induction n with
  | zero =>
    exact Finsupp.single_mem_supported _ _ wt_zero.le
  | succ n ih =>
    rw [powers_succ]
    unfold logOp
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (opD_stage _ i ih)

theorem power_piece (w : Fin m → Coefficients m) (n : ℕ) (x ξ : Fin m → ℂ) :
    piece n x ξ (powers w n) = (∑ i, MvPolynomial.eval x (w i)*ξ i)^n := by
  induction n with
  | zero => simp [powers,unitOp,piece_single,wt_zero,phase]
  | succ n ih =>
    rw [powers_succ]
    rw [logOp,map_sum,pow_succ,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [piece_smul,piece_D _ _ _ _ (power_stage w n),ih]
    ring

theorem log_constraint (x ξ : Fin m → ℂ) (a c : ℂ)
    (hx : ∀ P : Operator m, InWeylClosure a c P → symbolValue P x ξ=0)
    (w : Fin m → Coefficients m) (n : ℕ) (b : Fin n → Coefficients m)
    (hc : InWeylClosure a c (powers w n - ∑ i : Fin n, b i • powers w i)) :
    ∑ i, MvPolynomial.eval x (w i)*ξ i = 0 := by
  have hStage : powers w n - ∑ i : Fin n, b i • powers w i ∈ stage n :=
    Submodule.sub_mem _ (power_stage _ _) (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (show powers w i ∈ stage n from fun α hα => (show wt α ≤ i from power_stage w i hα).trans i.isLt.le))
  have e := piece_vanish x ξ a c hx n _ hStage hc
  rw [map_sub,map_sum,power_piece] at e
  have hzero : ∀ i : Fin n, piece n x ξ (b i • powers w i) = 0 := fun i => by
    rw [piece_smul,piece_high _ _ i.isLt _ _ _ (power_stage w i),mul_zero]
  simp only [hzero,sum_const_zero,sub_zero] at e
  exact Classical.byContradiction fun h => pow_ne_zero n h e

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.IntScalars
variable {m : ℕ}

def rootChart (m : ℕ) : Chart (Fin m) (RF m) where
  der := rationalD
  comm := rationalD_commute
  coord i := inc m (MvPolynomial.X i)
  coord_inj := (IsFractionRing.injective (Coefficients m) (RF m)).comp MvPolynomial.X_injective
  coord_ne i := fun h => MvPolynomial.X_ne_zero i ((IsFractionRing.injective (Coefficients m) (RF m))
    (h.trans (map_zero _).symm))
  coord_der i j := by
    rw [←inc_partial i (MvPolynomial.X j)]
    change inc m (MvPolynomial.pderiv i (MvPolynomial.X j)) = _
    by_cases h : i=j
    · subst j; simp
    · simp [MvPolynomial.pderiv_X,Pi.single_apply,h,Ne.symm h]

def cap (m : ℕ) (c : ℂ) : RF m := inc m (MvPolynomial.C c)
theorem cap_const (c : ℂ) (i : Fin m) : (rootChart m).der i (cap m c)=0 := by
  change rationalD i (inc m (MvPolynomial.C c))=0
  rw [←inc_partial i]
  change inc m (MvPolynomial.pderiv i (MvPolynomial.C c))=0
  rw [MvPolynomial.pderiv_C,map_zero]

def rootConn (a c : ℂ) (i : Fin m) :=
  conn (rootChart m) (cap m a) (depar m (cap m c) (cap m (1/2))) (cap m (1/2)) i

theorem rootFlat (a c : ℂ) (i j : Fin m) : Function.Commute (rootConn a c i) (rootConn a c j) := by
  apply conn_flat _ (cap_const a) _ (cap_const (1/2))
  intro t
  simp [depar,Derivation.leibniz,cap_const]

theorem root_model (a c : ℂ) (P : Operator m) :
    InWeylClosure a c P ↔ oper (fun i => rootConn a c i) (ket vac) (coeffMap (inc m) P) = 0 := by
  let ch := rootChart m
  let A := cap m a
  let C := cap m c
  let k := cap m (1/2)
  let G := rSys ch.coord A C k
  have he : rgen (m := m) a c = fun i => leading ch.coord i • G i :=
    funext fun i => gen_normal (inc m) a c i ch.coord (fun _ => rfl) ch.coord_inj ch.coord_ne
  rw [closure_rational,he,ideal_rescale _ rationalD_commute _ _ (leading_ne _ ch.coord_ne ch.coord_inj)]
  have h := square_kernel rationalD rationalD_commute G (system_monic _ _ _ _) (oper (fun i => rootConn a c i) (ket vac))
    (ideal_ann rationalD (rootConn a c) (rootFlat a c) (conn_scalar ch A _ k) G (ket vac)
      (vacuum_gen ch A C k (rootFlat a c))) (square_independent ch A _ k (rootFlat a c))
  rw [h]
  rfl

theorem vLog_lift {I R K : Type*} [DecidableEq I] [Fintype I] [CommRing R] [Field K] [CharZero K]
    (ch : Chart I K) (f : R →+* K) (d : I → Derivation ℤ R R) (dh : ∀ i, Function.Semiconj f (d i) (ch.der i))
    (a s k b : R) (hb : f b=1/2) (w u : I → R) (t : I → I → R)
    (hu : ∀ i, f (w i)*(ch.coord i)⁻¹=f (u i))
    (ht : ∀ i j, (f (w i)-f (w j))*(ch.coord i-ch.coord j)⁻¹=f (t i j)) (v : Fib I R) :
    ∃ q : Fib I R, (∑ i, f (w i) • conn ch (f a) (f s) (f k) i (vMap f v)) = vMap f q := by
  let l := (∑ i, w i • dVec (d i) v) + (∑ i, w i • Cbit i v) + (∑ i, u i • zeroBit a s k i v) +
    b • ∑ i, ∑ j, t i j • diagBit k i j v
  refine ⟨l,?_⟩
  have dv (i : I) : dVec (ch.der i) (vMap f v) = vMap f (dVec (d i) v) :=
    funext fun x => (dh i (v x)).symm
  simp only [l,conn,AddMonoidHom.add_apply,LinearMap.toAddMonoidHom_coe,smul_add,sum_add_distrib,
    weighted_amat,hu,ht,map_add,map_sum,vMap_smul,vMap_C,vMap_zeroBit,vMap_diag,dv,hb,add_assoc]

def atVar (p : Polynomial ℂ) (i : Fin m) : Coefficients m :=
  (p.map MvPolynomial.C).eval (MvPolynomial.X i)

theorem atVar_val (p : Polynomial ℂ) (x : Fin m → ℂ) (i : Fin m) :
    MvPolynomial.eval x (atVar p i) = p.eval (x i) := by
  have he : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℂ := by ext a; simp
  simp [atVar,Polynomial.eval_map,Polynomial.hom_eval₂,he,Polynomial.eval₂_id]

theorem root_weights (p : Polynomial ℂ) (hp : p.eval 0=0) (v : Fib (Fin m) (Coefficients m)) (a c : ℂ) :
    ∃ q : Fib (Fin m) (Coefficients m), (∑ i, inc m (atVar p i) • rootConn a c i (vMap (inc m) v)) =
      vMap (inc m) q := by
  let z : Fin m → Coefficients m := MvPolynomial.X
  have h0 : (p.map (MvPolynomial.C : ℂ →+* Coefficients m)).eval 0 = 0 := by
    rw [Polynomial.eval_zero_map,hp,map_zero]
  have div1 (i : Fin m) : z i ∣ atVar p i := by
    simpa only [sub_zero,h0,atVar,z] using Polynomial.sub_dvd_eval_sub (z i) 0 (p.map MvPolynomial.C)
  choose u hu using div1
  have div2 (i j : Fin m) : z i-z j ∣ atVar p i-atVar p j :=
    Polynomial.sub_dvd_eval_sub _ _ _
  choose t ht using div2
  let t' (i j : Fin m) := if i=j then 0 else t i j
  have hU (i : Fin m) : inc m (atVar p i)*((rootChart m).coord i)⁻¹=inc m (u i) := by
    rw [hu,map_mul]
    change (inc m (z i)*inc m (u i))*(inc m (z i))⁻¹=_
    have hn : inc m (z i) ≠ 0 := (rootChart m).coord_ne i
    field_simp [hn]
  have hT (i j : Fin m) : (inc m (atVar p i)-inc m (atVar p j))*
      ((rootChart m).coord i-(rootChart m).coord j)⁻¹=inc m (t' i j) := by
    by_cases e : i=j
    · subst j; simp [t']
    · rw [←map_sub,ht,map_mul,map_sub]
      change (inc m (z i)-inc m (z j))*inc m (t i j)*(inc m (z i)-inc m (z j))⁻¹ = _
      have nz : inc m (z i)-inc m (z j) ≠ 0 := sub_ne_zero.mpr ((rootChart m).coord_inj.ne e)
      simp [t',e]
      field_simp
  have hpar : inc m (depar m (MvPolynomial.C c) (MvPolynomial.C (1/2:ℂ))) =
      depar m (cap m c) (cap m (1/2)) := by simp [depar,cap]
  have hh := vLog_lift (rootChart m) (inc m) polyD inc_partial (MvPolynomial.C a)
    (depar m (MvPolynomial.C c) (MvPolynomial.C (1/2:ℂ))) (MvPolynomial.C (1/2:ℂ))
    (MvPolynomial.C (1/2:ℂ)) (by
      change ((inc m).comp MvPolynomial.C) (1/2 : ℂ) = 1/2
      rw [map_div₀,map_one,map_ofNat]) (atVar p) u t' hU hT v
  simpa only [rootConn,cap,hpar] using hh

theorem upper_inclusion (x ξ : Fin m → ℂ) (a c : ℂ)
    (hx : ∀ P : Operator m, InWeylClosure a c P → symbolValue P x ξ=0) : InPartitionConormal x ξ := by
  apply conormal_of_weighted
  intro p hp
  let w : Fin m → Coefficients m := atVar p
  let act := oper (K := RF m) (fun i : Fin m => rootConn a c i) (ket vac)
  have h (n : ℕ) : ∃ v : Fib (Fin m) (Coefficients m), act (coeffMap (inc m) (powers w n)) = vMap (inc m) v := by
    induction n with
    | zero =>
      refine ⟨fun s => if s=vac then 1 else 0,?_⟩
      simp only [powers,Function.iterate_zero_apply,unitOp,coeffMap_single,map_one,act,oper,Finsupp.linearCombination_single,
        one_smul,jet,jetL_zero]
      funext s
      by_cases hs : s=vac <;> simp [ket,vMap,hs]
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      obtain ⟨q,hq⟩ := root_weights p hp v a c
      refine ⟨q,?_⟩
      rw [powers_succ,logOp,map_sum,map_sum]
      rw [←hq]
      apply sum_congr rfl
      intro i _
      rw [coeffMap_smul,map_smul,coeffMap_opD _ _ _ inc_partial]
      simp only [act] at hv ⊢
      rw [oper_derivative rationalD (rootConn a c) (rootFlat a c) (conn_scalar _ _ _ _),hv]
  choose v hv using h
  obtain ⟨n,b,rel⟩ := finite_recurrence (R := Coefficients m) v
  have hc : InWeylClosure a c (powers w n - ∑ i : Fin n, b i • powers w i) := by
    rw [root_model]
    change act (coeffMap (inc m) _) = 0
    simp only [map_sub,map_sum,coeffMap_smul,map_smul,hv]
    rw [rel,map_sum]
    simp only [vMap_smul,sub_self]
  simpa only [w,atVar_val] using log_constraint x ξ a c hx w n b hc

end
end X1Muir

namespace X1Muir
noncomputable section
def chartOfDer {I K : Type*} [DecidableEq I] [Field K] (d : I → Derivation ℤ K K)
    (hc : ∀ i j, Function.Commute (d i) (d j)) (z : I → K)
    (hz : ∀ i j, d i (z j) = if i=j then 1 else 0) : Chart I K where
  der := d
  comm := hc
  coord := z
  coord_inj := by
    intro i j e
    by_contra h
    have hh := congrArg (d i) e
    simp only [hz,ite_true,if_neg h,one_ne_zero] at hh
  coord_ne i := by
    intro e
    have hh := congrArg (d i) e
    simp only [hz,ite_true,map_zero,one_ne_zero] at hh
  coord_der := hz


end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.IntScalars
variable {m : ℕ} {K L : Type*} [CommRing K] [CommRing L]

def scaleOp (f : K →+* L) (s : L) : WOp m K →+ WOp m L :=
  Finsupp.liftAddHom fun α => (Finsupp.singleAddHom α).comp
    ((AddMonoidHom.mulRight (s^wt α)).comp f.toAddMonoidHom)

theorem scale_single (f : K →+* L) (s : L) (α : Fin m → ℕ) (c : K) :
    scaleOp f s (Finsupp.single α c) = Finsupp.single α (f c*s^wt α) := by
  simp [scaleOp]

theorem scale_smul (f : K →+* L) (s : L) (c : K) (P : WOp m K) :
    scaleOp f s (c • P) = f c • scaleOp f s P := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [smul_add,map_add,hp,hq]
  | single α b =>
    rw [Finsupp.smul_single,scale_single,scale_single,Finsupp.smul_single]
    simp [smul_eq_mul,mul_assoc]

theorem scale_D (f : K →+* L) (s : L)
    (d : Fin m → Derivation ℤ K K) (e : Fin m → Derivation ℤ L L)
    (h : ∀ i c, s*e i (f c)=f (d i c)) (hs : ∀ i, e i s=0) (i : Fin m) (P : WOp m K) :
    scaleOp f s (opD d i P) = s • opD e i (scaleOp f s P) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [opD_zero]
  | add p q hp hq => simp only [opD_add,map_add,hp,hq,smul_add]
  | single α c =>
    simp only [opD_single,map_add,scale_single,smul_add,Finsupp.smul_single,smul_eq_mul,wt_bump,pow_succ]
    congr 1
    · rw [Derivation.leibniz,Derivation.leibniz_pow,hs,smul_zero,nsmul_zero]
      simp only [smul_zero,zero_add]
      rw [←h i c]
      simp [smul_eq_mul,mul_assoc,mul_left_comm,mul_comm]
    · congr 1
      ring

theorem scale_jet (f : K →+* L) (s : L)
    (d : Fin m → Derivation ℤ K K) (e : Fin m → Derivation ℤ L L)
    (hd : ∀ i j, Function.Commute (d i) (d j)) (he : ∀ i j, Function.Commute (e i) (e j))
    (h : ∀ i c, s*e i (f c)=f (d i c)) (hs : ∀ i, e i s=0) (P : WOp m K) (α : Fin m → ℕ) :
    scaleOp f s (jet (opD d) α P) = s^wt α • jet (opD e) α (scaleOp f s P) := by
  apply exp_ind (fun β => scaleOp f s (jet (opD d) β P) = s^wt β • jet (opD e) β (scaleOp f s P)) _ _ α
  · simp [wt_zero,jet,jetL_zero]
  · intro β i ih
    rw [jet_bump _ (opD_commutes d hd),jet_bump _ (opD_commutes e he),
      scale_D _ _ _ _ h hs,ih,opD_leibniz,Derivation.leibniz_pow,hs,smul_zero,nsmul_zero,
      zero_smul,zero_add,smul_smul,wt_bump,pow_succ,mul_comm s]

theorem scale_comp (f : K →+* L) (s : L)
    (d : Fin m → Derivation ℤ K K) (e : Fin m → Derivation ℤ L L)
    (hd : ∀ i j, Function.Commute (d i) (d j)) (he : ∀ i j, Function.Commute (e i) (e j))
    (h : ∀ i c, s*e i (f c)=f (d i c)) (hs : ∀ i, e i s=0) (P Q : WOp m K) :
    scaleOp f s (opComp d P Q) = opComp e (scaleOp f s P) (scaleOp f s Q) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [opComp]
  | add p q hp hq => simpa only [opComp,map_add] using congrArg₂ (·+·) hp hq
  | single α c =>
    simp only [opComp,oper,scale_single,Finsupp.linearCombination_single,scale_smul,
      scale_jet f s d e hd he h hs,smul_smul]

theorem scale_ideal (f : K →+* L) (s : L)
    (d : Fin m → Derivation ℤ K K) (e : Fin m → Derivation ℤ L L)
    (hd : ∀ i j, Function.Commute (d i) (d j)) (he : ∀ i j, Function.Commute (e i) (e j))
    (h : ∀ i c, s*e i (f c)=f (d i c)) (hs : ∀ i, e i s=0)
    (g : Fin m → WOp m K) {P : WOp m K} (hp : P ∈ diffIdeal d g) :
    scaleOp f s P ∈ diffIdeal e (fun i => scaleOp f s (g i)) := by
  rw [diffIdeal_range] at hp ⊢
  obtain ⟨Q,rfl⟩ := hp
  refine ⟨fun i => scaleOp f s (Q i),?_⟩
  simp only [compMap_apply,map_sum,scale_comp f s d e hd he h hs]

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
open scoped X1Muir.IntScalars
variable {K : Type*} [Field K]
open scoped X1Muir.ClassicalProps

def timeD (d : Derivation ℤ K K) : Derivation ℤ (PowerSeries K) (PowerSeries K) where
  toFun f := PowerSeries.mk fun n => d (PowerSeries.coeff n f)
  map_add' f g := by ext n; simp
  map_smul' r f := by
    ext n
    simp only [PowerSeries.coeff_mk,map_zsmul,RingHom.id_apply]
  map_one_eq_zero' := by
    ext n
    by_cases h : n=0 <;> simp [PowerSeries.coeff_one,h,Derivation.map_one_eq_zero]
  leibniz' f g := by
    change PowerSeries.mk (fun n => d (PowerSeries.coeff n (f*g))) =
      f * PowerSeries.mk (fun n => d (PowerSeries.coeff n g)) +
      g * PowerSeries.mk (fun n => d (PowerSeries.coeff n f))
    rw [mul_comm g (PowerSeries.mk _)]
    ext n
    simp only [PowerSeries.coeff_mk,PowerSeries.coeff_mul,map_sum,Derivation.leibniz,smul_eq_mul,
      map_add,sum_add_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _


theorem timeD_coeff (d : Derivation ℤ K K) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (timeD d f) = d (PowerSeries.coeff n f) := by
  exact PowerSeries.coeff_mk n (fun j => d (PowerSeries.coeff j f))

theorem timeD_comm {d e : Derivation ℤ K K} (h : Function.Commute d e) :
    Function.Commute (timeD d) (timeD e) := by
  intro f
  apply PowerSeries.ext
  intro n
  simp only [timeD_coeff,h _]

theorem timeD_C (d : Derivation ℤ K K) (c : K) :
    timeD d (PowerSeries.C c) = PowerSeries.C (d c) := by
  apply PowerSeries.ext
  intro n
  by_cases h : n=0 <;> simp [timeD_coeff,PowerSeries.coeff_C,h]

theorem timeD_X (d : Derivation ℤ K K) : timeD d PowerSeries.X = 0 := by
  apply PowerSeries.ext
  intro n
  by_cases h : n=1 <;> simp [timeD_coeff,PowerSeries.coeff_X,h,Derivation.map_one_eq_zero]

theorem timeD_at0 (d : Derivation ℤ K K) (f : PowerSeries K) :
    PowerSeries.constantCoeff (timeD d f) = d (PowerSeries.constantCoeff f) := by
  simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using timeD_coeff d f 0

def line (b y : K) : PowerSeries K := PowerSeries.C b + PowerSeries.X * PowerSeries.C y
def poleLift (b y : K) : PowerSeries K :=
  if b=0 then PowerSeries.C y⁻¹ else PowerSeries.X * (line b y)⁻¹

theorem const_line (b y : K) : PowerSeries.constantCoeff (line b y) = b := by simp [line]
theorem const_poleLift (b y : K) : PowerSeries.constantCoeff (poleLift b y) =
    if b=0 then y⁻¹ else 0 := by by_cases h : b=0 <;> simp [poleLift,h]

theorem poleLift_mul (b y : K) (h : y ≠ 0) : poleLift b y * line b y = PowerSeries.X := by
  by_cases hb : b=0
  · subst b
    simp only [poleLift,if_true,line,map_zero,zero_add]
    rw [mul_left_comm,←map_mul,inv_mul_cancel₀ h,map_one,mul_one]
  · simp only [poleLift,if_neg hb,mul_assoc]
    rw [PowerSeries.inv_mul_cancel (line b y) (by simpa [const_line] using hb),mul_one]

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.IntScalars
variable {m : ℕ} {K R : Type*} [Field K] [CommRing R]

theorem scale_at (f : R →+* K) (s : K) (P : WOp m R) (α : Fin m → ℕ) :
    scaleOp f s P α = f (P α) * s ^ wt α := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,Finsupp.add_apply,hp,hq,add_mul]
  | single β c =>
    rw [scale_single]
    by_cases e : β=α <;> simp [Finsupp.single_apply,e]

theorem scale_sq (f : R →+* K) (s : K) {P : WOp m R} (hp : P ∈ squares) :
    scaleOp f s P ∈ squares := by
  intro α hα
  apply hp
  contrapose! hα
  simp [Finsupp.mem_support_iff,scale_at,Finsupp.notMem_support_iff.mp hα]

theorem chart_ideal (ch : Chart (Fin m) K) (f : ℂ →+* K)
    (hc : ∀ i c, ch.der i (f c)=0) (a c : ℂ) (P : Operator m) (hP : InWeylClosure a c P) :
    coeffMap (atChart ch f) P ∈ diffIdeal ch.der (rSys ch.coord (f a) (f c) (f (1/2))) := by
  let v := atChart ch f
  let G := rSys ch.coord (f a) (f c) (f (1/2))
  obtain ⟨h,Q,hn,eq⟩ := (closure_eq a c P).mp hP
  have nz : v h ≠ 0 := fun e => hn ((differential_injective v ch.der (at_der ch f hc))
    (e.trans (map_zero _).symm))
  have ge (i : Fin m) : coeffMap v (gen a c i)=leading ch.coord i • G i := by
    simpa only [v,G,at_C] using gen_normal v a c i ch.coord (at_X ch f) ch.coord_inj ch.coord_ne
  have hm : v h • coeffMap v P ∈ diffIdeal ch.der (fun i => leading ch.coord i • G i) := by
    rw [diffIdeal_range]
    refine ⟨fun i => coeffMap v (Q i),?_⟩
    have e := congrArg (coeffMap v) eq
    have ec (i : Fin m) : coeffMap v (opComp polyD (Q i) (gen a c i)) =
        opComp ch.der (coeffMap v (Q i)) (leading ch.coord i • G i) := by
      rw [coeffMap_comp v polyD ch.der (at_der ch f hc),ge]
    simpa only [coeffMap_smul,map_sum,ec,compMap_apply] using e.symm
  rw [ideal_rescale _ ch.comm _ _ (leading_ne _ ch.coord_ne ch.coord_inj)] at hm
  change coeffMap v P ∈ diffIdeal ch.der G
  simpa only [inv_smul_smul₀ nz] using (diffIdeal ch.der G).smul_mem (v h)⁻¹ hm

theorem chart_indep (ch : Chart (Fin m) K) (f : ℂ →+* K)
    (hc : ∀ i c, ch.der i (f c)=0) (a c : ℂ) (P : WOp m K) (hs : P ∈ squares)
    (hp : P ∈ diffIdeal ch.der (rSys ch.coord (f a) (f c) (f (1/2)))) : P=0 := by
  let D := conn ch (f a) (depar m (f c) (f (1/2))) (f (1/2))
  have hf (i j : Fin m) : Function.Commute (D i) (D j) := by
    apply conn_flat _ (fun i => hc i a) _ (fun i => hc i (1/2))
    intro t
    rw [depar,map_add,map_neg,Derivation.leibniz,hc,hc]
    simp
  have hm := ideal_ann ch.der D hf (conn_scalar ch _ _ _) _ (ket vac)
    (vacuum_gen ch (f a) (f c) (f (1/2)) hf) hp
  exact square_independent ch _ _ _ hf P hs hm

theorem scale_descend (f : R →+* K) (hf : Function.Injective f) (u : K) (hu : u ≠ 0)
    (d : Fin m → Derivation ℤ R R) (hd : ∀ i j, Function.Commute (d i) (d j))
    (ch : Chart (Fin m) K) (g : Fin m → WOp m R) (g' : Fin m → WOp m K)
    (h : ∀ i r, u*ch.der i (f r)=f (d i r)) (hconst : ∀ i, ch.der i u=0)
    (hg : ∀ i, scaleOp f u (g i) ∈ diffIdeal ch.der g')
    (mon : ∀ i, ∃ p ∈ stage 1, unitOp (two i)-p ∈ diffIdeal d g)
    (hi : ∀ q ∈ squares, q ∈ diffIdeal ch.der g' → q=0) (P : WOp m R)
    (hp : scaleOp f u P ∈ diffIdeal ch.der g') : P ∈ diffIdeal d g := by
  have hs : P ∈ diffIdeal d g ⊔ squares := square_reduction d hd g mon ▸ Submodule.mem_top
  obtain ⟨v,hv,q,hq,rfl⟩ := Submodule.mem_sup.mp hs
  have hv' := (ideal_inclusion ch.der ch.comm hg) (scale_ideal f u d ch.der hd ch.comm h hconst g hv)
  rw [map_add] at hp
  have he := hi _ (scale_sq f u hq) (by simpa using Submodule.sub_mem _ hp hv')
  have z : q=0 := by
    apply Finsupp.ext
    intro α
    have e := congrArg (fun Q : WOp m K => Q α) he
    change scaleOp f u q α=0 at e
    rw [scale_at] at e
    exact hf (((mul_eq_zero.mp e).resolve_right (pow_ne_zero _ hu)).trans (map_zero f).symm)
  simpa [z] using hv

def homogen (v : Coefficients m →+* R) (u : R) (N : ℕ) : Operator m →+ WOp m R :=
  Finsupp.liftAddHom fun α => (Finsupp.singleAddHom α).comp
    ((AddMonoidHom.mulRight (u^(N-wt α))).comp v.toAddMonoidHom)

theorem homogen_at (v : Coefficients m →+* R) (u : R) (N : ℕ) (P : Operator m) (α : Fin m → ℕ) :
    homogen v u N P α = v (P α) * u ^ (N-wt α) := by
  induction P using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,Finsupp.add_apply,hp,hq,add_mul]
  | single β c => by_cases e : β=α <;> simp [homogen,e,Finsupp.single_apply]

theorem homogen_scale (f : R →+* K) (v : Coefficients m →+* R) (u : R) (P : Operator m) :
    scaleOp f (f u) (homogen v u (order P) P) = (f u)^(order P) • coeffMap (f.comp v) P := by
  ext α
  by_cases hz : P α=0
  · simp [scale_at,homogen_at,hz,coeffMap,Finsupp.smul_apply]
  · have le : wt α ≤ order P := Finset.le_sup (f := wt) (Finsupp.mem_support_iff.mpr hz)
    simp only [scale_at,homogen_at,map_mul,map_pow,mul_assoc,←pow_add,Nat.sub_add_cancel le,
      Finsupp.smul_apply,smul_eq_mul,coeffMap,RingHom.comp_apply]
    apply mul_comm

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.IntScalars
variable {m : ℕ} {K : Type*} [Field K]

abbrev TF (K : Type*) [Field K] := FractionRing (PowerSeries K)
def ti (K : Type*) [Field K] := algebraMap (PowerSeries K) (TF K)
def clockT (K : Type*) [Field K] : TF K := ti K PowerSeries.X
theorem clock_ne : clockT K ≠ 0 := fun h => PowerSeries.X_ne_zero
  ((IsFractionRing.injective (PowerSeries K) (TF K)) (h.trans (map_zero _).symm))
def extTime (d : Derivation ℤ K K) : Derivation ℤ (TF K) (TF K) :=
  extendD (TF K) (timeD d)
def unscaleD (d : Derivation ℤ K K) : Derivation ℤ (TF K) (TF K) :=
  (clockT K)⁻¹ • extTime d

theorem extT_time (d : Derivation ℤ K K) : extTime d (clockT K)=0 := by
  change extendD _ _ (algebraMap _ _ (PowerSeries.X : PowerSeries K))=0
  rw [extendD_map,timeD_X,map_zero]
theorem unscale_time (d : Derivation ℤ K K) : unscaleD d (clockT K)=0 := by
  simp [unscaleD,Derivation.smul_apply,extT_time]
theorem unscale_comm {d e : Derivation ℤ K K} (h : Function.Commute d e) :
    Function.Commute (unscaleD d) (unscaleD e) := by
  have he : Function.Commute (extTime d) (extTime e) := extendD_commutes _ _ _ (timeD_comm h)
  intro q
  simp only [unscaleD,Derivation.smul_apply,smul_eq_mul,Derivation.leibniz,Derivation.leibniz_inv,
    extT_time,smul_zero,neg_zero,mul_zero,add_zero,he q]

theorem unscale_ti (d : Derivation ℤ K K) (r : PowerSeries K) :
    clockT K * unscaleD d (ti K r)=ti K (timeD d r) := by
  change clockT K * ((clockT K)⁻¹ * extendD (TF K) (timeD d) (algebraMap _ _ r))=_
  rw [extendD_map,←mul_assoc,mul_inv_cancel₀ clock_ne,one_mul]
  rfl

def based (f : ℂ →+* K) : ℂ →+* TF K := (ti K).comp (PowerSeries.C.comp f)
def lineVal (f : ℂ →+* K) (x : Fin m → ℂ) (y : Fin m → K) : Coefficients m →+* PowerSeries K :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp f) (fun i => line (f (x i)) (y i))

def moving (ch : Chart (Fin m) K) (f : ℂ →+* K) (hf : ∀ i c, ch.der i (f c)=0)
    (x : Fin m → ℂ) : Chart (Fin m) (TF K) :=
  chartOfDer (fun i => unscaleD (ch.der i)) (fun i j => unscale_comm (ch.comm i j))
    (fun j => ti K (line (f (x j)) (ch.coord j))) (fun i j => by
      apply mul_left_cancel₀ (clock_ne (K := K))
      rw [unscale_ti,line,map_add,Derivation.leibniz,timeD_C,timeD_C,timeD_X,hf,ch.coord_der]
      by_cases h : i=j <;> simp [h,smul_eq_mul,clockT])

theorem moving_const (ch : Chart (Fin m) K) (f : ℂ →+* K) (hf : ∀ i c, ch.der i (f c)=0)
    (x : Fin m → ℂ) (i : Fin m) (c : ℂ) : (moving ch f hf x).der i (based f c)=0 := by
  apply mul_left_cancel₀ (clock_ne (K := K))
  change clockT K * unscaleD _ (ti K (PowerSeries.C (f c))) = _
  rw [unscale_ti,timeD_C,hf,map_zero,map_zero,mul_zero]

theorem moving_eval (ch : Chart (Fin m) K) (f : ℂ →+* K) (hf : ∀ i c, ch.der i (f c)=0)
    (x : Fin m → ℂ) : (ti K).comp (lineVal f x ch.coord) = atChart (moving ch f hf x) (based f) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [lineVal,at_C,based]
  · intro i; simp [lineVal,at_X,moving,chartOfDer]

def axisLift (f : ℂ →+* K) (x : Fin m → ℂ) (y : Fin m → K) (i : Fin m) :=
  poleLift (f (x i)) (y i)
def pairLift (f : ℂ →+* K) (x : Fin m → ℂ) (y : Fin m → K) (i j : Fin m) :=
  poleLift (f (x i) - f (x j)) (y i-y j)
def regularGen (f : ℂ →+* K) (x : Fin m → ℂ) (y : Fin m → K) (a c : ℂ) :=
  systemOp (fun i => PowerSeries.C (f a)*PowerSeries.X*axisLift f x y i)
    (fun i => PowerSeries.X-PowerSeries.C (f c)*axisLift f x y i)
    (fun i j => PowerSeries.C (f (1/2))*(axisLift f x y i - pairLift f x y i j))

theorem ti_lift (b y : K) (hy : y ≠ 0) :
    ti K (poleLift b y) = clockT K * (ti K (line b y))⁻¹ := by
  have he : ti K (poleLift b y) * ti K (line b y) = clockT K := by
    rw [←map_mul,poleLift_mul _ _ hy]; rfl
  have hn : ti K (line b y) ≠ 0 := fun e => clock_ne (K := K) (by rw [←he,e,mul_zero])
  rw [←he,mul_assoc,mul_inv_cancel₀ hn,mul_one]

theorem line_sub (b c y z : K) : line (b-c) (y-z) = line b y-line c z := by
  simp only [line,map_sub,mul_sub]; abel

theorem regular_scale (ch : Chart (Fin m) K) (f : ℂ →+* K) (hf : ∀ i c, ch.der i (f c)=0)
    (x : Fin m → ℂ) (a c : ℂ) (i : Fin m) :
    scaleOp (ti K) (clockT K) (regularGen f x ch.coord a c i) =
      (clockT K)^2 • rSys (moving ch f hf x).coord (based f a) (based f c) (based f (1/2)) i := by
  let z := (moving ch f hf x).coord
  let t := clockT K
  have e (j : Fin m) : ti K (axisLift f x ch.coord j) = t*(z j)⁻¹ :=
    ti_lift _ _ (ch.coord_ne j)
  have b (j : Fin m) (hj : j ∈ univ.erase i) : ti K (pairLift f x ch.coord i j) =
      t*(z i-z j)⁻¹ := by
    rw [pairLift,ti_lift _ _ (sub_ne_zero.mpr (ch.coord_inj.ne (ne_of_mem_erase hj).symm)),line_sub,map_sub]
    rfl
  have one (j : Fin m) : scaleOp (ti K) t (uOne j) = t • uOne j := by
    simp [uOne,unitOp,scale_single,wt_bump,wt_zero,Finsupp.smul_single]
  have two' : scaleOp (ti K) t (uTwo i) = t^2 • uTwo i := by
    simp [uTwo,two,unitOp,scale_single,wt_bump,wt_zero,Finsupp.smul_single]
  have zer : scaleOp (ti K) t (unitOp (0 : Fin m → ℕ))=unitOp 0 := by
    simp [unitOp,scale_single,wt_zero]
  change scaleOp (ti K) t _ = t^2 • rSys z _ _ _ i
  simp only [regularGen,rSys,systemOp,firstOrder,map_sub,map_add,map_sum,map_mul,scale_smul,one,two',zer,
    smul_add,smul_sub,smul_sum,smul_smul,e]
  have tb (j : Fin m) (hj : j ∈ univ.erase i) :=
    b j hj
  congr 1
  congr 1
  · congr 1 <;> change _ • _ = _ • _
    · congr 1; change based f a * t * (t*(z i)⁻¹) = _; ring
    · congr 1; change (t-based f c*(t*(z i)⁻¹))*t = _; ring
  · apply sum_congr rfl
    intro j hj
    rw [tb j hj]
    congr 1 <;> congr 1 <;> change based f (1/2)*(t*(z i)⁻¹-t*(z i-z j)⁻¹)*t = _ <;> ring

theorem regular_membership (ch : Chart (Fin m) K) (f : ℂ →+* K) (hf : ∀ i c, ch.der i (f c)=0)
    (x : Fin m → ℂ) (a c : ℂ) (P : Operator m) (hp : InWeylClosure a c P) :
    homogen (lineVal f x ch.coord) PowerSeries.X (order P) P ∈
      diffIdeal (fun i => timeD (ch.der i)) (regularGen f x ch.coord a c) := by
  let mv := moving ch f hf x
  let G := rSys mv.coord (based f a) (based f c) (based f (1/2))
  apply scale_descend (ti K) (IsFractionRing.injective _ _) (clockT K) clock_ne _
    (fun i j => timeD_comm (ch.comm i j)) mv _ G
    (fun i r => unscale_ti (ch.der i) r) (fun i => unscale_time (ch.der i))
  · intro i
    rw [regular_scale ch f hf]
    exact Submodule.smul_mem _ _ (gen_mem mv.der G i)
  · exact system_monic _ _ _ _
  · exact chart_indep mv (based f) (moving_const ch f hf x) a c
  · rw [show clockT K=ti K PowerSeries.X from rfl,homogen_scale,moving_eval ch f hf]
    exact Submodule.smul_mem _ _ (chart_ideal mv (based f) (moving_const ch f hf x) a c P hp)

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {I : Type*} [Fintype I]

def rise {A : Type*} [CommRing A] (x : A) (n : ℕ) := ∏ j ∈ range n, (x + j)

theorem rise_zero {A : Type*} [CommRing A] (x : A) : rise x 0 = 1 := by simp [rise]
theorem rise_succ {A : Type*} [CommRing A] (x : A) (n : ℕ) :
    rise x (n+1) = rise x n * (x+n) := by simp [rise,prod_range_succ]
theorem rise_add {A : Type*} [CommRing A] (x : A) (n l : ℕ) :
    rise x (n+l) = rise x n * rise (x+n) l := by
  induction l with
  | zero => simp [rise_zero]
  | succ l ih =>
    rw [Nat.add_succ,rise_succ,ih,rise_succ,Nat.cast_add]
    ring
theorem rise_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : A) (n : ℕ) :
    f (rise x n) = rise (f x) n := by simp [rise]

theorem grid_dense (p : MvPolynomial I ℂ) (h : ∀ β : I → ℕ, MvPolynomial.eval
    (fun i => (β i : ℂ)) p = 0) : p = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → ℂ))
    (fun _ => Set.infinite_range_of_injective Nat.cast_injective)
  intro x hx
  choose b hb using fun i => hx i (Set.mem_univ i)
  have e : (fun i => (b i : ℂ)) = x := funext hb
  simpa [e] using h b

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {m : ℕ}
abbrev PS (m : ℕ) := MvPowerSeries (Fin m) ℂ
def expFS (α : Fin m → ℕ) : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm α
def fac (α : Fin m → ℕ) : ℂ := ∏ i, ((α i).factorial : ℂ)
def jac (f : PS m) (α : Fin m → ℕ) : ℂ := fac α * MvPowerSeries.coeff (expFS α) f
def fromJac (J : (Fin m → ℕ) → ℂ) : PS m := fun e => J e / fac e

theorem fac_ne (α : Fin m → ℕ) : fac α ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
  exact_mod_cast Nat.factorial_ne_zero (α i)

theorem jac_from (J : (Fin m → ℕ) → ℂ) (α : Fin m → ℕ) : jac (fromJac J) α = J α := by
  change fac α * (J α / fac α) = J α
  field_simp [fac_ne]

theorem jac_ext (f g : PS m) (h : ∀ α, jac f α = jac g α) : f = g := by
  apply MvPowerSeries.ext
  intro e
  have ee : expFS (e : Fin m → ℕ) = e := by ext; rfl
  apply mul_left_cancel₀ (fac_ne (e : Fin m → ℕ))
  simpa only [jac,ee] using h e

theorem jac_add (f g : PS m) (α : Fin m → ℕ) : jac (f+g) α = jac f α + jac g α := by
  simp [jac,mul_add]
theorem jac_sub (f g : PS m) (α : Fin m → ℕ) : jac (f-g) α = jac f α - jac g α := by
  simp [jac,mul_sub]
theorem jac_Cmul (f : PS m) (c : ℂ) (α : Fin m → ℕ) : jac (MvPowerSeries.C c * f) α = c * jac f α := by
  simp [jac,mul_left_comm]

theorem bump_is_update (α : Fin m → ℕ) (i : Fin m) : bump α i = Function.update α i (α i+1) := by
  funext j
  by_cases h : j=i <;> simp [bump,h,Function.update_apply]

theorem fac_bump (α : Fin m → ℕ) (i : Fin m) : fac (bump α i) = fac α * (α i + 1) := by
  classical
  rw [fac,← prod_erase_mul univ _ (mem_univ i)]
  rw [show fac α = (∏ j ∈ univ.erase i, ((α j).factorial : ℂ)) * (α i).factorial from
    (prod_erase_mul univ _ (mem_univ i)).symm]
  have ee : ∏ j ∈ univ.erase i, (((bump α i) j).factorial : ℂ) =
      ∏ j ∈ univ.erase i, ((α j).factorial : ℂ) := by
    exact prod_congr rfl fun j hj => by simp [bump,ne_of_mem_erase hj]
  rw [ee]
  simp [bump,Nat.factorial_succ]
  ring

theorem jac_diff (f : PS m) (i : Fin m) (α : Fin m → ℕ) :
    jac (MvPowerSeries.pderiv ℂ i f) α = jac f (bump α i) := by
  have he : expFS α + Finsupp.single i 1 = expFS (bump α i) := by
    ext j
    by_cases hh : j=i
    · subst j; simp [expFS,bump]
    · simp [hh,expFS,bump,Finsupp.single_apply,Ne.symm hh]
  simp only [jac,MvPowerSeries.coeff_pderiv,he,fac_bump]
  change _ * (_ * ((α i : ℂ)+1)) = _
  ring

theorem ps_diff_commute (i j : Fin m) : Function.Commute (MvPowerSeries.pderiv ℂ i)
    (MvPowerSeries.pderiv ℂ j) := by
  intro f
  apply jac_ext
  intro α
  simp only [jac_diff,bump_comm α i j]

theorem jac_X_bump (f : PS m) (i : Fin m) (α : Fin m → ℕ) :
    jac (MvPowerSeries.X i * f) (bump α i) = ((α i : ℂ)+1)*jac f α := by
  have he : expFS (bump α i) = expFS α + Finsupp.single i 1 := by
    ext j
    by_cases hh : j=i
    · subst j; simp [expFS,bump]
    · simp [hh,expFS,bump,Finsupp.single_apply,Ne.symm hh]
  simp only [jac,he,MvPowerSeries.X,MvPowerSeries.coeff_monomial_mul,le_add_self,if_true,
    add_tsub_cancel_right,one_mul,fac_bump]
  ring

theorem jac_X_absent (f : PS m) (i : Fin m) {α : Fin m → ℕ} (hi : α i = 0) :
    jac (MvPowerSeries.X i * f) α = 0 := by
  simp [jac,MvPowerSeries.X,MvPowerSeries.coeff_monomial_mul,Finsupp.single_le_iff,expFS,hi]

theorem jac_euler (f : PS m) (i : Fin m) (α : Fin m → ℕ) :
    jac (MvPowerSeries.X i * MvPowerSeries.pderiv ℂ i f) α = (α i : ℂ)*jac f α := by
  by_cases hz : α i = 0
  · rw [jac_X_absent _ _ hz,hz]; simp
  · let β := Function.update α i (α i-1)
    have he : bump β i = α := by
      funext j
      by_cases hj : j=i
      · subst j; simp [bump,β]; omega
      · simp [bump,β,hj]
    conv_lhs => rw [←he,jac_X_bump,jac_diff,he]
    have e : β i + 1 = α i := by simp [β]; omega
    exact congrArg (fun z : ℂ => z*jac f α) (by exact_mod_cast e)

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
def half : ℂ := 1/2
def step (c r : ℂ) (n : ℕ) : ℂ := if n=0 then 1 else -(c+n-1)/(r+n)
def rad (c r : ℂ) (n : ℕ) : ℂ := ∏ j ∈ range n, step c r j
theorem rad_succ (c r : ℂ) (n : ℕ) : rad c r (n+1) = rad c r n * step c r n := by
  simp [rad,prod_range_succ]

def bloc (b : Fin m → T) (s : Finset (Fin m)) (t : T) := s.filter (fun i => b i = t)
def blockW (b : Fin m → T) (s : Finset (Fin m)) (t : T) (α : Fin m → ℕ) :=
  ∑ i ∈ bloc b s t, α i

def moments (b : Fin m → T) (s : Finset (Fin m)) (c : T → ℂ) (α : Fin m → ℕ) : ℂ :=
  if ∀ i ∉ s, α i=0 then
    (∏ t, rad (c t) ((bloc b s t).card * half) (blockW b s t α)) *
      ∏ i ∈ s, rise half (α i)
  else 0

theorem blockW_bump (b : Fin m → T) (s : Finset (Fin m)) (t : T) (α : Fin m → ℕ)
    (i : Fin m) (hi : i ∈ s) :
    blockW b s t (bump α i) = blockW b s t α + if b i=t then 1 else 0 := by
  simp [blockW,bump,sum_add_distrib,bloc,hi]

theorem moments_active (b : Fin m → T) (s : Finset (Fin m)) (c : T → ℂ)
    (α : Fin m → ℕ) (i : Fin m) (hi : i ∈ s) :
    moments b s c (bump α i) = step (c (b i)) ((bloc b s (b i)).card*half) (blockW b s (b i) α) *
      (half + α i) * moments b s c α := by
  classical
  have act : (∀ j ∉ s, bump α i j = 0) ↔ ∀ j ∉ s, α j=0 := by
    constructor <;> intro h j hj <;> have ne : j ≠ i := fun e => hj (e ▸ hi)
    · simpa [bump,ne] using h j hj
    · simpa [bump,ne] using h j hj
  simp only [moments,act]
  split
  · have pgroup : (∏ t, rad (c t) ((bloc b s t).card*half) (blockW b s t (bump α i))) =
        (∏ t, rad (c t) ((bloc b s t).card*half) (blockW b s t α)) *
          step (c (b i)) ((bloc b s (b i)).card*half) (blockW b s (b i) α) := by
      rw [←prod_erase_mul univ _ (mem_univ (b i)),←prod_erase_mul univ
          (fun t => rad (c t) _ (blockW b s t α)) (mem_univ (b i))]
      simp only [blockW_bump b s _ α i hi,ite_true,rad_succ]
      have eq : ∀ t ∈ univ.erase (b i), b i ≠ t := fun _ ht => (ne_of_mem_erase ht).symm
      rw [prod_congr rfl (fun t ht => by rw [if_neg (eq t ht),Nat.add_zero])]
      ring
    have pcoord : (∏ j ∈ s, rise half (bump α i j)) = (∏ j ∈ s, rise half (α j)) * (half+α i) := by
      rw [←prod_erase_mul s _ hi,←prod_erase_mul s (fun j => rise half (α j)) hi]
      have ee : (∏ j ∈ s.erase i, rise half (bump α i j)) = ∏ j ∈ s.erase i, rise half (α j) :=
        prod_congr rfl fun j hj => by simp [bump,ne_of_mem_erase hj]
      rw [ee]
      simp [bump,rise_succ,mul_assoc]
    rw [pgroup,pcoord]
    ring
  · simp

theorem moments_inactive (b : Fin m → T) (s : Finset (Fin m)) (c : T → ℂ)
    (α : Fin m → ℕ) (i : Fin m) (hi : i ∉ s) :
    moments b s c (bump α i) = 0 := by
  apply if_neg
  intro h
  simpa [bump] using h i hi

theorem step_eq (c : ℂ) (r n : ℕ) : step c (r*half) (n+1) *((r*half)+(n+1)) = -(c+n) := by
  have h : (r:ℂ)*half+(n+1) ≠ 0 := by
    intro e
    have hr := congrArg Complex.re e
    norm_num [half,Complex.add_re,Complex.mul_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) r,Nat.cast_nonneg (α := ℝ) n]
  simp only [step,Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
  rw [div_mul_cancel₀ _ h]
  ring

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
variable {m : ℕ} {T : Type*} [Fintype T] [DecidableEq T]
def tanSol (b : Fin m → T) (s : Finset (Fin m)) (c : T → ℂ) : PS m :=
  fromJac (moments b s c)
def yVar (i : Fin m) : PS m := 1 + MvPowerSeries.X i
abbrev psD (i : Fin m) := MvPowerSeries.pderiv (σ := Fin m) ℂ i

theorem jac_tan (b : Fin m → T) (s : Finset (Fin m)) (c : T → ℂ) (α : Fin m → ℕ) :
    jac (tanSol b s c) α = moments b s c α := jac_from _ _

theorem tan_inactive (b : Fin m → T) (s : Finset (Fin m)) (c : T → ℂ) (i : Fin m) (hi : i ∉ s) :
    psD i (tanSol b s c) = 0 := by
  apply jac_ext
  intro α
  rw [jac_diff,jac_tan,moments_inactive _ _ _ _ _ hi]
  simp [jac]

theorem tan_pair (b : Fin m → T) (s : Finset (Fin m)) (c : T → ℂ)
    (i j : Fin m) (hi : i ∈ s) (hj : j ∈ s) (hb : b i=b j) :
    (yVar i-yVar j)*psD i (psD j (tanSol b s c)) =
      MvPowerSeries.C half * (psD i (tanSol b s c)-psD j (tanSol b s c)) := by
  let f := tanSol b s c
  change (yVar i-yVar j)*psD i (psD j f) = MvPowerSeries.C half * (psD i f-psD j f)
  rw [yVar,yVar,add_sub_add_left_eq_sub,sub_mul]
  apply jac_ext
  intro α
  rw [jac_sub,jac_euler,(ps_diff_commute i j) f,jac_euler,jac_Cmul,jac_sub,jac_diff,jac_diff]
  simp only [f,jac_tan,moments_active _ _ _ _ _ hi,moments_active _ _ _ _ _ hj,hb]
  ring

theorem jac_sum {A : Type*} (S : Finset A) (v : A → PS m) (α : Fin m → ℕ) :
    jac (∑ i ∈ S, v i) α = ∑ i ∈ S, jac (v i) α := by simp [jac,Finset.mul_sum]

theorem moments_sum (b : Fin m → T) (s : Finset (Fin m)) (c : T → ℂ) (t : T) (γ : Fin m → ℕ) :
    (∑ l ∈ bloc b s t, moments b s c (bump γ l)) =
      step (c t) ((bloc b s t).card*half) (blockW b s t γ) *
        ((bloc b s t).card*half + blockW b s t γ) * moments b s c γ := by
  classical
  have hl (l : Fin m) (hh : l ∈ bloc b s t) := mem_filter.mp hh
  calc
    _ = ∑ l ∈ bloc b s t, step (c t) ((bloc b s t).card*half) (blockW b s t γ) *
        (half+γ l) * moments b s c γ := sum_congr rfl fun l hh => by
      rw [moments_active _ _ _ _ _ (hl l hh).1,(hl l hh).2]
    _ = _ := by
      rw [←sum_mul,←mul_sum]
      simp [sum_add_distrib,nsmul_eq_mul,blockW]

theorem tan_euler (b : Fin m → T) (s : Finset (Fin m)) (c : T → ℂ)
    (i : Fin m) (hi : i ∈ s) :
    (∑ l ∈ bloc b s (b i), yVar l * psD l (psD i (tanSol b s c))) =
      MvPowerSeries.C (-(c (b i))) * psD i (tanSol b s c) := by
  classical
  apply jac_ext
  intro α
  rw [jac_sum,jac_Cmul,jac_diff,jac_tan]
  let γ := bump α i
  have one (l : Fin m) :
      jac (yVar l * psD l (psD i (tanSol b s c))) α =
        moments b s c (bump γ l) + (α l : ℂ)*moments b s c γ := by
    rw [yVar,add_mul,one_mul,jac_add,jac_euler,jac_diff,jac_diff,jac_diff,jac_tan,jac_tan]
    simp [γ,bump_comm α i l]
  simp only [one,sum_add_distrib,←sum_mul,moments_sum]
  have he : blockW b s (b i) γ = blockW b s (b i) α+1 := by simp [γ,blockW_bump _ _ _ _ _ hi]
  rw [he,Nat.cast_add,Nat.cast_one,step_eq]
  have ec : (∑ l ∈ bloc b s (b i), (α l : ℂ)) = blockW b s (b i) α := by simp [blockW]
  rw [ec]
  ring

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset
open scoped X1Muir.IntScalars
open scoped X1Muir.ClassicalProps
variable {m : ℕ}

def reprAt (x : Fin m → ℂ) (i : Fin m) : Fin m :=
  Classical.choose (show ∃ j, x j = x i from ⟨i,rfl⟩)
theorem repr_val (x : Fin m → ℂ) (i : Fin m) : x (reprAt x i) = x i :=
  Classical.choose_spec (show ∃ j, x j = x i from ⟨i,rfl⟩)
theorem repr_same (x : Fin m → ℂ) {i j : Fin m} : reprAt x i = reprAt x j ↔ x i=x j := by
  constructor
  · intro e; rw [←repr_val x i,←repr_val x j,e]
  · intro e; unfold reprAt; congr 1; rw [e]
theorem repr_idem (x : Fin m → ℂ) (i : Fin m) : reprAt x (reprAt x i)=reprAt x i :=
  (repr_same x).mpr (repr_val x i)

def active (x : Fin m → ℂ) := univ.filter fun i => x i=0 ∨ reprAt x i ≠ i
theorem active_mem (x : Fin m → ℂ) (i : Fin m) : i ∈ active x ↔ x i = 0 ∨ reprAt x i ≠ i := by
  simp [active]
theorem rep_inactive (x : Fin m → ℂ) {i : Fin m} (hi : x i ≠ 0) : reprAt x i ∉ active x := by
  simp [active_mem,repr_val,repr_idem,hi]
theorem of_inactive (x : Fin m → ℂ) {i : Fin m} (hi : i ∉ active x) : x i ≠ 0 ∧ reprAt x i=i := by
  simpa [active_mem] using hi

def targets (x : Fin m → ℂ) (i : Fin m) := (active x).filter fun j => x j ≠ 0 ∧ reprAt x j=i
theorem tgt_mem (x : Fin m → ℂ) (i j : Fin m) : j ∈ targets x i ↔
    j ∈ active x ∧ x j ≠ 0 ∧ reprAt x j = i := by simp only [targets,mem_filter]
theorem active_targets (x : Fin m → ℂ) {i : Fin m} (hi : i ∈ active x) : targets x i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨_,hn,rfl⟩ := (tgt_mem x i j).mp hj
  exact rep_inactive x hn hi

def dirPS (x : Fin m → ℂ) (i : Fin m) : Derivation ℂ (PS m) (PS m) :=
  psD i - ∑ j ∈ targets x i, psD j
theorem dirPS_apply (x : Fin m → ℂ) (i : Fin m) (f : PS m) :
    dirPS x i f = psD i f - ∑ j ∈ targets x i, psD j f := by
  have es (s : Finset (Fin m)) : (∑ j ∈ s, psD j) f = ∑ j ∈ s, psD j f := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s h ih => simp [h,ih,Derivation.add_apply]
  simp [dirPS,es]
theorem dirPS_active (x : Fin m → ℂ) {i : Fin m} (hi : i ∈ active x) : dirPS x i=psD i := by
  simp [dirPS,active_targets x hi]
theorem dirPS_comm (x : Fin m → ℂ) (i j : Fin m) :
    Function.Commute (dirPS x i) (dirPS x j) := by
  have h (u v : Fin m) : Function.Commute (psD u) (dirPS x v) := by
    intro f
    simp only [dirPS_apply,map_sub,map_sum,(ps_diff_commute u _) f]
  intro f
  rw [dirPS_apply x i _,dirPS_apply x i f,map_sub,map_sum]
  exact congrArg₂ (·-·) (h i j f) (sum_congr rfl fun r _ => h r j f)

def coordPS (x : Fin m → ℂ) (j : Fin m) : PS m :=
  if j ∈ active x then yVar j + if x j=0 then 0 else MvPowerSeries.X (reprAt x j)
  else MvPowerSeries.X j

theorem dirPS_var (x : Fin m → ℂ) (i j : Fin m) : dirPS x i (MvPowerSeries.X j) =
    (if i=j then 1 else 0) - (if j ∈ targets x i then 1 else 0) := by
  simp only [dirPS_apply,psD,MvPowerSeries.pderiv_X]
  simp [eq_comm,Pi.single_apply]

theorem dirPS_coord (x : Fin m → ℂ) (i j : Fin m) : dirPS x i (coordPS x j) =
    if i=j then 1 else 0 := by
  by_cases hj : j ∈ active x
  · rw [coordPS,if_pos hj,map_add,yVar,map_add,Derivation.map_one_eq_zero,zero_add,dirPS_var]
    by_cases hz : x j=0
    · simp [hz,tgt_mem]
    · rw [if_neg hz,dirPS_var]
      simp only [tgt_mem,hj,hz,not_false_eq_true,true_and,rep_inactive x hz,false_and,if_false,sub_zero]
      by_cases e : i=reprAt x j <;> simp [e,hz,eq_comm]
  · simp [coordPS,hj,dirPS_var,tgt_mem]

instance psDomain (m : ℕ) : IsDomain (PS m) := NoZeroDivisors.to_isDomain _

abbrev SF (m : ℕ) := FractionRing (PS m)
def si (m : ℕ) := algebraMap (PS m) (SF m)
def sc (m : ℕ) : ℂ →+* SF m := (si m).comp MvPowerSeries.C
def fieldDir (x : Fin m → ℂ) (i : Fin m) : Derivation ℤ (SF m) (SF m) :=
  extendD (SF m) ((dirPS x i).restrictScalars ℤ)

theorem fieldDir_si (x : Fin m → ℂ) (i : Fin m) (f : PS m) :
    fieldDir x i (si m f) = si m (dirPS x i f) := extendD_map _ _ _
theorem fieldDir_const (x : Fin m → ℂ) (i : Fin m) (c : ℂ) : fieldDir x i (sc m c)=0 := by
  change fieldDir x i (si m (MvPowerSeries.C c))=0
  rw [fieldDir_si]
  change si m (dirPS x i (algebraMap ℂ (PS m) c))=0
  rw [Derivation.map_algebraMap,map_zero]

def tanChart (x : Fin m → ℂ) : Chart (Fin m) (SF m) :=
  chartOfDer (fieldDir x)
    (fun i j => extendD_commutes (SF m) ((dirPS x i).restrictScalars ℤ)
      ((dirPS x j).restrictScalars ℤ) (dirPS_comm x i j))
    (fun i => si m (coordPS x i)) fun i j => by
      rw [fieldDir_si,dirPS_coord]
      split <;> simp

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.IntScalars
open scoped X1Muir.ClassicalProps
variable {m : ℕ}

def fiberAt (x : Fin m → ℂ) (i : Fin m) := univ.filter fun j => x j = x i
def normalBlock (x : Fin m → ℂ) (i : Fin m) := bloc (reprAt x) (active x) (reprAt x i)
theorem block_mem (x : Fin m → ℂ) (i j : Fin m) :
    j ∈ normalBlock x i ↔ j ∈ active x ∧ x j=x i := by simp [normalBlock,bloc,repr_same]
theorem fiber_mem (x : Fin m → ℂ) (i j : Fin m) : j ∈ fiberAt x i ↔ x j=x i := by simp [fiberAt]
theorem same_block (x : Fin m → ℂ) {i j : Fin m} (h : x i=x j) :
    normalBlock x i = normalBlock x j := by simp [normalBlock,(repr_same x).mpr h]
theorem zero_block (x : Fin m → ℂ) {i : Fin m} (hi : x i=0) : fiberAt x i=normalBlock x i := by
  ext j
  rw [fiber_mem,block_mem]
  exact ⟨fun e => ⟨(active_mem x j).mpr (Or.inl (e.trans hi)),e⟩,And.right⟩
theorem rep_targets (x : Fin m → ℂ) {i : Fin m} (hi : x i ≠ 0) :
    targets x (reprAt x i)=normalBlock x i := by
  ext j
  simp only [tgt_mem,block_mem,repr_same]
  exact and_congr_right fun _ => ⟨And.right,fun he => ⟨he ▸ hi,he⟩⟩
theorem fiber_nonzero (x : Fin m → ℂ) {i : Fin m} (hi : x i ≠ 0) :
    fiberAt x i=insert (reprAt x i) (normalBlock x i) := by
  ext j
  rw [fiber_mem,mem_insert,block_mem]
  constructor
  · intro e
    by_cases ha : j ∈ active x
    · exact Or.inr ⟨ha,e⟩
    · exact Or.inl ((of_inactive x ha).2.symm.trans ((repr_same x).mpr e))
  · rintro (rfl|⟨_,e⟩)
    · exact repr_val x i
    · exact e

def param (x : Fin m → ℂ) (c : ℂ) (t : Fin m) : ℂ :=
  let r := (bloc (reprAt x) (active x) t).card
  if x t=0 then c-(m-r : ℕ)/2 else (r+1)*half
def wave (x : Fin m → ℂ) (c : ℂ) := tanSol (reprAt x) (active x) (param x c)
theorem param_nonzero (x : Fin m → ℂ) (c : ℂ) (hc : Admissible m c) {i : Fin m}
    (hi : i ∈ active x) (n : ℕ) : param x c (reprAt x i) + n ≠ 0 := by
  by_cases hz : x i=0
  · have h1 : 0 < (normalBlock x i).card := card_pos.mpr ⟨i,(block_mem x i i).mpr ⟨hi,rfl⟩⟩
    simpa only [param,repr_val,hz,if_true,normalBlock] using admiss_shift h1 ((card_le_univ _).trans_eq (Fintype.card_fin m)) hc n
  · simp only [param,repr_val,if_neg hz,half]
    intro e
    have he := congrArg Complex.re e
    norm_num [Complex.mul_re,Complex.add_re] at he
    linarith [Nat.cast_nonneg (α := ℝ) (bloc (reprAt x) (active x) (reprAt x i)).card,
      Nat.cast_nonneg (α := ℝ) n]

theorem radial_sum {T : Type*} [Fintype T] [DecidableEq T] (b : Fin m → T) (s : Finset (Fin m))
    (c : T → ℂ) (i : Fin m) (hi : i ∈ s) :
    yVar i * (∑ l ∈ bloc b s (b i), psD i (psD l (tanSol b s c))) =
      (MvPowerSeries.C half * ((bloc b s (b i)).card : PS m) - MvPowerSeries.C (c (b i))) *
        psD i (tanSol b s c) -
      MvPowerSeries.C half * ∑ l ∈ bloc b s (b i), psD l (tanSol b s c) := by
  let f := tanSol b s c
  let S := bloc b s (b i)
  have h (l : Fin m) (hl : l ∈ S) : yVar i * psD i (psD l f) =
      MvPowerSeries.C half * (psD i f-psD l f) + yVar l * psD l (psD i f) := by
    have e := tan_pair b s c i l hi (mem_filter.mp hl).1 (mem_filter.mp hl).2.symm
    rw [sub_mul] at e
    rw [←(ps_diff_commute i l) f]
    exact sub_eq_iff_eq_add.mp e
  rw [mul_sum,sum_congr rfl h,sum_add_distrib,tan_euler _ _ _ i hi,←mul_sum,sum_sub_distrib,sum_const]
  simp only [map_neg,nsmul_eq_mul]
  ring

theorem wave_first_rep (x : Fin m → ℂ) (c : ℂ) {i : Fin m} (hi : x i ≠ 0) :
    dirPS x (reprAt x i) (wave x c) = - ∑ l ∈ normalBlock x i, psD l (wave x c) := by
  rw [dirPS_apply,rep_targets x hi,wave,tan_inactive _ _ _ _ (rep_inactive x hi),zero_sub]

theorem wave_translate (x : Fin m → ℂ) (c : ℂ) {i : Fin m} (hi : x i ≠ 0) :
    ∑ j ∈ fiberAt x i, dirPS x j (wave x c)=0 := by
  rw [fiber_nonzero x hi,sum_insert (fun h => rep_inactive x hi ((block_mem x i _).mp h).1),
    wave_first_rep x c hi]
  rw [sum_congr rfl (fun j hj => congrArg (fun d : Derivation ℂ (PS m) (PS m) => d (wave x c))
    (dirPS_active x ((block_mem x i j).mp hj).1))]
  exact neg_add_cancel _

theorem coord_diff_active (x : Fin m → ℂ) {i j : Fin m} (hi : i ∈ active x) (hj : j ∈ active x)
    (he : x i=x j) : coordPS x i-coordPS x j = yVar i-yVar j := by
  simp only [coordPS,if_pos hi,if_pos hj,(repr_same x).mpr he,he,add_sub_add_right_eq_sub]

theorem wave_mixed_rep (x : Fin m → ℂ) (c : ℂ) {i : Fin m} (ha : i ∈ active x) (hz : x i ≠ 0) :
    (coordPS x i - coordPS x (reprAt x i)) * dirPS x i (dirPS x (reprAt x i) (wave x c)) =
      MvPowerSeries.C half * (dirPS x i (wave x c) - dirPS x (reprAt x i) (wave x c)) := by
  rw [dirPS_active x ha,wave_first_rep x c hz,map_neg,map_sum]
  simp only [coordPS,if_pos ha,if_neg hz,if_neg (rep_inactive x hz),add_sub_cancel_right,mul_neg,
    sub_neg_eq_add]
  change -(yVar i * ∑ l ∈ normalBlock x i, psD i (psD l (wave x c))) = _
  unfold normalBlock wave
  rw [radial_sum _ _ _ i ha]
  simp only [param,repr_val,if_neg hz,map_mul,map_add,map_one,map_natCast,normalBlock,wave]
  ring

theorem wave_mixed (x : Fin m → ℂ) (c : ℂ) {i j : Fin m} (he : x i=x j) :
    (coordPS x i-coordPS x j)* dirPS x i (dirPS x j (wave x c)) =
      MvPowerSeries.C half * (dirPS x i (wave x c)-dirPS x j (wave x c)) := by
  by_cases hi : i ∈ active x
  · by_cases hj : j ∈ active x
    · rw [dirPS_active x hi,dirPS_active x hj,coord_diff_active x hi hj he]
      exact tan_pair _ _ _ i j hi hj ((repr_same x).mpr he)
    · have h := of_inactive x hj
      have r : j=reprAt x i := h.2.symm.trans ((repr_same x).mpr he.symm)
      rw [r]
      exact wave_mixed_rep x c hi (he ▸ h.1)
  · have h := of_inactive x hi
    by_cases hj : j ∈ active x
    · have r : i=reprAt x j := h.2.symm.trans ((repr_same x).mpr he)
      have e := wave_mixed_rep x c hj (he ▸ h.1)
      rw [r,(dirPS_comm x _ _) (wave x c),←neg_sub (coordPS x j),neg_mul,e]
      ring
    · have e : i=j := h.2.symm.trans (((repr_same x).mpr he).trans (of_inactive x hj).2)
      subst j; simp

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset Filter Topology OMA.S_arxiv_2005_06162
open scoped X1Muir.ClassicalProps
variable {m : ℕ}

def epsN (n : ℕ) : ℂ := ((n:ℂ)+1)⁻¹
theorem eps_limit : Tendsto epsN atTop (𝓝 0) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  change Tendsto (fun n : ℕ => ((n:ℂ)+1)⁻¹) atTop (𝓝 0)
  simpa [one_div,Function.comp_def,Complex.ofReal_add] using h
theorem denom_ne (n : ℕ) : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
theorem rate_ratio (a b v t : ℂ) (ht : t ≠ 0) :
    -(a+t*v)/(b+t*v) = -(a*t⁻¹+v)/(b*t⁻¹+v) := by
  have e (w : ℂ) : w*t⁻¹+v = (w+t*v)*t⁻¹ := by field_simp <;> ring
  rw [e,e,←neg_mul,mul_div_mul_right _ _ (inv_ne_zero ht)]

theorem step_limit (c r : ℂ) (B d : ℕ) (hb : 0 < B) :
    Tendsto (fun n : ℕ => step c r ((n+1)*B+d)) atTop (𝓝 (-1)) := by
  have hu : (B:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h a : Tendsto (fun n => a * epsN n + (B:ℂ)) atTop (𝓝 (B:ℂ)) := by
    simpa using (eps_limit.const_mul a).add_const (B:ℂ)
  have hl := (h (c+d-1)).neg.div (h (r+d)) hu
  convert hl using 1
  · funext n
    have nz : (n+1)*B+d ≠ 0 := by positivity
    simp only [step,if_neg nz,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    rw [show c+(((n:ℂ)+1)*B+d)-1=(c+d-1)+((n:ℂ)+1)*B by ring,
      show r+(((n:ℂ)+1)*B+d)=(r+d)+((n:ℂ)+1)*B by ring]
    exact rate_ratio _ _ _ _ (denom_ne n)
  · simp [hu]

theorem step_nonzero (c : ℂ) (r : ℕ) (hc : ∀ n : ℕ, c+n ≠ 0) (n : ℕ) :
    step c (r*half) n ≠ 0 := by
  cases n with
  | zero => simp [step]
  | succ n =>
    have h := step_eq c r n
    intro e
    rw [e,zero_mul] at h
    exact hc n (neg_eq_zero.mp h.symm)

theorem half_add_ne (n : ℕ) : half + (n:ℂ) ≠ 0 := by
  intro e
  have he := congrArg Complex.re e
  norm_num [half,Complex.add_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem wave_mom_ne (x : Fin m → ℂ) (c : ℂ) (hc : Admissible m c) (α : Fin m → ℕ)
    (hs : ∀ i ∉ active x, α i=0) :
    moments (reprAt x) (active x) (param x c) α ≠ 0 := by
  apply exp_ind (fun β => (∀ i ∉ active x, β i=0) → moments (reprAt x) (active x) (param x c) β ≠ 0) _ _ α hs
  · simp [moments,blockW,rad,rise_zero]
  · intro β i ih h
    have hi : i ∈ active x := by
      by_contra hn
      simpa [bump] using h i hn
    have b : ∀ j ∉ active x, β j=0 := fun j hj => by
      have eq : j≠i := fun e => hj (e ▸ hi)
      simpa [bump,eq] using h j hj
    rw [moments_active _ _ _ _ _ hi]
    exact mul_ne_zero (mul_ne_zero (step_nonzero _ _ (param_nonzero x c hc hi) _) (half_add_ne _)) (ih b)

def ray (u : Fin m → ℕ) (n : ℕ) (i : Fin m) := (n+1)*u i
theorem ray_block (b : Fin m → Fin m) (s : Finset (Fin m)) (u δ : Fin m → ℕ) (t : Fin m) (n : ℕ) :
    blockW b s t (ray u n+δ) = (n+1)*blockW b s t u + blockW b s t δ := by
  simp [blockW,ray,Pi.add_apply,sum_add_distrib,mul_sum]
theorem ray_bump (u δ : Fin m → ℕ) (n : ℕ) (i : Fin m) :
    ray u n + bump δ i = bump (ray u n + δ) i := by
  funext j; simp [bump,add_assoc]

def rawV (u : Fin m → ℕ) (i : Fin m) : ℂ := -(u i:ℂ)
def dirVal (x : Fin m → ℂ) (v : Fin m → ℂ) (i : Fin m) := v i-∑ j ∈ targets x i,v j

theorem ray_coordinate (u d : ℕ) :
    Tendsto (fun n : ℕ => (half+(((n+1)*u+d:ℕ):ℂ))*epsN n) atTop (𝓝 (u:ℂ)) := by
  have h := (eps_limit.const_mul (half+d)).add_const (u:ℂ)
  convert h using 1
  · funext n
    simp only [epsN,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    field_simp [denom_ne n]; ring
  · simp

def observe (u : Fin m → ℕ) (f base : PS m) (δ : Fin m → ℕ) (d : ℕ) (n : ℕ) : ℂ :=
  jac f (ray u n + δ) / jac base (ray u n) * epsN n ^ d

theorem observe_base (x : Fin m → ℂ) (c : ℂ) (hc : Admissible m c) (u : Fin m → ℕ)
    (hs : ∀ j ∉ active x, u j=0) (hu : ∀ j ∈ active x, 0<u j) (δ : Fin m → ℕ) :
    Tendsto (observe u (wave x c) (wave x c) δ (wt δ)) atTop (𝓝 (phase (rawV u) δ)) := by
  let s := active x
  let b := reprAt x
  let p := param x c
  let f := wave x c
  apply exp_ind (fun γ => Tendsto (observe u f f γ (wt γ)) atTop (𝓝 (phase (rawV u) γ))) _ _ δ
  · have ne (n : ℕ) : jac f (ray u n) ≠ 0 := by
      rw [show f=tanSol b s p from rfl,jac_tan]
      exact wave_mom_ne x c hc _ (fun i hi => by simp [ray,hs i hi])
    have e : observe u f f 0 0 = fun _ => 1 := funext fun n => by simp [observe,ne]
    rw [wt_zero,e]
    simp [phase]
  · intro γ i ih
    rw [wt_bump,phase_bump]
    by_cases hi : i ∈ s
    · let B := blockW b s (b i) u
      let d := blockW b s (b i) γ
      have hb : 0<B := (hu i hi).trans_le (single_le_sum (f := u) (fun j _ => Nat.zero_le (u j))
        (show i ∈ bloc b s (b i) by simp [bloc,hi]))
      have hsl := step_limit (p (b i)) ((bloc b s (b i)).card*half) B d hb
      have hcl := ray_coordinate (u i) (γ i)
      have eq (n : ℕ) : observe u f f (bump γ i) (wt γ+1) n =
          observe u f f γ (wt γ) n * (step (p (b i)) ((bloc b s (b i)).card*half) ((n+1)*B+d) *
            ((half+(((n+1)*u i+γ i:ℕ):ℂ))*epsN n)) := by
        simp only [observe,ray_bump,show f=tanSol b s p from rfl,jac_tan,moments_active b s p _ _ hi,
          ray_block,pow_succ,Pi.add_apply,ray,B,d]
        ring
      simpa only [funext eq,neg_one_mul,rawV] using ih.mul (hsl.mul hcl)
    · have vv : rawV u i=0 := by simp [rawV,hs i hi]
      simp only [vv,mul_zero]
      have eq (n : ℕ) : observe u f f (bump γ i) (wt γ+1) n=0 := by
        simp only [observe,ray_bump,show f=tanSol b s p from rfl,jac_tan,moments_inactive b s p _ _ hi,zero_div,zero_mul]
      simpa only [funext eq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset Filter Topology OMA.S_arxiv_2005_06162
open scoped X1Muir.ClassicalProps
variable {m : ℕ}

theorem finite_limit {T : Type*} (s : Finset T) (u : T → ℕ → ℂ) (v : T → ℂ)
    (h : ∀ j ∈ s, Tendsto (u j) atTop (𝓝 (v j))) :
    Tendsto (fun n => ∑ j ∈ s, u j n) atTop (𝓝 (∑ j ∈ s,v j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa only [sum_insert hi] using (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem observe_dir (x : Fin m → ℂ) (u δ : Fin m → ℕ) (g f : PS m) (i : Fin m) (d n : ℕ) :
    observe u (dirPS x i g) f δ d n =
      observe u g f (bump δ i) d n - ∑ j ∈ targets x i, observe u g f (bump δ j) d n := by
  simp only [observe,dirPS_apply,jac_sub,jac_sum,jac_diff,←ray_bump,sub_div,Finset.sum_div,sub_mul,Finset.sum_mul]

theorem observe_jet (x : Fin m → ℂ) (c : ℂ) (hc : Admissible m c) (u : Fin m → ℕ)
    (hs : ∀ j ∉ active x, u j=0) (hu : ∀ j ∈ active x, 0<u j) (α δ : Fin m → ℕ) :
    Tendsto (observe u (jet (fun i => dirPS x i) α (wave x c)) (wave x c) δ (wt α + wt δ)) atTop
      (𝓝 (phase (dirVal x (rawV u)) α * phase (rawV u) δ)) := by
  let f := wave x c
  let v := rawV u
  let w := dirVal x v
  let D (i : Fin m) : PS m → PS m := dirPS x i
  apply exp_ind (fun β => ∀ γ, Tendsto (observe u (jet D β f) f γ (wt β+wt γ)) atTop
    (𝓝 (phase w β * phase v γ))) _ _ α δ
  · intro γ
    simpa [jet,jetL_zero,wt_zero,phase] using observe_base x c hc u hs hu γ
  · intro β i ih γ
    let d := wt (bump β i)+wt γ
    have h (j : Fin m) : Tendsto (observe u (jet D β f) f (bump γ j) d) atTop
        (𝓝 (phase w β * (phase v γ * v j))) := by
      simpa only [d,wt_bump,phase_bump,show wt β+1+wt γ=wt β+(wt γ+1) by omega] using ih (bump γ j)
    have hl := (h i).sub (finite_limit (targets x i) _ _ (fun j _ => h j))
    rw [jet_bump D (dirPS_comm x),phase_bump]
    change Tendsto (observe u (dirPS x i (jet D β f)) f γ d) atTop _
    rw [show observe u (dirPS x i (jet D β f)) f γ d =
        (fun n => observe u (jet D β f) f (bump γ i) d n -
          ∑ j ∈ targets x i, observe u (jet D β f) f (bump γ j) d n) from funext (observe_dir x u γ _ _ _ _)]
    convert hl using 2
    dsimp only [w,dirVal]
    simp only [←mul_assoc,←mul_sum]
    ring

def slopePoly (x : Fin m → ℂ) (i : Fin m) : MvPolynomial (Fin m) ℂ :=
  let a (j : Fin m) : MvPolynomial (Fin m) ℂ := if j ∈ active x then -(MvPolynomial.X j+1) else 0
  a i - ∑ j ∈ targets x i,a j

theorem slope_eval (x z : Fin m → ℂ) (i : Fin m) :
    MvPolynomial.eval z (slopePoly x i) =
      dirVal x (fun j => if j ∈ active x then -(z j+1) else 0) i := by
  simp [slopePoly,dirVal,map_sum,apply_ite (MvPolynomial.eval z)]

theorem slope_all (x ξ : Fin m → ℂ) (hξ : InPartitionConormal x ξ) (i : Fin m) :
    MvPolynomial.eval (fun j => -ξ j-1) (slopePoly x i) = ξ i := by
  rw [slope_eval]
  simp only [sub_add_cancel,neg_neg,dirVal]
  by_cases hi : i ∈ active x
  · simp [hi,active_targets x hi]
  · obtain ⟨hz,hr⟩ := of_inactive x hi
    have hf := (partition_iff x ξ).mp hξ (x i) hz
    change ∑ j ∈ fiberAt x i,ξ j=0 at hf
    rw [fiber_nonzero x hz,hr,sum_insert (fun hh => hi ((block_mem x i i).mp hh).1)] at hf
    have et : targets x i=normalBlock x i := (congrArg (targets x) hr).symm.trans (rep_targets x hz)
    rw [if_neg hi,zero_sub,et,sum_congr rfl (fun j hj => if_pos ((block_mem x i j).mp hj).1)]
    exact (eq_neg_of_add_eq_zero_left hf).symm

theorem detect (x ξ : Fin m → ℂ) (hξ : InPartitionConormal x ξ) (c : ℂ) (hc : Admissible m c)
    {T : Type*} (s : Finset T) (α : T → Fin m → ℕ) (v : T → ℂ) (N : ℕ)
    (hd : ∀ i ∈ s, wt (α i)=N)
    (he : ∑ i ∈ s, MvPowerSeries.C (v i) * jet (fun j => dirPS x j) (α i) (wave x c)=0) :
    ∑ i ∈ s, v i * phase ξ (α i)=0 := by
  let p : MvPolynomial (Fin m) ℂ := ∑ i ∈ s, MvPolynomial.C (v i)*∏ j, (slopePoly x j)^(α i j)
  have eval (z : Fin m → ℂ) : MvPolynomial.eval z p =
      ∑ i ∈ s,v i*phase (fun j => MvPolynomial.eval z (slopePoly x j)) (α i) := by
    simp [p,phase,map_sum,map_prod]
  have hp : p=0 := by
    apply grid_dense
    intro β
    let u (i : Fin m) := if i ∈ active x then β i+1 else 0
    have hs (j : Fin m) (hj : j ∉ active x) : u j=0 := by simp [u,hj]
    have hu (j : Fin m) (hj : j ∈ active x) : 0<u j := by simp [u,hj]
    let f := wave x c
    let g (i : T) := jet (fun j => dirPS x j) (α i) f
    let r (i : T) (n : ℕ) := v i * observe u (g i) f 0 N n
    have hl (i : T) (hi : i ∈ s) : Tendsto (r i) atTop
        (𝓝 (v i*phase (dirVal x (rawV u)) (α i))) := by
      have h := observe_jet x c hc u hs hu (α i) (0 : Fin m → ℕ)
      simpa only [wt_zero,Nat.add_zero,hd i hi,phase,Pi.zero_apply,pow_zero,prod_const_one,mul_one]
        using h.const_mul (v i)
    have hz (n : ℕ) : ∑ i ∈ s, r i n=0 := by
      have eq := congrArg (fun a : PS m => jac a (ray u n)) he
      simp only [jac_sum,jac_Cmul] at eq
      have je : jac (0 : PS m) (ray u n)=0 := by simp [jac]
      rw [je] at eq
      calc
        _ = (∑ i ∈ s, v i * jac (g i) (ray u n)) / jac f (ray u n)*epsN n^N := by
          simp only [r,observe,add_zero,Finset.sum_div,Finset.sum_mul,div_eq_mul_inv,mul_assoc]
        _ = 0 := by rw [eq,zero_div,zero_mul]
    have lim := finite_limit s r _ hl
    rw [funext hz] at lim
    have eqz := tendsto_nhds_unique lim (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0))
    have ee (i : Fin m) : MvPolynomial.eval (fun j => (β j:ℂ)) (slopePoly x i) =
        dirVal x (rawV u) i := by
      rw [slope_eval]
      congr 1
      funext j
      by_cases hj : j ∈ active x <;> simp [rawV,u,hj]
    simpa only [eval,ee] using eqz
  have hz := congrArg (MvPolynomial.eval (fun j => -ξ j-1)) hp
  simpa only [eval,slope_all x ξ hξ,map_zero] using hz

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.ClassicalProps
open scoped X1Muir.IntScalars
variable {m : ℕ} {K : Type*} [Field K]

def ae0 (x : Fin m → ℂ) (y : Fin m → K) (i : Fin m) : K := if x i=0 then (y i)⁻¹ else 0
def be0 (x : Fin m → ℂ) (y : Fin m → K) (i j : Fin m) : K :=
  if x i=x j then (y i-y j)⁻¹ else 0
def tangentGen (f : ℂ →+* K) (x : Fin m → ℂ) (y : Fin m → K) (c : ℂ) :=
  systemOp (fun _ => 0) (fun i => -(f c * ae0 x y i))
    (fun i j => f half * (ae0 x y i - be0 x y i j))

theorem all_sum_zero_fiber (x : Fin m → ℂ) (v : Fin m → K)
    (h : ∀ i, x i ≠ 0 → ∑ j ∈ fiberAt x i, v j=0) {i : Fin m} (hi : x i=0) :
    ∑ j, v j=∑ j ∈ fiberAt x i, v j := by
  let s := univ.image x
  have e : ∑ j, v j = ∑ z ∈ s, ∑ j ∈ univ.filter (fun j => x j=z), v j :=
    (sum_fiberwise_of_maps_to (s := univ) (t := s) (g := x) (fun j hj => mem_image_of_mem x hj) v).symm
  rw [e,sum_eq_single_of_mem (x i) (mem_image_of_mem x (mem_univ i))]
  · rfl
  · intro z hz hne
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact h j (hi ▸ hne)

theorem system_balance (x : Fin m → ℂ) (y d : Fin m → K) (H : Fin m → Fin m → K)
    (k C : K) (hy : Function.Injective y)
    (pair : ∀ i j, x i=x j → (y i-y j)*H i j=k*(d i-d j))
    (group : ∀ i, ∑ j ∈ fiberAt x i, H i j =
      ae0 x y i * ((k*m-C)*d i-k*∑ j, d j)) (i : Fin m) :
    H i i = -(C*ae0 x y i)*d i +
      ∑ j ∈ univ.erase i, (k*(ae0 x y i-be0 x y i j))*(d i-d j) := by
  let s := univ.erase i
  have hp (j : Fin m) (hj : j ∈ s) :
      k*be0 x y i j*(d i-d j) = if x j=x i then H i j else 0 := by
    by_cases he : x i=x j
    · rw [if_pos he.symm,be0,if_pos he]
      have hn := sub_ne_zero.mpr (hy.ne (ne_of_mem_erase hj).symm)
      calc
        _ = (y i-y j)⁻¹ * (k*(d i-d j)) := by ring
        _ = _ := by rw [←pair i j he,←mul_assoc,inv_mul_cancel₀ hn,one_mul]
    · simp [be0,he,Ne.symm he]
  have full (q : Fin m → K) : ∑ j ∈ s,q j + q i = ∑ j,q j := sum_erase_add _ _ (mem_univ _)
  have sumh : (∑ j ∈ s, if x j=x i then H i j else 0)+H i i = ∑ j ∈ fiberAt x i,H i j := by
    simpa [fiberAt,sum_filter] using full (fun j => if x j=x i then H i j else 0)
  have sums : ∑ j ∈ s,(d i-d j) = (m:K)*d i - ∑ j,d j := by
    have e := full (fun j => d i-d j)
    simpa [sum_sub_distrib,nsmul_eq_mul] using e
  have terms : ∑ j ∈ s, (k*(ae0 x y i-be0 x y i j))*(d i-d j) =
      k*ae0 x y i* ∑ j ∈ s,(d i-d j) - ∑ j ∈ s, if x j=x i then H i j else 0 := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    rw [←hp j hj]
    ring
  rw [group] at sumh
  change H i i= -(C*ae0 x y i)*d i + ∑ j ∈ s,_
  rw [terms,sums]
  linear_combination sumh

theorem wave_ann (x : Fin m → ℂ) (c : ℂ) (i : Fin m) :
    oper (fun j => (tanChart x).der j) (si m (wave x c))
      (tangentGen (sc m) x (tanChart x).coord c i)=0 := by
  let y := (tanChart x).coord
  let f := wave x c
  let v (j : Fin m) := si m (dirPS x j f)
  let H (i j : Fin m) := si m (dirPS x i (dirPS x j f))
  let k := sc m half
  let C := sc m c
  have pair (i j : Fin m) (he : x i=x j) : (y i-y j)*H i j = k*(v i-v j) := by
    simpa only [y,k,H,v,f,tanChart,chartOfDer,sc,RingHom.comp_apply,map_mul,map_sub] using
      congrArg (si m) (wave_mixed x c he)
  have tra (j : Fin m) (hj : x j ≠ 0) : ∑ l ∈ fiberAt x j, v l=0 := by
    simpa only [v,f,←map_sum,wave_translate x c hj,map_zero]
  have group (j : Fin m) : ∑ l ∈ fiberAt x j, H j l =
      ae0 x y j * ((k*m-C)*v j-k*∑ l,v l) := by
    by_cases hz : x j=0
    · have ha := (active_mem x j).mpr (Or.inl hz)
      rw [all_sum_zero_fiber x v tra hz,zero_block x hz]
      let B := normalBlock x j
      have hb (l : Fin m) (hl : l ∈ B) := dirPS_active x ((block_mem x j l).mp hl).1
      have eq := congrArg (si m) (radial_sum (reprAt x) (active x) (param x c) j ha)
      have cy : y j = si m (yVar j) := by simp [y,tanChart,chartOfDer,coordPS,ha,hz]
      have vblock : (∑ l ∈ B, v l) = ∑ l ∈ B, si m (psD l f) := by
        exact sum_congr rfl fun l hl => by simp only [v,hb l hl]
      have hblock : (∑ l ∈ B, H j l) = ∑ l ∈ B, si m (psD j (psD l f)) := by
        exact sum_congr rfl fun l hl => by simp only [H,dirPS_active x ha,hb l hl]
      have hh : y j * ∑ l ∈ B, H j l =
          (k*(B.card:SF m) - sc m (param x c (reprAt x j))) * v j - k*∑ l ∈ B,v l := by
        rw [cy,hblock,vblock]
        simpa only [v,dirPS_active x ha,sc,RingHom.comp_apply,map_mul,map_sub,
          map_sum,map_natCast,k,B,normalBlock,f,wave] using eq
      have hcard : B.card ≤ m := (card_le_univ B).trans_eq (Fintype.card_fin m)
      have kp : k=(1/2 : SF m) := by
        change sc m (1/2:ℂ)=1/2
        rw [map_div₀,map_one,map_ofNat]
      have ep : sc m (param x c (reprAt x j)) = C-((m:SF m)-B.card)/2 := by
        simp only [param,repr_val,hz,if_true,map_sub,map_div₀,map_natCast,map_ofNat]
        change C - ((m-B.card : ℕ) : SF m)/2 = C-((m:SF m)-B.card)/2
        rw [Nat.cast_sub hcard]
      rw [ae0,if_pos hz]
      apply mul_left_cancel₀ ((tanChart x).coord_ne j)
      rw [←mul_assoc,mul_inv_cancel₀ ((tanChart x).coord_ne j),one_mul,hh,ep,kp]
      ring
    · rw [ae0,if_neg hz,zero_mul]
      change (∑ l ∈ fiberAt x j, si m (dirPS x j (dirPS x l f))) = 0
      rw [←map_sum,←map_sum,wave_translate x c hz,map_zero,map_zero]
  rw [tangentGen,eval_system _ (tanChart x).comm]
  change _ = _
  simp only [tanChart,chartOfDer,fieldDir_si,zero_smul,smul_eq_mul,zero_mul,zero_add]
  exact sub_eq_zero.mpr (system_balance x y v H k C (tanChart x).coord_inj pair group i)

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.ClassicalProps
open scoped X1Muir.IntScalars
variable {m : ℕ} {K : Type*} [Field K]

theorem constant_gen (f : ℂ →+* K) (x : Fin m → ℂ) (y : Fin m → K) (a c : ℂ) (i : Fin m) :
    coeffMap PowerSeries.constantCoeff (regularGen f x y a c i) = tangentGen f x y c i := by
  have hA (j : Fin m) : PowerSeries.constantCoeff (axisLift f x y j) = ae0 x y j := by
    simp [axisLift,ae0,const_poleLift]
  have hB (j : Fin m) : PowerSeries.constantCoeff (pairLift f x y i j)=be0 x y i j := by
    simp [pairLift,be0,const_poleLift,sub_eq_zero,f.injective.eq_iff]
  simp only [regularGen,tangentGen,systemOp,firstOrder,map_sub,map_add,map_sum,coeffMap_smul,map_mul,hA,hB,
    PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,mul_zero,zero_mul,zero_sub,uTwo,uOne,unitOp,
    coeffMap_single,map_one,half]

end
end X1Muir

namespace X1Muir
noncomputable section
open Finset OMA.S_arxiv_2005_06162
open scoped X1Muir.ClassicalProps
open scoped X1Muir.IntScalars
variable {m : ℕ} {K : Type*} [Field K]

theorem line_zero (f : ℂ →+* K) (x : Fin m → ℂ) (y : Fin m → K) :
    PowerSeries.constantCoeff.comp (lineVal f x y) = f.comp (MvPolynomial.eval x) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [lineVal]
  · intro i; simp [lineVal,const_line]

theorem top_spec (f : ℂ →+* K) (x : Fin m → ℂ) (y : Fin m → K) (P : Operator m) :
    coeffMap PowerSeries.constantCoeff (homogen (lineVal f x y) PowerSeries.X (order P) P) =
      ∑ α ∈ P.support.filter (fun α => wt α=order P),
        Finsupp.single α (f (MvPolynomial.eval x (P α))) := by
  have e : homogen (lineVal f x y) PowerSeries.X (order P) P =
      ∑ α ∈ P.support,Finsupp.single α (lineVal f x y (P α)*PowerSeries.X^(order P-wt α)) := rfl
  rw [e,map_sum,sum_filter]
  apply sum_congr rfl
  intro α hα
  have ev := RingHom.congr_fun (line_zero f x y) (P α)
  simp only [RingHom.comp_apply] at ev
  simp only [coeffMap_single,map_mul,map_pow,PowerSeries.constantCoeff_X,ev]
  by_cases h : wt α=order P
  · simp [h]
  · have hl : wt α < order P := lt_of_le_of_ne (Finset.le_sup (f := wt) hα) h
    simp [h,zero_pow (Nat.sub_ne_zero_of_lt hl)]

theorem tangent_relation (x : Fin m → ℂ) (a c : ℂ) (P : Operator m) (hp : InWeylClosure a c P) :
    ∑ α ∈ P.support.filter (fun α => wt α=order P),
      MvPowerSeries.C (MvPolynomial.eval x (P α)) * jet (fun i => dirPS x i) α (wave x c) = 0 := by
  let ch := tanChart x
  let f := sc m
  let φ := PowerSeries.constantCoeff (R := SF m)
  have reg := regular_membership ch f (fieldDir_const x) x a c P hp
  have h := map_ideal φ (fun i => timeD (ch.der i)) ch.der (fun i p => timeD_at0 (ch.der i) p)
    (regularGen f x ch.coord a c) reg
  rw [top_spec] at h
  simp only [φ,constant_gen] at h
  let D (i : Fin m) : SF m →+ SF m := (ch.der i).toAddMonoidHom
  have hl (i : Fin m) (z v : SF m) : D i (z • v) = ch.der i z • v + z • D i v := by
    change ch.der i (z*v)= ch.der i z * v + z * ch.der i v
    rw [Derivation.leibniz]; ring
  have he := ideal_ann ch.der D ch.comm hl _ (si m (wave x c)) (wave_ann x c) h
  change oper (fun i => D i) (si m (wave x c)) _ = 0 at he
  simp only [map_sum,oper,Finsupp.linearCombination_single,smul_eq_mul] at he
  apply (IsFractionRing.injective (PS m) (SF m))
  rw [map_sum,map_zero]
  convert he using 1
  apply sum_congr rfl
  intro α _
  rw [map_mul]
  exact congrArg (fun w => sc m (MvPolynomial.eval x (P α))*w)
    (jetL_intertwines (fun i => ⇑(dirPS x i)) (fun i => ⇑(D i)) (si m)
      (fun i v => (fieldDir_si x i v).symm) α (List.finRange m) (wave x c))

theorem whole (m : ℕ) (_ : 0 < m) (a c : ℂ) (hc : Admissible m c) (x ξ : Fin m → ℂ) :
    (∀ P : Operator m, InWeylClosure a c P → symbolValue P x ξ=0) ↔ InPartitionConormal x ξ := by
  refine ⟨upper_inclusion x ξ a c,?_⟩
  intro hξ P hp
  exact detect x ξ hξ c hc (P.support.filter (fun α => wt α=order P)) id
    (fun α => MvPolynomial.eval x (P α)) (order P) (fun _ ha => (mem_filter.mp ha).2)
    (tangent_relation x a c P hp)

end
end X1Muir

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_06162.main := by
  exact X1Muir.whole
