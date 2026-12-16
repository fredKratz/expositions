import OMAStatements.S_mo_374584

/-!
# The extremal permutation hit probability

David Harris posed the question on MathOverflow (https://mathoverflow.net/questions/374584).
The existing statement and independent written solution are in upstream PR 35684
(https://github.com/lefttosolve2/open-math-agents/pull/35684).
This formal proof derives the Heilmann–Lieb factorization by vertex deletion and the
needed Hoeffding comparison by smoothing Bernoulli probabilities. Factorial moments
control the approximation to the finite permutation law. A partial diagonal attains
the limiting Poisson tail even for arbitrary sequences of board sizes of a given density.
-/

namespace OMA.S_mo_374584
open Finset Polynomial Filter
open scoped Topology
noncomputable section

def nonattacking {n : ℕ} (s : Board n) : Prop := (s : Set (Fin n × Fin n)).Pairwise
  (fun x y => x.1≠y.1 ∧ x.2≠y.2)
def rooks {n : ℕ} (B : Board n) (k : ℕ) : ℕ := by
  classical exact ((B.powersetCard k).filter nonattacking).card
def rookPoly {n : ℕ} (B : Board n) : ℝ[X] :=
  ∑ k ∈ range (B.card+1), C (rooks B k : ℝ)*X^k
def bernPoly (ps : List ℝ) : ℝ[X] := (ps.map fun p => C (1-p) + C p*X).prod
def tailP (F : ℝ[X]) (r : ℕ) : ℝ := 1-∑ k ∈ range r, F.coeff k
def rookLaw {n : ℕ} (B : Board n) : ℝ[X] := (rookPoly B).comp (C ((n:ℝ)⁻¹)*(X-1))
def hits {n : ℕ} (B : Board n) (π : Equiv.Perm (Fin n)) : ℕ := (B.filter fun x => π x.1=x.2).card
def prob {n : ℕ} (B : Board n) (r : ℕ) : ℝ :=
  ((univ.filter fun π : Equiv.Perm (Fin n) => r≤hits B π).card:ℝ)/n.factorial
def diagonal (n : ℕ) (k : Fin (n+1)) : Board n :=
  (univ : Finset (Fin k.val)).image (fun i =>
    let j : Fin n := ⟨i.val,lt_of_lt_of_le i.isLt (Nat.le_of_lt_succ k.isLt)⟩
    (j,j))
def maximumProb (n : ℕ) (k : Fin (n+1)) (r : ℕ) : ℝ :=
  sSup {p : ℝ | ∃ B : Board n, B.card=k.val ∧ p=prob B r}
open scoped Classical
private lemma count_prescribed {α : Type*} [Fintype α] (p q : Set α)
    (e : p ≃ q) : Nat.card {σ : Equiv.Perm α // ∀ x : p, σ (x:α)=(e x:α)} =
      (Fintype.card α-Nat.card p).factorial := by
  classical
  let Y := {σ : Equiv.Perm α // ∀ x : p, σ (x:α)=(e x:α)}
  have mem (σ : Y) (x : α) : x∈p ↔ σ.val x∈q := by
    constructor
    · intro hx;rw [show σ.val x=(e ⟨x,hx⟩ : α) from σ.prop ⟨x,hx⟩];exact (e _).prop
    · intro hx
      obtain ⟨z,hz⟩ := e.surjective ⟨_,hx⟩
      have hy : σ.val (z:α)=σ.val x := (σ.prop z).trans (congrArg Subtype.val hz)
      exact σ.val.injective hy ▸ z.prop
  let f : ((↑pᶜ : Type _) ≃ (↑qᶜ : Type _)) ≃ Y :=
    { toFun := fun u => ⟨Equiv.subtypeCongr e u,fun x => by simp [Equiv.subtypeCongr]⟩
      invFun := fun σ => σ.val.subtypeEquiv (p:=fun x => x∈pᶜ) (q:=fun x=>x∈qᶜ) (fun x => not_congr (mem σ x))
      left_inv := fun u => by ext x; simp [Equiv.subtypeCongr]
      right_inv := fun σ => by
        apply Subtype.ext
        ext x
        by_cases hx:x∈p
        · simpa [Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos hx] using (σ.prop ⟨x,hx⟩).symm
        · simp [Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_neg hx] }
  have hh : Fintype.card (↑pᶜ : Type _)=Fintype.card (↑qᶜ : Type _) := by
    rw [Fintype.card_compl_set,Fintype.card_compl_set,Fintype.card_congr e]
  let eqv := Fintype.equivOfCardEq hh
  change Nat.card Y=_
  rw [←Nat.card_congr f,Nat.card_eq_fintype_card,Fintype.card_equiv eqv,Fintype.card_compl_set,Nat.card_eq_fintype_card]

private def extensions {n : ℕ} (s : Board n) : Finset (Equiv.Perm (Fin n)) := by
  classical exact Finset.univ.filter (fun σ => ∀ x∈s, σ x.1=x.2)

private lemma hits_nonattacking {n : ℕ} {s : Board n} (σ : Equiv.Perm (Fin n))
    (h : ∀ x∈s,σ x.1=x.2) : nonattacking s := by
  intro x hx y hy hne
  constructor
  · intro h1;exact hne (Prod.ext h1 ((h x hx).symm.trans ((congrArg σ h1).trans (h y hy))))
  · intro h2;exact hne (Prod.ext (σ.injective ((h x hx).trans (h2.trans (h y hy).symm))) h2)

private lemma ext_card {n : ℕ} (s : Board n) :
    (extensions s).card = if nonattacking s then (n-s.card).factorial else 0 := by
  classical
  split_ifs with hs
  · let u : s→Fin n := fun z=>z.val.1
    let v : s→Fin n := fun z=>z.val.2
    have hu : Function.Injective u := by
      intro x y h;by_contra hxy;exact (hs x.prop y.prop (fun hh => hxy (Subtype.ext hh))).1 h
    have hv : Function.Injective v := by
      intro x y h;by_contra hxy;exact (hs x.prop y.prop (fun hh => hxy (Subtype.ext hh))).2 h
    let eu := Equiv.ofInjective u hu
    let ev := Equiv.ofInjective v hv
    let e := eu.symm.trans ev
    have hiff (σ : Equiv.Perm (Fin n)) : σ ∈ extensions s ↔ ∀ x : Set.range u, σ (x:Fin n)=(e x:Fin n) := by
      simp only [extensions,mem_filter,mem_univ,true_and]
      constructor
      · intro h x;obtain ⟨z,rfl⟩ := eu.surjective x;simpa [e,eu,ev,u,v,Equiv.ofInjective_apply] using h z.val z.prop
      · intro h z hz
        let a : s := ⟨z,hz⟩
        have hh := h (eu a)
        change σ (eu a:Fin n)=(ev (eu.symm (eu a)):Fin n) at hh
        rw [eu.symm_apply_apply] at hh
        simpa [eu,ev,Equiv.ofInjective_apply,u,v,a] using hh
    let E := Equiv.subtypeEquivRight hiff
    have hh := count_prescribed (Set.range u) (Set.range v) e
    rw [←Nat.card_congr E] at hh
    have heuc : Nat.card (Set.range u)=s.card := (Nat.card_congr eu).symm.trans (by simp)
    rw [heuc] at hh
    simpa using hh
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro σ h
    exact hs (hits_nonattacking σ (Finset.mem_filter.mp h).2)

private lemma board_moment {n : ℕ} (B : Board n) (k : ℕ) :
    ∑ σ : Equiv.Perm (Fin n), (hits B σ).choose k = rooks B k*(n-k).factorial := by
  classical
  have hrow (σ : Equiv.Perm (Fin n)) :
      (hits B σ).choose k=∑ s∈B.powersetCard k,if σ∈extensions s then 1 else 0 := by
    let H := B.filter (fun x => σ x.1=x.2)
    have eq : H.powersetCard k=(B.powersetCard k).filter (fun s => σ∈extensions s) := by
      ext s
      simp only [Finset.mem_powersetCard,Finset.mem_filter,extensions,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨hs,hk⟩
        exact ⟨⟨hs.trans (Finset.filter_subset _ _),hk⟩,fun x hx => (Finset.mem_filter.mp (hs hx)).2⟩
      · rintro ⟨⟨hs,hk⟩,hp⟩
        exact ⟨fun x hx => Finset.mem_filter.mpr ⟨hs hx,hp x hx⟩,hk⟩
    change H.card.choose k=_
    rw [←Finset.card_powersetCard,eq,Finset.card_filter]
  simp_rw [hrow]
  rw [Finset.sum_comm]
  calc
    _ = ∑ s∈B.powersetCard k, (extensions s).card := by
        apply Finset.sum_congr rfl;intro s _
        rw [←Finset.card_filter];simp
    _ = ∑ s∈B.powersetCard k, (if nonattacking s then 1 else 0)*(n-k).factorial := by
        apply Finset.sum_congr rfl;intro s hs
        rw [ext_card,(Finset.mem_powersetCard.mp hs).2];split_ifs <;> simp
    _ = _ := by rw [←Finset.sum_mul,←Finset.card_filter];rfl

private def actualPGF {n : ℕ} (B : Board n) : ℝ[X] :=
  C ((n.factorial:ℝ)⁻¹) * (∑ σ : Equiv.Perm (Fin n), X^(hits B σ))
private lemma actual_tail {n : ℕ} (B : Board n) (r : ℕ) : prob B r=tailP (actualPGF B) r := by
  classical
  let L := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => hits B σ<r)
  have hcount : (∑ j∈range r, ∑ σ : Equiv.Perm (Fin n), if j=hits B σ then (1:ℝ) else 0)=L.card := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq',Finset.mem_range]
    simp [L]
  have htotal := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (p:=fun σ : Equiv.Perm (Fin n) => hits B σ<r)
  have hn : (0:ℝ)<n.factorial := by positivity
  have htot : (L.card:ℝ)+((univ.filter fun σ : Equiv.Perm (Fin n) => r ≤ hits B σ).card:ℝ)=n.factorial := by
    exact_mod_cast (by simpa [L,Fintype.card_perm] using htotal : L.card+((univ.filter fun σ : Equiv.Perm (Fin n) => r ≤ hits B σ).card)=n.factorial)
  unfold prob tailP actualPGF
  simp only [coeff_C_mul,finsetSum_coeff,coeff_X_pow]
  rw [←Finset.mul_sum,hcount]
  field_simp;linarith

private lemma pow_expansion (h m : ℕ) (hm : h ≤ m) :
    (X:ℝ[X])^h=∑ k∈range (m+1), C (h.choose k:ℝ)*(X-1)^k := by
  calc _=((X-1)+1)^h := by ring
       _=∑ k∈range (h+1),C (h.choose k:ℝ)*(X-1)^k := by rw [add_pow];simp [mul_comm]
       _=_ := by
         apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega))
         · intro x hx;have := Finset.mem_sdiff.mp hx
           have hlt : h<x := by have := this.2;simp only [Finset.mem_range,not_lt] at this;omega
           simp [Nat.choose_eq_zero_of_lt hlt]
         · simp

private lemma actual_expansion {n : ℕ} (B : Board n) :
    actualPGF B=∑ k∈range (B.card+1),
      C ((rooks B k:ℝ)*((n-k).factorial:ℝ)/(n.factorial:ℝ))*(X-1)^k := by
  classical
  have hbound (σ : Equiv.Perm (Fin n)) : hits B σ ≤ B.card := Finset.card_filter_le _ _
  unfold actualPGF
  simp_rw [fun σ => pow_expansion (hits B σ) B.card (hbound σ)]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [←Finset.sum_mul,←map_sum,←mul_assoc,←map_mul]
  congr 2
  have hh : ∑ σ : Equiv.Perm (Fin n), ((hits B σ).choose k:ℝ)=(rooks B k:ℝ)*((n-k).factorial:ℝ) := by exact_mod_cast board_moment B k
  rw [hh];ring

private lemma desc_loss {n : ℕ} (hn : 0<n) (k : ℕ) (hk : k ≤ n) :
    1-(n.descFactorial k:ℝ)/(n:ℝ)^k ≤ (k:ℝ)^2/n := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ n := by omega
    have h := ih hk'
    let q := (n.descFactorial k:ℝ)/(n:ℝ)^k
    have hq : q ≤ 1 := (div_le_one (by positivity : 0<(n:ℝ)^k)).mpr (by exact_mod_cast n.descFactorial_le_pow k)
    have he : (n.descFactorial (k+1):ℝ)/(n:ℝ)^(k+1)=q*(1-(k:ℝ)/n) := by
      rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hk',pow_succ]
      dsimp [q];field_simp
    rw [he,Nat.cast_add,Nat.cast_one]
    change 1-q ≤ _ at h
    have h1 := (le_div_iff₀ hn').mp h
    apply (le_div_iff₀ hn').mpr
    have heq : (1-q*(1-(k:ℝ)/n))*n=(1-q)*n+q*k := by field_simp;ring
    rw [heq]
    have hk0 : (0:ℝ) ≤ k := by positivity
    nlinarith only [h1,mul_le_mul_of_nonneg_right hq hk0,hk0]

private lemma weight_loss {n : ℕ} (hn : 0<n) (B : Board n) (hB : B.card ≤ n) (k : ℕ) (hk : k ≤ B.card) :
    |(rooks B k:ℝ)*((n-k).factorial:ℝ)/(n.factorial:ℝ) -
      (rooks B k:ℝ)*((n:ℝ)⁻¹)^k| ≤ (k:ℝ)^2/((n:ℝ)*(k.factorial:ℝ)) := by
  have hkn := hk.trans hB
  let d : ℝ := n.descFactorial k
  let t : ℝ := rooks B k
  have hd : 0<d := by dsimp [d];exact_mod_cast Nat.descFactorial_pos.mpr hkn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hnk : 0<(n:ℝ)^k := by positivity
  have hf : (0:ℝ)<k.factorial := by positivity
  have hnf : (0:ℝ)<n.factorial := by positivity
  have ht0 : 0 ≤ t := by dsimp [t];positivity
  have hfac : ((n-k).factorial:ℝ)*d=n.factorial := by dsimp [d];exact_mod_cast Nat.factorial_mul_descFactorial hkn
  have ratio : (t*((n-k).factorial:ℝ)/(n.factorial:ℝ))=t/d := by
    field_simp;linear_combination t*hfac
  have hchoose : rooks B k ≤ n.choose k :=
    (Finset.card_filter_le _ _).trans ((Finset.card_powersetCard k B).le.trans (Nat.choose_le_choose _ hB))
  have hd' : (k.factorial:ℝ)*t ≤ d := by
    change _ ≤ (n.descFactorial k:ℝ)
    rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
    dsimp [t];exact mul_le_mul_of_nonneg_left (by exact_mod_cast hchoose) hf.le
  have htd : t/d ≤ 1/(k.factorial:ℝ) := (div_le_div_iff₀ hd hf).mpr (by linarith)
  have hdle : d ≤ (n:ℝ)^k := by dsimp [d];exact_mod_cast n.descFactorial_le_pow k
  have hloss : 0 ≤ 1-d/(n:ℝ)^k := sub_nonneg.mpr ((div_le_one hnk).mpr hdle)
  have he : t/d-t*((n:ℝ)⁻¹)^k=t/d*(1-d/(n:ℝ)^k) := by rw [inv_pow];field_simp
  change |t*((n-k).factorial:ℝ)/n.factorial-t*((n:ℝ)⁻¹)^k| ≤ _
  rw [ratio,he,abs_of_nonneg (mul_nonneg (div_nonneg ht0 hd.le) hloss)]
  calc
    _ ≤ (1/(k.factorial:ℝ))*((k:ℝ)^2/n) := mul_le_mul htd (desc_loss hn k hkn) hloss (by positivity)
    _ = _ := by ring

private lemma rook_expansion {n : ℕ} (B : Board n) :
    rookLaw B = ∑ k∈range (B.card+1),C ((rooks B k:ℝ)*((n:ℝ)⁻¹)^k)*(X-1)^k := by
  classical
  simp only [rookLaw,rookPoly,Polynomial.sum_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,mul_pow,map_mul,map_pow,mul_assoc]

private lemma coeff_bound_rooks {n : ℕ} (hn : 0<n) (B : Board n) (hB : B.card ≤ n) (j : ℕ) :
    |(actualPGF B).coeff j-(rookLaw B).coeff j| ≤ Real.exp 8/n := by
  classical
  let s := range (B.card+1)
  let w := fun k => (rooks B k:ℝ)*((n-k).factorial:ℝ)/(n.factorial:ℝ)
  let v := fun k => (rooks B k:ℝ)*((n:ℝ)⁻¹)^k
  let c := fun k : ℕ => (((X:ℝ[X])-1)^k).coeff j
  have hc (k : ℕ) : |c k| ≤ (2:ℝ)^k := by
    dsimp [c]
    rw [show (X:ℝ[X])-1=X+C (-1:ℝ) by simp [sub_eq_add_neg],coeff_X_add_C_pow,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.choose_le_two_pow k j
  have hsum : (actualPGF B).coeff j-(rookLaw B).coeff j=∑ k∈s,(w k-v k)*c k := by
    rw [actual_expansion,rook_expansion]
    simp only [finsetSum_coeff,coeff_C_mul,←Finset.sum_sub_distrib,sub_mul,w,v,c,s]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hb (k : ℕ) (hk : k∈s) : |(w k-v k)*c k| ≤ ((8:ℝ)^k/k.factorial)/n := by
    have hk' : k ≤ B.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2 : (k:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast k.lt_two_pow_self.le
    have h8 : (k:ℝ)^2*(2:ℝ)^k ≤ (8:ℝ)^k :=
      calc _ ≤ ((2:ℝ)^k)^2 * 2^k := mul_le_mul_of_nonneg_right ((sq_le_sq₀ (by positivity) (by positivity)).mpr h2) (by positivity)
           _ = _ := by rw [sq,←mul_pow,←mul_pow];norm_num
    rw [abs_mul]
    calc
      _ ≤ ((k:ℝ)^2 / ((n:ℝ)*k.factorial))*2^k := mul_le_mul (weight_loss hn B hB k hk') (hc k) (abs_nonneg _) (by positivity)
      _ = ((k:ℝ)^2*2^k/k.factorial)/n := by ring
      _ ≤ _ := by gcongr
  rw [hsum]
  calc
    _ ≤ ∑ k∈s,|(w k-v k)*c k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k∈s,((8:ℝ)^k/k.factorial)/n := Finset.sum_le_sum hb
    _ ≤ _ := by rw [←Finset.sum_div];exact div_le_div_of_nonneg_right (Real.sum_le_exp_of_nonneg (by norm_num) _) hn'.le

lemma rook_approx (Bs : (n : ℕ) → Board n) (hB : ∀ n, (Bs n).card ≤ n) (r : ℕ) :
    Tendsto (fun n => prob (Bs n) r - tailP (rookLaw (Bs n)) r) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ((r:ℝ)*Real.exp 8)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero_norm' ?_ ht
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_eq_abs,actual_tail]
    unfold tailP
    rw [show 1-(∑ j∈range r,(actualPGF (Bs n)).coeff j)-(1-∑ j∈range r,(rookLaw (Bs n)).coeff j) =
        -∑ j∈range r,((actualPGF (Bs n)).coeff j-(rookLaw (Bs n)).coeff j) by rw [Finset.sum_sub_distrib];ring,abs_neg]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc _ ≤ ∑ _j∈range r, Real.exp 8/n := Finset.sum_le_sum fun j _ => coeff_bound_rooks hn (Bs n) (hB n) j
         _ = _ := by simp;ring

private def aFactor (p : ℝ) : ℝ[X] := C (1-p) + C p*X

private lemma abCons (p : ℝ) (l : List ℝ) :
    bernPoly (p::l) = aFactor p * bernPoly l := rfl

private lemma acZero (p : ℝ) (F : ℝ[X]) :
    (aFactor p * F).coeff 0 = (1-p) * F.coeff 0 := by
  simp only [aFactor, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero]

private lemma acSucc (p : ℝ) (F : ℝ[X]) (i : ℕ) :
    (aFactor p * F).coeff (i+1) = (1-p) * F.coeff (i+1) + p*F.coeff i := by
  simp only [aFactor, add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul]

private lemma acNonneg (l : List ℝ) (hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) (i : ℕ) :
    0 ≤ (bernPoly l).coeff i := by
  induction l generalizing i with
  | nil => simp [bernPoly, coeff_one]; split <;> norm_num
  | cons x l ih =>
    obtain ⟨h0,h1⟩ := hl x (by simp)
    have hr := ih (fun y hy => hl y (by simp [hy]))
    rw [abCons]
    cases i with
    | zero => rw [acZero]; exact mul_nonneg (sub_nonneg.mpr h1) (hr 0)
    | succ i =>
      rw [acSucc]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hr _)) (mul_nonneg h0 (hr _))

/-- Each success in the recursion is charged against the sum of the parameters. -/
private lemma acSlope (P : ℝ) (hP : P ≤ 1) (l : List ℝ)
    (hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ P) (j : ℕ) :
    ((j:ℝ)+1)*(1-P)*(bernPoly l).coeff (j+1) ≤ l.sum*(bernPoly l).coeff j := by
  induction l generalizing j with
  | nil => simp [bernPoly, coeff_one]
  | cons q l ih =>
    obtain ⟨hq,hqP⟩ := hl q (by simp)
    have htail : ∀ x ∈ l, 0≤x ∧ x≤P := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hn := acNonneg l (fun x hx => ⟨(htail x hx).1, (htail x hx).2.trans hP⟩)
    have hu := sub_nonneg.mpr (hqP.trans hP)
    simp only [List.sum_cons, abCons]
    cases j with
    | zero =>
      rw [acSucc, acZero]
      have h₁ := mul_le_mul_of_nonneg_left (ih htail 0) hu
      have h₂ := mul_le_mul_of_nonneg_right (sub_le_sub_left hqP 1) (mul_nonneg hq (hn 0))
      norm_num at h₁ ⊢
      nlinarith only [h₁,h₂]
    | succ j =>
      rw [acSucc, acSucc]
      have h₁ := mul_le_mul_of_nonneg_left (ih htail (j+1)) hu
      have h₂ := mul_le_mul_of_nonneg_left (ih htail j) hq
      have h₃ := mul_le_mul_of_nonneg_right (sub_le_sub_left hqP 1) (mul_nonneg hq (hn (j+1)))
      have h₄ := mul_nonneg (sq_nonneg q) (hn j)
      simp only [Nat.cast_succ] at h₁ ⊢
      nlinarith only [h₁,h₂,h₃,h₄]

private def aLow (F : ℝ[X]) (r : ℕ) : ℝ := ∑ i ∈ range r, F.coeff i

private lemma aLow_succ (F : ℝ[X]) (r : ℕ) : aLow F (r+1) = aLow F r + F.coeff r :=
  sum_range_succ _ _

private lemma aLow_factor (p : ℝ) (F : ℝ[X]) (r : ℕ) :
    aLow (aFactor p*F) (r+1) = aLow F (r+1) - p*F.coeff r := by
  induction r with
  | zero => rw [aLow_succ, aLow_succ, acZero]; simp [aLow]; ring
  | succ i ih => rw [aLow_succ _ (i+1), aLow_succ F (i+1), ih, acSucc]; ring

private lemma aPair (p q : ℝ) (l : List ℝ) (j : ℕ) :
    tailP (bernPoly (p::q::l)) (j+2) = tailP (bernPoly l) (j+2) +
      (p+q)*(bernPoly l).coeff (j+1) + p*q*((bernPoly l).coeff j-(bernPoly l).coeff (j+1)) := by
  change 1 - aLow _ _ = 1 - aLow _ _ + _ + _
  rw [abCons,abCons,aLow_factor,aLow_factor,acSucc]
  ring

private lemma aResidual (P : ℝ) (l : List ℝ) (hl : ∀ x ∈ l, 0≤x ∧ x≤P)
    (hP : P≤1) (hs : l.sum≤1-P) (j : ℕ) :
    (bernPoly l).coeff (j+1) ≤ (bernPoly l).coeff j := by
  have hn := acNonneg l (fun x hx => ⟨(hl x hx).1,(hl x hx).2.trans hP⟩)
  rcases hP.lt_or_eq with h|rfl
  · have ht := acSlope P h.le l hl j
    have h₁ := mul_le_mul_of_nonneg_right hs (hn j)
    have h₂ := mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j:ℝ))
      (mul_nonneg (sub_nonneg.mpr h.le) (hn (j+1)))
    exact (le_of_mul_le_mul_left (a := 1-P) (by nlinarith only [ht,h₁,h₂]) (by linarith))
  · have hz (x) (hx : x ∈ l) : x=0 := by
      have := List.single_le_sum (fun y hy => (hl y hy).1) x hx
      linarith [(hl x hx).1]
    have hb : bernPoly l = 1 := by
      rw [List.eq_replicate_of_mem hz]
      simp [bernPoly]
    rw [hb]
    simp [coeff_one]
    split <;> norm_num

private lemma aMeanSide (l : List ℝ) (m s : ℝ) (hs : s ≠ 0)
    (he : l.sum = l.length*m) (hh : ∀x∈l, 0 ≤ s *(x-m)) (x : ℝ) (hx : x∈l) : x=m := by
  have hsum (L : List ℝ) : (L.map (fun t => s*(t-m))).sum = s*(L.sum-L.length*m) := by
    induction L with
    | nil => simp
    | cons t L ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, ih]; ring
  have ha := List.single_le_sum (l := l.map (fun t => s*(t-m))) (by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    exact hh t ht) (s*(x-m)) (List.mem_map_of_mem (f:=fun t => s*(t-m)) hx)
  rw [hsum, he, sub_self, mul_zero] at ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp (le_antisymm ha (hh x hx))).resolve_left hs)

/-- Equalizing a largest parameter with one below the mean fixes one coordinate at a time. -/
private lemma aEqualCompare (m : ℝ) (j : ℕ) (l : List ℝ) (h : ∀x∈l, 0≤x)
    (hs : l.sum≤1) (hm : l.sum=l.length*m) :
    tailP (bernPoly l) (j+2) ≤ tailP (bernPoly (List.replicate l.length m)) (j+2) := by
  classical
  let count (L : List ℝ) := L.countP (fun x => decide (x ≠ m))
  generalize hec : count l = N
  induction N using Nat.strong_induction_on generalizing l with
  | h N ih =>
    by_cases he : ∀ x∈l, x=m
    · rw [← List.eq_replicate_of_mem he]
    have hup : ∃ x∈l, m<x := by
      by_contra! hh
      exact he (aMeanSide l m (-1) (by norm_num) hm (fun x hx => by linarith [hh x hx]))
    obtain ⟨q,hq,hqm⟩ : ∃ q∈l, q < m := by
      by_contra! hh
      exact he (aMeanSide l m 1 one_ne_zero hm (fun x hx => by linarith [hh x hx]))
    obtain ⟨u,hu,hum⟩ := hup
    have hne : l.toFinset.Nonempty := ⟨u,by simpa using hu⟩
    let p := l.toFinset.max' hne
    have hp : p ∈ l := List.mem_toFinset.mp (max'_mem _ _)
    have hmax (x) (hx : x∈l) : x ≤ p := le_max' _ _ (List.mem_toFinset.mpr hx)
    have hmp : m<p := hum.trans_le (hmax u hu)
    let rest := (l.erase p).erase q
    have hperm : l.Perm (p::q::rest) := (List.perm_cons_erase hp).trans
      ((List.perm_cons_erase ((List.mem_erase_of_ne (by linarith : q≠p)).mpr hq)).cons _)
    have hrest (x) (hx : x∈rest) : x∈l := hperm.mem_iff.mpr (by simp [hx])
    have hsum := hperm.sum_eq
    have hlen := hperm.length_eq
    simp only [List.sum_cons] at hsum
    have hsrest : 0≤rest.sum := List.sum_nonneg (fun x hx => h x (hrest x hx))
    let l' := m :: (p+q-m) :: rest
    have hlen' : l'.length=l.length := hlen.symm
    have hsum' : l'.sum=l.sum := by simp only [l',List.sum_cons]; linarith
    have hcount : count l' < N := by
      rw [← hec]
      change _ < l.countP _
      rw [hperm.countP_eq (fun x => decide (x≠m))]
      simp only [count,l', List.countP_cons, decide_eq_true_eq, ne_eq, not_true_eq_false,
        if_false, Nat.add_zero, if_pos hmp.ne', if_pos hqm.ne]
      split <;> omega
    have hnext := ih (count l') hcount l' (by
      intro x hx
      simp only [l', List.mem_cons] at hx
      rcases hx with rfl|rfl|hx
      · linarith [h q hq]
      · linarith [h q hq]
      · exact h x (hrest x hx)) (hsum' ▸ hs) (by rw [hsum',hlen',hm]) rfl
    rw [hlen'] at hnext
    apply le_trans _ hnext
    have hlpoly : bernPoly l = bernPoly (p::q::rest) := (hperm.map _).prod_eq
    rw [hlpoly, aPair, show l'=m::(p+q-m)::rest from rfl, aPair]
    have hco := aResidual p rest (fun x hx => ⟨h x (hrest x hx),hmax x (hrest x hx)⟩)
      (by linarith [h q hq]) (by linarith [h q hq]) j
    have hprod := mul_nonneg (mul_nonneg (sub_nonneg.mpr hmp.le) (sub_nonneg.mpr hqm.le))
      (sub_nonneg.mpr hco)
    linarith only [hprod]

private lemma aBinCoeff (n k : ℕ) (p : ℝ) :
    (bernPoly (List.replicate n p)).coeff k =
      (n.choose k : ℝ)*p^k*(1-p)^(n-k) := by
  have he : bernPoly (List.replicate n p) =
      (((X+C (1-p))^n : ℝ[X]).comp (C p*X)) := by
    simp only [bernPoly, List.map_replicate, List.prod_replicate, pow_comp,
      add_comp, X_comp, C_comp]
    rw [add_comm]
  rw [he,comp_C_mul_X_coeff,coeff_X_add_C_pow]
  ring

lemma binomial_tail_limit (a : ℝ) (r : ℕ) :
    Tendsto (fun n : ℕ => tailP (bernPoly (List.replicate n (a/n))) r) atTop
      (𝓝 (poissonTail a r)) := by
  have ha : Tendsto (fun n : ℕ => (n:ℝ)*(a/n)) atTop (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
    field_simp
  have ht := tendsto_finsetSum (range r) (fun k _ =>
    ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop (p:=fun n : ℕ => a/n) k ha)
  simpa only [tailP, poissonTail, aBinCoeff, mul_sum, ← mul_div_assoc] using
    (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub ht

lemma poisson_bound (ps : List ℝ) (h : ∀ p ∈ ps, 0≤p) (hs : ps.sum≤1)
    (r : ℕ) (hr : 2≤r) : tailP (bernPoly ps) r ≤ poissonTail ps.sum r := by
  obtain ⟨j,rfl⟩ : ∃ j, r=j+2 := ⟨r-2,by omega⟩
  apply ge_of_tendsto (binomial_tail_limit ps.sum (j+2))
  filter_upwards [eventually_ge_atTop ps.length,eventually_ge_atTop 1] with n hn hn'
  let l := ps ++ List.replicate (n-ps.length) (0:ℝ)
  have hlen : l.length=n := by simp [l, Nat.add_sub_of_le hn]
  have hsum : l.sum=ps.sum := by simp [l]
  have hp : bernPoly l = bernPoly ps := by simp [l, bernPoly]
  have hb := aEqualCompare (ps.sum / n) j l (by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact h x hx
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
      exact le_rfl) (hsum ▸ hs) (by
        rw [hsum, hlen]
        have hreal : (n:ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
        field_simp)
  simpa only [hp, hlen] using hb

open scoped Classical

private def placements {n : ℕ} (B : Board n) := B.powerset.filter nonattacking

private lemma mem_placements {n : ℕ} {B U : Board n} :
    U ∈ placements B ↔ U ⊆ B ∧ nonattacking U := by simp [placements]

private lemma placement_sum {n : ℕ} (B : Board n) :
    rookPoly B = ∑ U ∈ placements B, (X : ℝ[X])^U.card := by
  have hm (U : Board n) (hU : U ∈ placements B) : U.card ∈ range (B.card+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_placements.mp hU).1))
  rw [← sum_fiberwise_of_maps_to hm (fun U : Board n => (X : ℝ[X])^U.card),rookPoly]
  apply sum_congr rfl
  intro k _
  have hh : (placements B).filter (fun U => U.card=k) = (B.powersetCard k).filter nonattacking := by
    ext U
    simp only [mem_filter,mem_placements,mem_powersetCard]
    tauto
  calc
    _ = ∑ U ∈ (placements B).filter (fun U => U.card=k), (X : ℝ[X])^k := by
      rw [hh,sum_const,nsmul_eq_mul,rooks,map_natCast]
    _ = _ := sum_congr rfl (fun U hU => by rw [(mem_filter.mp hU).2])

private def kill {n : ℕ} (B : Board n) (e : Fin n × Fin n) :=
  B.filter (fun x => x.1≠e.1 ∧ x.2≠e.2)

private lemma cell_rec {n : ℕ} (B : Board n) (e : Fin n × Fin n) (he : e ∈ B) :
    rookPoly B = rookPoly (B.erase e) + X*rookPoly (kill B e) := by
  rw [placement_sum,placement_sum,placement_sum,mul_sum]
  have hno : (placements B).filter (fun U => e∉U) = placements (B.erase e) := by
    ext U
    simp only [mem_filter,mem_placements]
    constructor
    · rintro ⟨⟨hs,hn⟩,he⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun h => he (h ▸ hx),hs hx⟩,hn⟩
    · rintro ⟨hs,hn⟩
      exact ⟨⟨hs.trans (erase_subset _ _),hn⟩,fun he => notMem_erase e B (hs he)⟩
  rw [← hno,← sum_filter_add_sum_filter_not (placements B) (fun U => e∉U) (fun U => (X : ℝ[X])^U.card)]
  congr 1
  symm
  apply sum_nbij' (insert e) (fun U => U.erase e)
  · intro U hU
    obtain ⟨hB,hn⟩ := mem_placements.mp hU
    apply mem_filter.mpr
    refine ⟨mem_placements.mpr ⟨insert_subset he (hB.trans (filter_subset _ _)),?_⟩,by simp⟩
    intro x hx y hy hne
    change x∈insert e U at hx
    change y∈insert e U at hy
    rcases mem_insert.mp hx with hxe|hxU
    · subst x
      rcases mem_insert.mp hy with hye|hyU
      · exact (hne hye.symm).elim
      · obtain ⟨h1,h2⟩ := (mem_filter.mp (hB hyU)).2
        exact ⟨h1.symm,h2.symm⟩
    · rcases mem_insert.mp hy with hye|hyU
      · subst y; exact (mem_filter.mp (hB hxU)).2
      · exact hn hxU hyU hne
  · intro U hU
    obtain ⟨hU',hh⟩ := mem_filter.mp hU
    obtain ⟨hB,hn⟩ := mem_placements.mp hU'
    have heU : e∈U := by simpa using hh
    refine mem_placements.mpr ⟨?_,hn.mono (by exact_mod_cast erase_subset e U)⟩
    intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact mem_filter.mpr ⟨hB hx,hn hx heU hne⟩
  · intro U hU
    apply erase_insert
    intro hh
    exact (mem_filter.mp ((mem_placements.mp hU).1 hh)).2.1 rfl
  · intro U hU
    exact insert_erase (by simpa using (mem_filter.mp hU).2)
  · intro U hU
    have heU : e∉U := fun hh => (mem_filter.mp ((mem_placements.mp hU).1 hh)).2.1 rfl
    rw [card_insert_of_notMem heU,pow_succ,mul_comm]

private def key {n : ℕ} (p : Bool) (e : Fin n × Fin n) := if p then e.1 else e.2
private def without {n : ℕ} (B : Board n) (p : Bool) (a : Fin n) := B.filter (fun e => key p e ≠ a)
private def incident {n : ℕ} (B : Board n) (p : Bool) (a : Fin n) := B.filter (fun e => key p e = a)

private lemma kill_without {n : ℕ} (B : Board n) (e : Fin n × Fin n) (p : Bool) :
    kill B e = without (without B p (key p e)) (!p) (key (!p) e) := by
  ext x
  cases p <;> simp [kill,without,key,and_assoc,and_comm,and_left_comm]

private lemma vertex_rec {n : ℕ} (B : Board n) (p : Bool) (a : Fin n) :
    rookPoly B = rookPoly (without B p a) + X*(∑ e ∈ incident B p a, rookPoly (kill B e)) := by
  induction B using Finset.strongInductionOn
  rename_i B ih

  by_cases h : (incident B p a).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨heB,heq⟩ := mem_filter.mp he
    have hd : without (B.erase e) p a = without B p a := by
      ext x
      simp only [without,mem_filter,mem_erase]
      constructor
      · tauto
      · rintro ⟨hC,hx⟩; exact ⟨⟨fun eq => hx (eq ▸ heq),hC⟩,hx⟩
    have hi : incident (B.erase e) p a = (incident B p a).erase e := by
      ext x; simp only [incident,mem_filter,mem_erase]; tauto
    have hk (f : Fin n × Fin n) (hf : f ∈ (incident B p a).erase e) :
        kill (B.erase e) f = kill B f := by
      have hfq := (mem_filter.mp (mem_erase.mp hf).2).2
      ext x
      simp only [kill,mem_filter,mem_erase]
      constructor
      · tauto
      · rintro ⟨hB,h1,h2⟩
        refine ⟨⟨?_,hB⟩,h1,h2⟩
        rintro rfl
        cases p <;> simp [key] at heq hfq <;> grind
    rw [cell_rec B e heB,ih (B.erase e) (erase_ssubset heB),hd,hi,
      sum_congr rfl (fun f hf => congrArg rookPoly (hk f hf)),
      ← add_sum_erase _ _ he]
    ring
  · have hnil := not_nonempty_iff_eq_empty.mp h
    have hd : without B p a = B := by
      apply filter_true_of_mem
      intro e he heq
      exact h ⟨e,mem_filter.mpr ⟨he,heq⟩⟩
    simp [hnil,hd]

private def rz {n : ℕ} (B : Board n) (s : ℂ) := aeval ((s^2)⁻¹) (rookPoly B)

private lemma empty_filtered {n : ℕ} : ({∅} : Finset (Board n)).filter nonattacking = {∅} := by
  apply filter_true_of_mem
  intro U hU
  obtain rfl := mem_singleton.mp hU
  simp [nonattacking]

/-- The Heilmann–Lieb ratio recurrence for a board with a deleted row or column. -/
private lemma right_ratio {n : ℕ} (s : ℂ) (hs : 0<s.re) (B : Board n) :
    rz B s ≠ 0 ∧ ∀ (p : Bool) (a : Fin n), 0 < (s*rz B s / rz (without B p a) s).re := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  induction B using Finset.strongInductionOn
  rename_i B ih
  have active (p : Bool) (a : Fin n) (hh : (incident B p a).Nonempty) :
      0 < (s*rz B s / rz (without B p a) s).re := by
    let D := without B p a
    have hss : D ⊂ B := by
      obtain ⟨e,he⟩ := hh
      obtain ⟨heB,heq⟩ := mem_filter.mp he
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
      intro h
      exact (mem_filter.mp (show e∈D from h ▸ heB)).2 heq
    obtain ⟨hD,hR⟩ := ih D hss
    have hrec : rz B s = rz D s + (s^2)⁻¹ * ∑ e ∈ incident B p a, rz (kill B e) s := by
      simpa only [rz,map_add,map_mul,aeval_X,map_sum] using congrArg (aeval ((s^2)⁻¹)) (vertex_rec B p a)
    have rat : s*rz B s/rz D s =
        s + ∑ e ∈ incident B p a, (s*rz D s / rz (kill B e) s)⁻¹ := by
      rw [hrec]
      calc
        _ = s+(s*rz D s)⁻¹*(∑ e ∈ incident B p a, rz (kill B e) s) := by field_simp
        _ = _ := by simp only [mul_sum,div_eq_mul_inv,mul_inv_rev,inv_inv]; congr 1; apply sum_congr rfl; intros; ring
    change 0 < (s*rz B s/rz D s).re
    rw [rat,Complex.add_re,Complex.re_sum]
    apply add_pos_of_pos_of_nonneg hs
    apply sum_nonneg
    intro e he
    have heq := (mem_filter.mp he).2
    have hk : kill B e = without D (!p) (key (!p) e) := by rw [kill_without B e p,heq]
    rw [hk,Complex.inv_re]
    exact div_nonneg (hR _ _).le (Complex.normSq_nonneg _)
  have hB : rz B s ≠ 0 := by
    by_cases hn : B.Nonempty
    · obtain ⟨e,he⟩ := hn
      have H := active true (key true e) ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
      intro hz
      simp [hz] at H
    · rw [not_nonempty_iff_eq_empty.mp hn,rz,placement_sum]
      simp [placements,empty_filtered]
  refine ⟨hB,fun p a => ?_⟩
  by_cases hh : (incident B p a).Nonempty
  · exact active p a hh
  · have hd : without B p a = B := by
      apply filter_true_of_mem
      intro e he heq; exact hh ⟨e,mem_filter.mpr ⟨he,heq⟩⟩
    rwa [hd,mul_div_cancel_right₀ _ hB]

private lemma rook_zero_one {n : ℕ} (B : Board n) :
    (rookPoly B).coeff 0=1 ∧ (rookPoly B).coeff 1=(B.card:ℝ) := by
  have hz : rooks B 0=1 := by simp [rooks,powersetCard_zero,empty_filtered]
  have ho : rooks B 1=B.card := by
    unfold rooks
    rw [powersetCard_one,filter_true_of_mem]
    · simp
    · intro s hs
      obtain ⟨e,_,rfl⟩ := mem_map.mp hs
      simp [nonattacking]
  simp only [rookPoly,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  by_cases hB : B.card=0 <;> simp [hB,hz,ho,Nat.pos_of_ne_zero]

private lemma rook_negative_zeros {n : ℕ} (B : Board n) (z : ℂ) (hz : aeval z (rookPoly B)=0) :
    ∃ a : ℝ, a<0 ∧ z=(a:ℂ) := by
  have hz0 : z≠0 := by
    rintro rfl
    simp [aeval_def,eval₂_at_zero,(rook_zero_one B).1] at hz
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ (by decide : 0<2)
  have heq : (t^2)⁻¹=z := by rw [ht,inv_inv]
  have hr : t.re = 0 := by
    rcases lt_trichotomy t.re 0 with h|h|h
    · have hneg := (right_ratio (-t) (by simp [h]) B).1
      apply False.elim
      apply hneg
      simpa only [rz,neg_sq,heq] using hz
    · exact h
    · exact ((right_ratio t h B).1 (by simpa only [rz,heq] using hz)).elim
  have hi : t.im≠0 := by
    intro h
    have ht0 : t=0 := Complex.ext hr h
    simp [ht0] at heq
    exact hz0 heq.symm
  have hts : t^2=((-t.im^2:ℝ):ℂ) := by
    apply Complex.ext <;> simp [pow_two,Complex.mul_re,Complex.mul_im,hr]
  refine ⟨(-t.im^2)⁻¹,inv_lt_zero.mpr (neg_neg_of_pos (sq_pos_of_ne_zero hi)),?_⟩
  rw [← heq,hts,Complex.ofReal_inv]

private lemma negative_factors (P : ℝ[X]) (hc : P.coeff 0=1)
    (hroot : ∀ z : ℂ, aeval z P=0 → ∃ a : ℝ, a<0 ∧ z=(a:ℂ)) :
    ∃ ps : List ℝ, (∀ p∈ps, 0≤p) ∧ P=(ps.map fun p => 1+C p*X).prod := by
  induction hdegP : P.natDegree using Nat.strong_induction_on generalizing P with
  | h k ih =>
    by_cases hk : k=0
    · have hP := eq_C_of_natDegree_eq_zero (hdegP.trans hk)
      exact ⟨[],by simp,by simpa [hc] using hP⟩
    have hP : P≠0 := by rintro rfl; simp at hc
    have hd : (P.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
      rw [degree_map_eq_of_injective (algebraMap ℝ ℂ).injective,degree_eq_natDegree hP]
      exact_mod_cast (show P.natDegree≠0 from fun h => hk (hdegP.symm.trans h))
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root _ hd
    have hz' : aeval z P=0 := by rwa [← eval_map_algebraMap]
    obtain ⟨a,ha,rfl⟩ := hroot z hz'
    have haP : IsRoot P a := isRoot_of_aeval_algebraMap_eq_zero (S:=ℂ) hz'
    obtain ⟨G,hG⟩ := dvd_iff_isRoot.mpr haP
    have hG0 : G≠0 := by rintro rfl; simp [hG] at hP
    let p := -a⁻¹
    let Q := C (-a)*G
    have hp : 0<p := neg_pos.mpr (inv_lt_zero.mpr ha)
    have hca : (C p : ℝ[X])*C (-a)=1 := by
      rw [← C_mul]
      simp [p,ha.ne]
    have hmul : (1+C p*X)*C (-a) = X-C a := by
      calc
        _ = C (-a)+(C p*C (-a))*X := by ring
        _ = _ := by rw [hca]; simp; ring
    have hfac : P=(1+C p*X)*Q := by rw [hG,← hmul,mul_assoc]
    have hcQ : Q.coeff 0=1 := by simpa [hfac,mul_coeff_zero,coeff_C_mul_X] using hc
    have hdeg : Q.natDegree<k := by
      have hsub := congrArg natDegree hG
      rw [natDegree_mul (X_sub_C_ne_zero _) hG0,natDegree_X_sub_C] at hsub
      have hQ : Q.natDegree=G.natDegree := natDegree_C_mul (neg_ne_zero.mpr ha.ne) 
      omega
    obtain ⟨ps,hps,hQ⟩ := ih Q.natDegree hdeg Q hcQ (fun z hz => hroot z (by simp [hfac,hz])) rfl
    exact ⟨p::ps,by simpa [hp.le] using hps,by simpa [hQ] using hfac⟩

lemma rook_factor {n : ℕ} (B : Board n) : ∃ ps : List ℝ, (∀ p ∈ ps, 0≤p) ∧
    ps.sum = (B.card:ℝ) ∧ rookPoly B = (ps.map fun p => (1 : ℝ[X])+C p*X).prod := by
  obtain ⟨hz,ho⟩ := rook_zero_one B
  obtain ⟨ps,hps,hP⟩ := negative_factors (rookPoly B) hz (rook_negative_zeros B)
  have coeffs (l : List ℝ) : ((l.map fun p => (1:ℝ[X])+C p*X).prod.coeff 0)=1 ∧
      ((l.map fun p => (1:ℝ[X])+C p*X).prod.coeff 1)=l.sum := by
    induction l with
    | nil => simp [coeff_one]
    | cons x xs ih => simp [List.map_cons,mul_coeff_one,coeff_one,ih,add_comm]
  exact ⟨ps,hps,(coeffs ps).2.symm.trans (hP ▸ ho),hP⟩

end
end OMA.S_mo_374584

namespace OMA.S_mo_374584
open Finset Polynomial Filter
open scoped Topology
noncomputable section

private theorem diag_size (n : ℕ) (k : Fin (n+1)) : (diagonal n k).card=k.val := by
  unfold diagonal
  rw [card_image_of_injective]
  · simp
  · intro i j h
    exact Fin.ext (congrArg (fun x : Fin n × Fin n => x.1.val) h)

private theorem diag_poly (n : ℕ) (k : Fin (n+1)) : rookPoly (diagonal n k)=(X+1)^k.val := by
  classical
  have hxy {x : Fin n × Fin n} (hx : x∈diagonal n k) : x.1=x.2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rfl
  have hok {s : Board n} (hs : s ⊆ diagonal n k) : nonattacking s := by
    intro x hx y hy hne
    have h₁ := hxy (hs hx)
    have h₂ := hxy (hs hy)
    constructor <;> intro h <;> apply hne <;> apply Prod.ext <;> grind
  have count (j : ℕ) : rooks (diagonal n k) j=k.val.choose j := by
    unfold rooks
    rw [filter_eq_self.mpr (fun s hs => hok (mem_powersetCard.mp hs).1),card_powersetCard,diag_size]
  ext j
  simp only [rookPoly,diag_size,count,finsetSum_coeff,coeff_C_mul_X_pow,coeff_X_add_one_pow]
  by_cases hj : j≤k.val
  · simp [hj]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]

private theorem sub_density (q : ℕ → ℕ) {a : ℝ}
    (h : Tendsto (fun n => (q n : ℝ)/n) atTop (𝓝 a)) (i : ℕ) :
    Tendsto (fun n => ((q n-i:ℕ):ℝ)/n) atTop (𝓝 a) := by
  have lo : ∀ n : ℕ, (q n:ℝ)/n-(i:ℝ)/n≤((q n-i:ℕ):ℝ)/n := by
    intro n
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    by_cases hi : i≤q n
    · rw [Nat.cast_sub hi]
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]
      have hh : (q n : ℝ) ≤ i := by exact_mod_cast (le_of_not_ge hi)
      simp; linarith
  have hi : ∀ n : ℕ, ((q n-i:ℕ):ℝ)/n≤(q n:ℝ)/n :=
    fun n => div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le (q n) i) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using h.sub (tendsto_const_div_atTop_nhds_zero_nat (i:ℝ))) h lo hi

private theorem falling_limit (q : ℕ → ℕ) {a : ℝ}
    (h : Tendsto (fun n => (q n:ℝ)/n) atTop (𝓝 a)) (j : ℕ) :
    Tendsto (fun n => ((q n).choose j:ℝ)*(n:ℝ)⁻¹^j) atTop (𝓝 (a^j/(j.factorial:ℝ))) := by
  have hh := (tendsto_finsetProd (range j) fun i _ => sub_density q h i).div_const (j.factorial:ℝ)
  simp only [prod_const,card_range] at hh
  apply hh.congr' (Eventually.of_forall _)
  intro n
  rw [prod_div_distrib]
  simp only [prod_const,card_range, ←Nat.cast_prod, ←Nat.descFactorial_eq_prod_range,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hp : (j.factorial:ℝ)≠0 := by positivity
  field_simp
  ring

private theorem power_limit (q : ℕ → ℕ) {a : ℝ} (h : Tendsto (fun n => (q n:ℝ)/n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => (1-(n:ℝ)⁻¹)^(q n)) atTop (𝓝 (Real.exp (-a))) := by
  have hh : Tendsto (fun n : ℕ => (1-(n:ℝ)⁻¹)^n) atTop (𝓝 (Real.exp (-1))) := by
    simp only [sub_eq_add_neg]
    apply Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n : ℕ => -(n:ℝ)⁻¹)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [Nat.ne_zero_of_lt hn]
  have hh' := hh.rpow h (Or.inl (Real.exp_ne_zero _))
  rw [←Real.exp_mul] at hh'
  simp only [neg_one_mul] at hh'
  apply hh'.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hz : 0≤1-(n:ℝ)⁻¹ := by
    have hn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hn')
  rw [←Real.rpow_natCast_mul hz, mul_div_cancel₀ _ hp.ne',Real.rpow_natCast]
end
end OMA.S_mo_374584

namespace OMA.S_mo_374584
open Finset Polynomial Filter
open scoped Topology
noncomputable section

private theorem diag_coeff (n : ℕ) (k : Fin (n+1)) (j : ℕ) :
    (rookLaw (diagonal n k)).coeff j = (k.val.choose j:ℝ)*(n:ℝ)⁻¹^j*(1-(n:ℝ)⁻¹)^(k.val-j) := by
  let p := (n:ℝ)⁻¹
  have hm : rookLaw (diagonal n k) = ((X+C (1-p))^k.val).comp (C p*X) := by
    rw [rookLaw,diag_poly,pow_comp,pow_comp,add_comp,add_comp,X_comp,X_comp,C_comp,one_comp]
    congr 1
    dsimp [p]
    rw [map_sub,map_one]
    ring
  rw [hm,comp_C_mul_X_coeff,coeff_X_add_C_pow]
  dsimp [p]
  ring

private theorem sharp_law (q : (n : ℕ) → Fin (n+1)) {a : ℝ}
    (h : Tendsto (fun n => ((q n).val:ℝ)/n) atTop (𝓝 a)) (r : ℕ) :
    Tendsto (fun n => tailP (rookLaw (diagonal n (q n))) r) atTop (𝓝 (poissonTail a r)) := by
  have each (j : ℕ) : Tendsto (fun n => (rookLaw (diagonal n (q n))).coeff j) atTop
      (𝓝 (Real.exp (-a)*(a^j/(j.factorial:ℝ)))) := by
    simp only [diag_coeff,mul_comm (Real.exp _)]
    exact (falling_limit (fun n => (q n).val) h j).mul (power_limit (fun n => (q n).val-j) (sub_density _ h j))
  simpa only [tailP,poissonTail,mul_sum] using
    (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_finsetSum (range r) fun j _ => each j)

private theorem normalized_bern (ps : List ℝ) (p : ℝ) :
    ((ps.map fun b => (1 : ℝ[X])+C b*X).prod).comp (C p*(X-1)) =
      bernPoly (ps.map fun b => b*p) := by
  induction ps with
  | nil => simp [bernPoly]
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,mul_comp,add_comp,one_comp,C_comp,X_comp,ih]
    simp only [bernPoly,List.map_cons,List.prod_cons]
    congr 1
    rw [map_sub,map_one,map_mul]
    ring

private theorem normalized_bound {n : ℕ} (B : Board n) (hB : B.card≤n) (r : ℕ)
    (fac : ∃ ps : List ℝ, (∀ p ∈ ps, 0≤p) ∧ ps.sum=(B.card:ℝ) ∧
      rookPoly B=(ps.map fun p => (1:ℝ[X])+C p*X).prod)
    (pb : ∀ ps : List ℝ, (∀ p ∈ ps, 0≤p) → ps.sum≤1 → tailP (bernPoly ps) r≤poissonTail ps.sum r) :
    tailP (rookLaw B) r≤poissonTail ((B.card:ℝ)/n) r := by
  obtain ⟨ps,hpos,hs,hpoly⟩ := fac
  let qs := ps.map fun b => b*(n:ℝ)⁻¹
  have hsum : qs.sum=(B.card:ℝ)/n := by simp [qs,List.sum_map_mul_right,hs,div_eq_mul_inv]
  have hnon : ∀ q∈qs, 0≤q := by
    intro q hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact mul_nonneg (hpos b hb) (by positivity)
  have hle : qs.sum≤1 := by
    rw [hsum]
    rcases n with _|n
    · simp
    · apply (div_le_iff₀ (by positivity)).2
      simpa using (show (B.card:ℝ)≤(n+1:ℕ) by exact_mod_cast hB)
  rw [rookLaw,hpoly,normalized_bern,←hsum]
  exact pb qs hnon hle

private theorem maximum_witness (n : ℕ) (q : Fin (n+1)) (r : ℕ) :
    (∃ B : Board n, B.card=q.val ∧ maximumProb n q r=prob B r) ∧ prob (diagonal n q) r ≤ maximumProb n q r := by
  let S := {p : ℝ | ∃ B : Board n, B.card=q.val ∧ p=prob B r}
  have hmem : prob (diagonal n q) r∈S := ⟨_,diag_size _ _,rfl⟩
  have finite : S.Finite := (Set.finite_range (fun B : Board n => prob B r)).subset (by
    intro p hp
    obtain ⟨B,_,rfl⟩ := hp
    exact ⟨B,rfl⟩)
  exact ⟨(Set.nonempty_of_mem hmem).csSup_mem finite,le_csSup finite.bddAbove hmem⟩

private theorem extremal_limit (q : (n : ℕ) → Fin (n+1)) {a : ℝ} (r : ℕ)
    (h : Tendsto (fun n => ((q n).val:ℝ)/n) atTop (𝓝 a))
    (approx : ∀ Bs : (n : ℕ) → Board n, (∀ n, (Bs n).card≤n) →
       Tendsto (fun n => prob (Bs n) r - tailP (rookLaw (Bs n)) r) atTop (𝓝 0))
    (up : ∀ n (B : Board n), B.card≤n → tailP (rookLaw B) r≤poissonTail ((B.card:ℝ)/n) r) :
    Tendsto (fun n => maximumProb n (q n) r) atTop (𝓝 (poissonTail a r)) ∧
    Tendsto (fun n => prob (diagonal n (q n)) r) atTop (𝓝 (poissonTail a r)) := by
  have diag := approx (fun n => diagonal n (q n)) (fun n => by rw [diag_size]; exact Nat.le_of_lt_succ (q n).isLt)
  have hdiag : Tendsto (fun n => prob (diagonal n (q n)) r) atTop (𝓝 (poissonTail a r)) := by
    simpa using diag.add (sharp_law q h r)
  choose B hsize hm using fun n => (maximum_witness n (q n) r).1
  have hbound (n : ℕ) : (B n).card≤n := hsize n ▸ Nat.le_of_lt_succ (q n).isLt
  have hdiff := approx B hbound
  have hcon : Continuous (fun x : ℝ => poissonTail x r) := by unfold poissonTail; fun_prop
  have hupper := hdiff.add (hcon.continuousAt.tendsto.comp h)
  simp only [zero_add] at hupper
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hdiag hupper (fun n => (maximum_witness n (q n) r).2) ?_, hdiag⟩
  intro n
  dsimp only [Function.comp_apply]
  rw [hm n]
  have hup := up n (B n) (hbound n)
  rw [hsize n] at hup
  change prob (B n) r ≤ prob (B n) r-tailP (rookLaw (B n)) r+poissonTail _ r
  linarith
end
end OMA.S_mo_374584

namespace OMA.S_mo_374584
open Finset Polynomial Filter
open scoped Topology
noncomputable section

private lemma adapt_diagonal (n : ℕ) (k : Fin (n+1)) :
    partialDiagonal n k.val = diagonal n k := by
  classical
  ext x
  simp only [partialDiagonal, Finset.mem_filter, Finset.mem_univ, true_and, diagonal,
    Finset.mem_image]
  constructor
  · rintro ⟨h,hk⟩
    refine ⟨⟨x.1.val,hk⟩, ?_⟩
    exact Prod.ext rfl h
  · rintro ⟨i,rfl⟩
    exact ⟨rfl,i.isLt⟩

private lemma adapt_card (n : ℕ) (k : Fin (n+1)) : (diagonal n k).card=k.val := by
  classical
  unfold diagonal
  rw [card_image_of_injective]
  · simp
  · intro x y he
    exact Fin.ext (congrArg (fun z : Fin n × Fin n => z.1.val) he)

private lemma adapt_prob {n : ℕ} (A : Board n) (r : ℕ) :
    (goodCount n r A : ℝ) / (n.factorial : ℝ) = prob A r := rfl

private lemma adapt_max (n : ℕ) (k : Fin (n+1)) (r : ℕ) :
    maximumTail n k.val r = maximumProb n k r := by
  classical
  let S := (univ : Finset (Board n)).filter (fun B => B.card=k.val)
  have hmem (B : Board n) : B ∈ S ↔ B.card=k.val := by simp [S]
  have hs : S.Nonempty := ⟨diagonal n k,(hmem _).mpr (adapt_card n k)⟩
  obtain ⟨A,hA,hbest⟩ := S.exists_max_image (goodCount n r) hs
  have ha := (hmem A).mp hA
  let score (B : Board n) := if B.card=k.val then goodCount n r B else 0
  have htop : (univ : Finset (Board n)).sup score = goodCount n r A := by
    apply le_antisymm
    · refine Finset.sup_le ?_
      intro B _
      by_cases hB : B.card=k.val
      · simpa only [score, if_pos hB] using hbest B ((hmem B).mpr hB)
      · simp [score,hB]
    · simpa only [score, if_pos ha] using (Finset.le_sup (f:=score) (Finset.mem_univ A))
  have hgreat : IsGreatest {p : ℝ | ∃ B : Board n, B.card=k.val ∧ p=prob B r} (prob A r) := by
    refine ⟨⟨A,ha,rfl⟩, ?_⟩
    rintro p ⟨B,hB,rfl⟩
    rw [← adapt_prob, ← adapt_prob]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbest B ((hmem _).mpr hB)) (by positivity)
  change ((univ.sup score : ℕ) : ℝ) / (n.factorial : ℝ) = _
  rw [htop, adapt_prob, maximumProb, hgreat.csSup_eq]

lemma adapt_convergence (H : ∀ (q : (n : ℕ) → Fin (n+1)) (α : ℝ) (r : ℕ), 2≤r →
    Tendsto (fun n => ((q n).val:ℝ)/n) atTop (𝓝 α) →
    Tendsto (fun n => maximumProb n (q n) r) atTop (𝓝 (poissonTail α r)) ∧
    Tendsto (fun n => prob (diagonal n (q n)) r) atTop (𝓝 (poissonTail α r))) :
    type_of% @main := by
  intro α hα r hr
  let q (n : ℕ) : Fin (n+1) := ⟨⌊α*n⌋₊, Nat.lt_succ_of_le (by
    have ht : α*(n:ℝ) ≤ n := by nlinarith [mul_nonneg (sub_nonneg.mpr hα.2) (Nat.cast_nonneg n : (0:ℝ)≤n)]
    simpa using Nat.floor_mono ht)⟩
  have hq := (tendsto_nat_floor_mul_div_atTop hα.1).comp tendsto_natCast_atTop_atTop
  obtain ⟨hmax,hdiag⟩ := H q α r hr hq
  constructor
  · simpa only [← adapt_max, q] using hmax
  · simpa only [← adapt_diagonal, ← adapt_prob, q] using hdiag

end
end OMA.S_mo_374584

open OMA.S_mo_374584 in
theorem OMA.solution : type_of% @OMA.S_mo_374584.main := by
  apply adapt_convergence
  intro q a r hr h
  exact extremal_limit q r h (fun Bs hBs => rook_approx Bs hBs r)
    (fun _ B hB => normalized_bound B hB r (rook_factor B)
      (fun ps hp hs => poisson_bound ps hp hs r hr))
