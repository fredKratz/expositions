import OMAStatements.S_arxiv_2611_02191
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.List
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Fintype.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Prod
import Mathlib.Analysis.MeanInequalities



namespace DigraphCountResearch

open scoped BigOperators
open scoped Classical

/-- Counting all orders of the odd components pays for the inverse repair data.
The graph-theoretic construction must supply the injection, not merely a map. -/
theorem factorial_cancellation {I E A : Type*} [Fintype I] [Fintype E] [Fintype A]
    (t : ℕ)
    (f : I × Equiv.Perm (Fin (2*t)) → E × (Fin (2*t) → A) × (Fin t → Bool))
    (hf : Function.Injective f) :
    Fintype.card I * (2*t).factorial ≤
      Fintype.card E * Fintype.card A ^ (2*t) * 2^t := by
  have h := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,mul_assoc] using h

/-- The same estimate allows a different arc type for each repaired digraph. -/
theorem factorial_cancellation_dependent {I E : Type*} [Fintype I] [Fintype E]
    (A : E → Type*) [∀ e, Fintype (A e)] (a t : ℕ)
    (ha : ∀ e, Fintype.card (A e)=a)
    (f : I × Equiv.Perm (Fin (2*t)) →
      (Σ e : E, (Fin (2*t) → A e) × (Fin t → Bool)))
    (hf : Function.Injective f) :
    Fintype.card I * (2*t).factorial ≤
      Fintype.card E * a^(2*t) * 2^t := by
  have h := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,Fintype.card_sigma,
    ha,Finset.sum_const,mul_assoc] using h

/-- A switch toggles a finite set of entries. -/
def toggle {V : Type*} [DecidableEq V] (A : V → V → Bool)
    (s : Finset (V × V)) : V → V → Bool :=
  fun i j => if (i,j)∈s then !(A i j) else A i j

theorem toggle_involutive {V : Type*} [DecidableEq V] (s : Finset (V × V)) :
    Function.Involutive (fun A : V → V → Bool => toggle A s) := by
  intro A
  funext i j
  by_cases h : (i,j)∈s <;> simp [toggle,h]

theorem toggle_commute {V : Type*} [DecidableEq V] (s t : Finset (V × V))
    (A : V → V → Bool) : toggle (toggle A s) t=toggle (toggle A t) s := by
  funext i j
  by_cases hs : (i,j)∈s <;> by_cases ht : (i,j)∈t <;> simp [toggle,hs,ht]

def forward {V : Type*} [DecidableEq V] (A : V → V → Bool)
    (sets : List (Finset (V × V))) : V → V → Bool :=
  sets.foldl toggle A

theorem reverse_recovers {V : Type*} [DecidableEq V] (A : V → V → Bool)
    (sets : List (Finset (V × V))) :
    forward (forward A sets) sets.reverse=A := by
  induction sets generalizing A with
  | nil => rfl
  | cons s ss ih =>
    simp only [forward,List.foldl_cons,List.reverse_cons,List.foldl_append,List.foldl_nil]
    have h := ih (toggle A s)
    change toggle (forward (forward (toggle A s) ss) ss.reverse) s=A
    rw [h]
    exact toggle_involutive s A

/-- A permutation of an odd finite set preserves a Boolean colour somewhere. -/
theorem odd_card_same_colour {A : Type*} [Fintype A] (p : Equiv.Perm A)
    (colour : A → Bool) (hodd : Odd (Fintype.card A)) :
    ∃ a, colour (p a)=colour a := by
  classical
  by_contra h
  push_neg at h
  let f : A → ℕ := fun a => if colour a then 1 else 0
  have hp : (∑ a, f (p a))=∑ a, f a := Equiv.sum_comp p f
  have hpoint : ∀ a, f a+f (p a)=1 := by
    intro a
    have ha:=h a
    cases hc : colour a <;> cases hd : colour (p a) <;> simp_all [f]
  have hsum : (∑ a, f a)+(∑ a,f (p a))=Fintype.card A := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hpoint]
    simp
  rcases hodd with ⟨k,hk⟩
  omega

/-- The source/target permutations supplied by balance force compatible arcs
between any two odd arc sets, for an arbitrary Boolean cross-pair type. -/
theorem odd_arc_compatibility {A B V W : Type*} [Fintype A] [Fintype B]
    (p : Equiv.Perm A) (q : Equiv.Perm B)
    (s₁ t₁ : A → V) (s₂ t₂ : B → W)
    (hp : ∀ a, s₁ (p a)=t₁ a) (hq : ∀ b, s₂ (q b)=t₂ b)
    (cross : V → W → Bool) (hA : Odd (Fintype.card A)) (hB : Odd (Fintype.card B)) :
    ∃ a b, cross (s₁ a) (t₂ b)=cross (t₁ a) (s₂ b) := by
  have hcard : Odd (Fintype.card (A × B)) := by
    simpa only [Fintype.card_prod] using hA.mul hB
  obtain ⟨⟨a,b⟩,h⟩ := odd_card_same_colour (Equiv.prodCongr p q.symm)
    (fun ab : A × B => cross (s₁ ab.1) (t₂ ab.2)) hcard
  have hq' : t₂ (q.symm b)=s₂ b := by simpa using (hq (q.symm b)).symm
  change cross (s₁ (p a)) (t₂ (q.symm b))=cross (s₁ a) (t₂ b) at h
  rw [hp,hq'] at h
  exact ⟨a,b,h.symm⟩

theorem exists_transition {A V : Type*} [Fintype A] (source target : A → V)
    (h : ∀ v, Fintype.card {a // source a=v}=Fintype.card {a // target a=v}) :
    ∃ p : Equiv.Perm A, ∀ a, source (p a)=target a := by
  classical
  let e : ∀ v, {a // target a=v} ≃ {a // source a=v} :=
    fun v => Fintype.equivOfCardEq (h v).symm
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

/-- If a permutation changes a Boolean colour at only one point, it does not
change it there either. This will show that balanced oriented graphs have no bridges. -/
theorem no_single_colour_change {A : Type*} [Fintype A] (p : Equiv.Perm A)
    (colour : A → Bool) (a : A) (h : ∀ b, b≠a → colour (p b)=colour b) :
    colour (p a)=colour a := by
  classical
  let f : A → ℤ := fun a => if colour a then 1 else 0
  have hp : (∑ b, f (p b))=∑ b, f b := Equiv.sum_comp p f
  have hs : (∑ b, (f (p b)-f b))=0 := by rw [Finset.sum_sub_distrib,hp,sub_self]
  have he : (∑ b, (f (p b)-f b))=f (p a)-f a := by
    apply Finset.sum_eq_single a
    · intro b _ hba
      simp only [f,h b hba,sub_self]
    · simp
  rw [he] at hs
  have same := sub_eq_zero.mp hs
  cases ha : colour a <;> cases hb : colour (p a) <;> simp_all [f]

abbrev Arcs {V : Type*} (A : V → V → Bool) := {ij : V × V // A ij.1 ij.2=true}

noncomputable instance arcsFintype {V : Type*} [Fintype V] (A : V → V → Bool) :
    Fintype (Arcs A) := Fintype.ofFinite _

def source {V : Type*} {A : V → V → Bool} (e : Arcs A) : V := e.val.1
def target {V : Type*} {A : V → V → Bool} (e : Arcs A) : V := e.val.2

def outFiberEquiv {V : Type*} (A : V → V → Bool) (v : V) :
    {e : Arcs A // source e=v} ≃ {w : V // A v w=true} where
  toFun e := ⟨e.val.val.2,by
    rcases e with ⟨⟨⟨u,w⟩,h⟩,hu⟩
    change u=v at hu
    subst u
    exact h⟩
  invFun w := ⟨⟨(v,w.val),w.property⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨u,w⟩,h⟩,hu⟩
    change u=v at hu
    subst u
    rfl
  right_inv := by intro w; rfl

def inFiberEquiv {V : Type*} (A : V → V → Bool) (v : V) :
    {e : Arcs A // target e=v} ≃ {w : V // A w v=true} where
  toFun e := ⟨e.val.val.1,by
    rcases e with ⟨⟨⟨u,w⟩,h⟩,hw⟩
    change w=v at hw
    subst w
    exact h⟩
  invFun w := ⟨⟨(w.val,v),w.property⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨u,w⟩,h⟩,hw⟩
    change w=v at hw
    subst w
    rfl
  right_inv := by intro w; rfl

theorem balanced_transition {V : Type*} [Fintype V] (A : V → V → Bool)
    (h : ∀ v, Fintype.card {w // A v w=true}=Fintype.card {w // A w v=true}) :
    ∃ p : Equiv.Perm (Arcs A), ∀ e, source (p e)=target e := by
  classical
  apply exists_transition source target
  intro v
  rw [Fintype.card_congr (outFiberEquiv A v),Fintype.card_congr (inFiberEquiv A v),h v]

theorem arcs_card {V : Type*} [Fintype V] (A : V → V → Bool) :
    Fintype.card (Arcs A)=∑ v, Fintype.card {w // A v w=true} := by
  classical
  calc
    _ = Fintype.card (Σ v : V, {w : V // A v w=true}) :=
      Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun v w => A v w=true)
    _ = _ := Fintype.card_sigma

def withoutArc {A V : Type*} (s t : A → V) (e : A) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ a, a≠e ∧ s a=u ∧ t a=v

theorem withoutArc_reachable {A V : Type*} (s t : A → V) (e a : A) (ha : a≠e) :
    (withoutArc s t e).Reachable (s a) (t a) := by
  by_cases h : s a=t a
  · simpa only [h] using (SimpleGraph.Reachable.refl (G:=withoutArc s t e) (t a))
  · apply SimpleGraph.Adj.reachable
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨h,Or.inl ⟨a,ha,rfl,rfl⟩⟩

/-- Every arc of a finite balanced digraph has another undirected route
between its ends. The proof uses colour conservation under a transition. -/
theorem removed_arc_ends_reachable {A V : Type*} [Fintype A]
    (s t : A → V) (p : Equiv.Perm A) (hp : ∀ a, s (p a)=t a) (e : A) :
    (withoutArc s t e).Reachable (s e) (t e) := by
  classical
  by_contra hn
  let colour : V → Bool := fun v => decide ((withoutArc s t e).Reachable (s e) v)
  have hc : ∀ a, a≠e → colour (s a)=colour (t a) := by
    intro a ha
    have hreach := withoutArc_reachable s t e a ha
    have hiff : (withoutArc s t e).Reachable (s e) (s a) ↔
        (withoutArc s t e).Reachable (s e) (t a) :=
      ⟨fun h => h.trans hreach,fun h => h.trans hreach.symm⟩
    exact congrArg (fun P : Prop => decide P) (propext hiff)
  have single := no_single_colour_change p (fun a => colour (s a)) e (by
    intro a ha
    rw [hp,hc a ha])
  have ends : colour (t e)=colour (s e) := by simpa only [hp] using single
  have yes : colour (s e)=true := by simp [colour]
  have no : colour (t e)=false := by simp [colour,hn]
  rw [yes,no] at ends
  contradiction

theorem truncated_exp_bound (n : ℕ) (hn : 0<n) (B : ℝ) (hB : 0≤B) :
    (∑ q ∈ Finset.range (n+1), B^q/(q.factorial : ℝ)) ≤
      (1+B/(n : ℝ))^n * Real.exp (n : ℝ) := by
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have hr : 0≤B/(n : ℝ) := div_nonneg hB hnR.le
  have hbase : 1≤1+B/(n : ℝ) := by linarith
  calc
    _ ≤ ∑ q ∈ Finset.range (n+1),
        (1+B/(n : ℝ))^n * ((n : ℝ)^q/(q.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqn : q≤n := by have := Finset.mem_range.mp hq; omega
      have hpow : (B/(n : ℝ))^q≤(1+B/(n : ℝ))^n := by
        calc
          _ ≤ (1+B/(n : ℝ))^q := by gcongr; linarith
          _ ≤ _ := pow_le_pow_right₀ hbase hqn
      have hmul : (B/(n : ℝ))^q*(n : ℝ)^q=B^q := by
        rw [← mul_pow,div_mul_cancel₀ B hnR.ne']
      rw [← hmul]
      calc
        _ = (B/(n : ℝ))^q*((n : ℝ)^q/(q.factorial : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = (1+B/(n : ℝ))^n *
        (∑ q ∈ Finset.range (n+1), (n : ℝ)^q/(q.factorial : ℝ)) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.sum_le_exp_of_nonneg hnR.le (n+1)) (by positivity)

end DigraphCountResearch



namespace DigraphHolderResearch

open scoped BigOperators Classical

noncomputable def avg : (m : ℕ) → ((Fin m → Bool) → ℝ) → ℝ
  | 0,f => f Fin.elim0
  | m+1,f =>
      (avg m (fun x => f (Fin.cons false x))+avg m (fun x => f (Fin.cons true x)))/2

theorem avg_congr {m : ℕ} {f g : (Fin m → Bool) → ℝ} (h : ∀ x, f x=g x) :
    avg m f=avg m g := congrArg (avg m) (funext h)

theorem avg_nonneg (m : ℕ) (f : (Fin m → Bool) → ℝ) (h : ∀ x, 0≤f x) :
    0≤avg m f := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    exact div_nonneg (add_nonneg (ih _ (fun x => h _)) (ih _ (fun x => h _))) (by norm_num)

theorem avg_mono (m : ℕ) (f g : (Fin m → Bool) → ℝ) (h : ∀ x, f x≤g x) :
    avg m f≤avg m g := by
  induction m with
  | zero => exact h _
  | succ m ih =>
    exact div_le_div_of_nonneg_right
      (add_le_add (ih _ _ (fun x => h _)) (ih _ _ (fun x => h _))) (by norm_num)

theorem avg_add (m : ℕ) (f g : (Fin m → Bool) → ℝ) :
    avg m (fun x => f x+g x)=avg m f+avg m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [avg,ih];ring

theorem avg_div (m : ℕ) (f : (Fin m → Bool) → ℝ) (c : ℝ) :
    avg m (fun x => f x/c)=avg m f/c := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [avg,ih];ring

theorem two_factor_blend (a b c d : ℝ) :
    (a*c+b*d)/2 ≤ Real.sqrt ((a^2+b^2)/2)*Real.sqrt ((c^2+d^2)/2) := by
  have h : ((a*c+b*d)/2)^2≤((a^2+b^2)/2)*((c^2+d^2)/2) := by
    nlinarith [sq_nonneg (a*d-b*c)]
  simpa only [Real.sqrt_mul (by positivity : 0≤(a^2+b^2)/2)] using
    (Real.le_sqrt_of_sq_le h)

theorem product_blend {V : Type*} [Fintype V] (u w : V) (huw : u≠w)
    (a b : V → ℝ) (ha : ∀ v, 0≤a v)
    (same : ∀ v, v≠u → v≠w → a v=b v) :
    ((∏ v, a v)+(∏ v,b v))/2 ≤
      ∏ v, Real.sqrt ((a v^2+b v^2)/2) := by
  let s : Finset V := Finset.univ.erase u |>.erase w
  have hu : u∉insert w s := by simp [s,huw]
  have hw : w∉s := by simp [s]
  have hs : (Finset.univ : Finset V)=insert u (insert w s) := by
    ext v
    by_cases h₁ : v=u <;> by_cases h₂ : v=w <;> simp [s,h₁,h₂]
  have split_prod : ∀ f : V → ℝ, (∏ v,f v)=f u*(f w*(∏ v∈s,f v)) := by
    intro f
    calc
      _ = ∏ v∈insert u (insert w s),f v := congrArg (fun t : Finset V => ∏ v∈t,f v) hs
      _ = _ := by rw [Finset.prod_insert hu,Finset.prod_insert hw]
  have hsame : ∀ v∈s, a v=b v := by
    intro v hv
    have hmem:=Finset.mem_erase.mp hv
    have hmem' := Finset.mem_erase.mp hmem.2
    exact same v hmem'.1 hmem.1
  have rest_b : (∏ v∈s,b v)=∏ v∈s,a v := by
    exact Finset.prod_congr rfl (fun v hv => (hsame v hv).symm)
  have rest_sqrt : (∏ v∈s,Real.sqrt ((a v^2+b v^2)/2))=∏ v∈s,a v := by
    apply Finset.prod_congr rfl
    intro v hv
    rw [← hsame v hv]
    have h : (a v^2+a v^2)/2=a v^2 := by ring
    rw [h,Real.sqrt_sq (ha v)]
  rw [split_prod a,split_prod b,split_prod (fun v => Real.sqrt ((a v^2+b v^2)/2)),
    rest_b,rest_sqrt]
  have bound := mul_le_mul_of_nonneg_right (two_factor_blend (a u) (b u) (a w) (b w))
    (Finset.prod_nonneg (fun v _ => ha v) : 0≤∏ v∈s,a v)
  convert bound using 1 <;> first | ring | rfl

def Depends {m : ℕ} {V : Type*} (ends : Fin m → V × V)
    (f : V → (Fin m → Bool) → ℝ) : Prop :=
  ∀ v x y, (∀ e, v=(ends e).1 ∨ v=(ends e).2 → x e=y e) → f v x=f v y

/-- Finite Finner inequality when every independent bit enters exactly two
distinct vertex factors. This will bound the orientation/transition count. -/
theorem finite_graph_holder (m : ℕ) {V : Type*} [Fintype V]
    (ends : Fin m → V × V) (distinct : ∀ e, (ends e).1≠(ends e).2)
    (f : V → (Fin m → Bool) → ℝ) (hf : ∀ v x, 0≤f v x) (dep : Depends ends f) :
    avg m (fun x => ∏ v,f v x) ≤
      ∏ v,Real.sqrt (avg m (fun x => (f v x)^2)) := by
  induction m with
  | zero =>
    simp only [avg]
    apply Finset.prod_le_prod
    · intro v _
      exact hf v _
    · intro v _
      rw [Real.sqrt_sq (hf v _)]
  | succ m ih =>
    let f₀ : V → (Fin m → Bool) → ℝ := fun v x => f v (Fin.cons false x)
    let f₁ : V → (Fin m → Bool) → ℝ := fun v x => f v (Fin.cons true x)
    let g : V → (Fin m → Bool) → ℝ := fun v x => Real.sqrt ((f₀ v x^2+f₁ v x^2)/2)
    let rest : Fin m → V × V := fun e => ends e.succ
    have g_nonneg : ∀ v x, 0≤g v x := fun _ _ => Real.sqrt_nonneg _
    have g_dep : Depends rest g := by
      intro v x y hxy
      have hbit : ∀ b : Bool, f v (Fin.cons b x)=f v (Fin.cons b y) := by
        intro b
        apply dep
        intro e
        refine Fin.cases ?_ (fun i => ?_) e
        · intro _;rfl
        · intro he
          exact hxy i he
      dsimp [g,f₀,f₁]
      rw [hbit false,hbit true]
    have point : ∀ x, ((∏ v,f₀ v x)+(∏ v,f₁ v x))/2≤∏ v,g v x := by
      intro x
      apply product_blend (ends 0).1 (ends 0).2 (distinct 0) (fun v => f₀ v x) (fun v => f₁ v x)
        (fun v => hf v _)
      intro v h₀ h₁
      apply dep
      intro e
      refine Fin.cases ?_ (fun i => ?_) e
      · intro he
        exact False.elim (he.elim h₀ h₁)
      · intro _;rfl
    have compare : avg (m+1) (fun x => ∏ v,f v x) ≤ avg m (fun x => ∏ v,g v x) := by
      have h := avg_mono m _ _ point
      simpa only [avg_div,avg_add,avg,f₀,f₁] using h
    have norm_eq : ∀ v, avg m (fun x => g v x^2)=avg (m+1) (fun x => f v x^2) := by
      intro v
      calc
        _ = avg m (fun x => (f₀ v x^2+f₁ v x^2)/2) := by
          apply avg_congr
          intro x
          exact Real.sq_sqrt (by positivity)
        _ = _ := by rw [avg_div,avg_add];rfl
    calc
      _ ≤ avg m (fun x => ∏ v,g v x) := compare
      _ ≤ ∏ v,Real.sqrt (avg m (fun x => g v x^2)) :=
        ih rest (fun e => distinct e.succ) g g_nonneg g_dep
      _ = _ := by simp_rw [norm_eq]

theorem avg_eq_sum_div (m : ℕ) (f : (Fin m → Bool) → ℝ) :
    avg m f=(∑ x,f x)/(2 : ℝ)^m := by
  induction m with
  | zero =>
    simp only [avg,pow_zero,div_one,Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ m ih =>
    have split : (∑ x : Fin (m+1) → Bool,f x)=
        (∑ x : Fin m → Bool,f (Fin.cons false x))+
          ∑ x : Fin m → Bool,f (Fin.cons true x) := by
      simpa [Fintype.sum_prod_type,Fin.consEquiv,add_comm] using
        ((Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp f).symm
    rw [avg,ih,ih,split,pow_succ]
    ring

/-- A form with raw sums, suited to counting orientations. Each local square
norm already incorporates its incident-edge probability. -/
theorem finite_graph_sum_bound (m : ℕ) {V : Type*} [Fintype V]
    (ends : Fin m → V × V) (distinct : ∀ e, (ends e).1≠(ends e).2)
    (f : V → (Fin m → Bool) → ℝ) (hf : ∀ v x, 0≤f v x) (dep : Depends ends f)
    (c : V → ℕ) (hc : ∑ v,c v=m) (b : V → ℝ) (hb : ∀ v, 0≤b v)
    (local_bound : ∀ v, avg m (fun x => f v x^2)≤b v^2/(2 : ℝ)^(2*c v)) :
    (∑ x : Fin m → Bool, ∏ v,f v x)≤∏ v,b v := by
  have point : ∀ v, Real.sqrt (avg m (fun x => f v x^2))≤b v/(2 : ℝ)^(c v) := by
    intro v
    calc
      _ ≤ Real.sqrt (b v^2/(2 : ℝ)^(2*c v)) := Real.sqrt_le_sqrt (local_bound v)
      _ = _ := by
        have hp : (2 : ℝ)^(2*c v)=((2 : ℝ)^(c v))^2 := by rw [Nat.mul_comm,pow_mul]
        rw [hp,← div_pow,Real.sqrt_sq (div_nonneg (hb v) (by positivity))]
  have bound : avg m (fun x => ∏ v,f v x)≤(∏ v,b v)/(2 : ℝ)^m := by
    calc
      _ ≤ ∏ v,Real.sqrt (avg m (fun x => f v x^2)) := finite_graph_holder m ends distinct f hf dep
      _ ≤ ∏ v,b v/(2 : ℝ)^(c v) :=
        Finset.prod_le_prod (fun v _ => Real.sqrt_nonneg _) (fun v _ => point v)
      _ = _ := by rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,hc]
  rw [avg_eq_sum_div] at bound
  exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ)<2^m)).mp bound

theorem finite_graph_sum_bound_degrees (m : ℕ) {V : Type*} [Fintype V]
    (ends : Fin m → V × V) (distinct : ∀ e, (ends e).1≠(ends e).2)
    (f : V → (Fin m → Bool) → ℝ) (hf : ∀ v x, 0≤f v x) (dep : Depends ends f)
    (k : V → ℕ) (hk : ∑ v,k v=2*m) (b : V → ℝ) (hb : ∀ v, 0≤b v)
    (local_bound : ∀ v, avg m (fun x => f v x^2)≤b v^2/(2 : ℝ)^(k v)) :
    (∑ x : Fin m → Bool, ∏ v,f v x)≤∏ v,b v := by
  have htwo : Real.sqrt 2^2=(2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hs : ∀ q : ℕ,(2 : ℝ)^q=(Real.sqrt 2^q)^2 := by
    intro q
    rw [← pow_mul,Nat.mul_comm q 2,pow_mul,htwo]
  have point : ∀ v,Real.sqrt (avg m (fun x => f v x^2))≤b v/Real.sqrt 2^(k v) := by
    intro v
    calc
      _ ≤ Real.sqrt (b v^2/(2 : ℝ)^(k v)) := Real.sqrt_le_sqrt (local_bound v)
      _ = _ := by rw [hs,← div_pow,Real.sqrt_sq (div_nonneg (hb v) (by positivity))]
  have bound : avg m (fun x => ∏ v,f v x)≤(∏ v,b v)/(2 : ℝ)^m := by
    calc
      _ ≤ ∏ v,Real.sqrt (avg m (fun x => f v x^2)) := finite_graph_holder m ends distinct f hf dep
      _ ≤ ∏ v,b v/Real.sqrt 2^(k v) :=
        Finset.prod_le_prod (fun v _ => Real.sqrt_nonneg _) (fun v _ => point v)
      _ = _ := by
        rw [Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum,hk,pow_mul,htwo]
  rw [avg_eq_sum_div] at bound
  exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ)<2^m)).mp bound

end DigraphHolderResearch



namespace DigraphEulerResearch

open scoped Classical

def Runs {A V : Type*} (s t : A → V) : List A → V → V → Prop
  | [],r,z => r=z
  | a::l,r,z => s a=r ∧ Runs s t l (t a) z

noncomputable def Count {A V : Type*} (f : A → V) (v : V) (l : List A) : ℕ :=
  (l.filter fun a => decide (f a=v)).length

theorem count_cons {A V : Type*} (f : A → V) (v : V) (a : A) (l : List A) :
    Count f v (a::l)=Count f v l+(if v=f a then 1 else 0) := by
  by_cases h : v=f a <;> simp [Count,h,eq_comm]

theorem runs_append {A V : Type*} (s t : A → V) (l : List A) (r : V) (a : A)
    (h : Runs s t l r (s a)) : Runs s t (l++[a]) r (t a) := by
  induction l generalizing r with
  | nil => simpa [Runs] using h.symm
  | cons b l ih => exact ⟨h.1,ih (t b) h.2⟩

theorem runs_flow {A V : Type*} (s t : A → V) (l : List A) (r z : V)
    (h : Runs s t l r z) :
    ∀ v, Count s v l+(if v=z then 1 else 0)=Count t v l+(if v=r then 1 else 0) := by
  induction l generalizing r with
  | nil => intro v;rcases h with rfl;simp [Count]
  | cons a l ih =>
    intro v
    obtain ⟨hs,hr⟩:=h
    have hf := ih (t a) hr v
    rw [count_cons,count_cons,← hs]
    omega

def Prefix {A V : Type*} (s t : A → V) (orders : V → List A)
    (root : V) (l : List A) (last : V) : Prop :=
  l.Nodup ∧ Runs s t l root last ∧
    ∀ v, (l.filter fun a => decide (s a=v)).IsPrefix (orders v)

theorem prefix_nil {A V : Type*} (s t : A → V) (orders : V → List A) (root : V) :
    Prefix s t orders root [] root := by
  refine ⟨by simp,rfl,?_⟩
  intro v
  exact ⟨orders v,by simp⟩

theorem prefix_extend {A V : Type*} (s t : A → V) (orders : V → List A)
    (orders_nd : ∀ v, (orders v).Nodup)
    (orders_mem : ∀ v a, a∈orders v ↔ s a=v)
    (root last : V) (l : List A) (hl : Prefix s t orders root l last)
    (missing : ∃ a, s a=last ∧ a∉l) :
    ∃ a, a∉l ∧ Prefix s t orders root (l++[a]) (t a) := by
  obtain ⟨unused,hu,hun⟩:=missing
  obtain ⟨tail,htail⟩:=hl.2.2 last
  cases tail with
  | nil =>
    have huord : unused∈orders last := (orders_mem last unused).mpr hu
    rw [← htail] at huord
    simp only [List.append_nil,List.mem_filter,decide_eq_true_eq] at huord
    exact (hun huord.1).elim
  | cons a tail =>
    have haord : a∈orders last := by rw [← htail];simp
    have has : s a=last := (orders_mem last a).mp haord
    have hand : a∉l := by
      intro hal
      have hf : a∈l.filter (fun e => decide (s e=last)) := by simp [hal,has]
      have hd := orders_nd last
      rw [← htail] at hd
      exact (List.nodup_append.mp hd).2.2 a hf a (by simp) rfl
    refine ⟨a,hand,?_,?_,?_⟩
    · apply List.nodup_append.mpr
      refine ⟨hl.1,by simp,?_⟩
      intro x hx y hy hxy
      have hya : y=a := List.mem_singleton.mp hy
      subst y
      subst x
      exact hand hx
    · apply runs_append
      simpa only [has] using hl.2.1
    · intro v
      by_cases hv : v=last
      · subst v
        refine ⟨tail,?_⟩
        simpa [List.filter_append,has,List.append_assoc] using htail
      · have hav : s a≠v := by simpa [has,eq_comm] using hv
        simpa [List.filter_append,hav] using hl.2.2 v

theorem maximal_prefix {A V : Type*} [Fintype A] (s t : A → V)
    (orders : V → List A) (orders_nd : ∀ v, (orders v).Nodup)
    (orders_mem : ∀ v a, a∈orders v ↔ s a=v) (root : V) :
    ∃ (l : List A) (last : V), Prefix s t orders root l last ∧
      ∀ a, s a=last → a∈l := by
  classical
  let P : ℕ → Prop := fun k => ∃ (l : List A) (last : V), l.length=k ∧ Prefix s t orders root l last
  have pzero : P 0 := ⟨[],root,rfl,prefix_nil s t orders root⟩
  obtain ⟨l,last,hlen,hl⟩:=Nat.findGreatest_spec (Nat.zero_le (Fintype.card A)) pzero
  refine ⟨l,last,hl,?_⟩
  intro a ha
  by_contra han
  obtain ⟨b,hbn,hnew⟩:=prefix_extend s t orders orders_nd orders_mem root last l hl ⟨a,ha,han⟩
  have hlen' : (l++[b]).length≤Fintype.card A := hnew.1.length_le_card
  have pg : P (l++[b]).length := ⟨l++[b],t b,rfl,hnew⟩
  have hmax := Nat.le_findGreatest hlen' pg
  simp only [List.length_append,List.length_singleton] at hmax
  omega

theorem source_count_full {A V : Type*} (s t : A → V) (orders : V → List A)
    (orders_nd : ∀ v, (orders v).Nodup)
    (orders_mem : ∀ v a, a∈orders v ↔ s a=v)
    (root last v : V) (l : List A) (hl : Prefix s t orders root l last)
    (full : ∀ a, s a=v → a∈l) : Count s v l=(orders v).length := by
  have hmem : ∀ a, a∈l.filter (fun a => decide (s a=v)) ↔ a∈orders v := by
    intro a
    simp only [List.mem_filter,decide_eq_true_eq,orders_mem]
    exact ⟨And.right,fun h => ⟨full a h,h⟩⟩
  exact ((List.perm_ext_iff_of_nodup (hl.1.filter _) (orders_nd v)).mpr hmem).length_eq

theorem target_count_le {A V : Type*} (s t : A → V) (p : Equiv.Perm A)
    (hp : ∀ a, s (p a)=t a) (orders : V → List A)
    (orders_nd : ∀ v, (orders v).Nodup)
    (orders_mem : ∀ v a, a∈orders v ↔ s a=v)
    (l : List A) (hn : l.Nodup) (v : V) : Count t v l≤(orders v).length := by
  let f := (l.filter (fun a => decide (t a=v))).map p
  have hfnd : f.Nodup := (hn.filter _).map p.injective
  have hsub : f.toFinset⊆(orders v).toFinset := by
    intro a ha
    change a∈((l.filter (fun a => decide (t a=v))).map p).toFinset at ha
    simp only [List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq] at ha
    obtain ⟨b,⟨_,hb⟩,rfl⟩:=ha
    exact List.mem_toFinset.mpr ((orders_mem v (p b)).mpr ((hp b).trans hb))
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hfnd,List.toFinset_card_of_nodup (orders_nd v)] at hcard
  simpa [f,Count] using hcard

theorem maximal_prefix_closed {A V : Type*} (s t : A → V) (p : Equiv.Perm A)
    (hp : ∀ a, s (p a)=t a) (orders : V → List A)
    (orders_nd : ∀ v, (orders v).Nodup)
    (orders_mem : ∀ v a, a∈orders v ↔ s a=v)
    (root last : V) (l : List A) (hl : Prefix s t orders root l last)
    (full : ∀ a, s a=last → a∈l) : last=root := by
  have hsrc := source_count_full s t orders orders_nd orders_mem root last last l hl full
  have htgt := target_count_le s t p hp orders orders_nd orders_mem l hl.1 last
  have hflow := runs_flow s t l root last hl.2.1 last
  by_contra hne
  have hflow' : Count s last l+1=Count t last l := by simpa only [ite_true,if_neg hne,Nat.add_zero] using hflow
  omega

theorem target_count_lt_of_missing {A V : Type*} (s t : A → V) (p : Equiv.Perm A)
    (hp : ∀ a, s (p a)=t a) (orders : V → List A)
    (orders_nd : ∀ v, (orders v).Nodup)
    (orders_mem : ∀ v a, a∈orders v ↔ s a=v)
    (l : List A) (hn : l.Nodup) (e : A) (he : e∉l) :
    Count t (t e) l<(orders (t e)).length := by
  let f := (l.filter (fun a => decide (t a=t e))).map p
  have hfnd : f.Nodup := (hn.filter _).map p.injective
  have hsub : f.toFinset⊆(orders (t e)).toFinset := by
    intro a ha
    change a∈((l.filter (fun a => decide (t a=t e))).map p).toFinset at ha
    simp only [List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq] at ha
    obtain ⟨b,⟨_,hb⟩,rfl⟩:=ha
    exact List.mem_toFinset.mpr ((orders_mem (t e) (p b)).mpr ((hp b).trans hb))
  have hpe : p e∈(orders (t e)).toFinset :=
    List.mem_toFinset.mpr ((orders_mem (t e) (p e)).mpr (hp e))
  have hnot : p e∉f.toFinset := by
    intro h
    change p e∈((l.filter (fun a => decide (t a=t e))).map p).toFinset at h
    simp only [List.mem_toFinset,List.mem_map,List.mem_filter,decide_eq_true_eq] at h
    obtain ⟨a,⟨hal,_⟩,ha⟩:=h
    exact he (p.injective ha ▸ hal)
  have hproper : f.toFinset⊂(orders (t e)).toFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
    intro h
    exact hnot (h.symm ▸ hpe)
  have hcard := Finset.card_lt_card hproper
  rw [List.toFinset_card_of_nodup hfnd,List.toFinset_card_of_nodup (orders_nd (t e))] at hcard
  simpa [f,Count] using hcard

theorem missing_target_has_missing_source {A V : Type*} (s t : A → V) (p : Equiv.Perm A)
    (hp : ∀ a, s (p a)=t a) (orders : V → List A)
    (orders_nd : ∀ v, (orders v).Nodup)
    (orders_mem : ∀ v a, a∈orders v ↔ s a=v)
    (root : V) (l : List A) (hl : Prefix s t orders root l root)
    (e : A) (he : e∉l) : ∃ a, s a=t e ∧ a∉l := by
  by_contra h
  push Not at h
  have full := source_count_full s t orders orders_nd orders_mem root root (t e) l hl h
  have missing := target_count_lt_of_missing s t p hp orders orders_nd orders_mem l hl.1 e he
  have flow := runs_flow s t l root root hl.2.1 (t e)
  omega

theorem last_exit_missing {A V : Type*} (s t : A → V) (orders : V → List A)
    (orders_nd : ∀ v, (orders v).Nodup)
    (orders_mem : ∀ v a, a∈orders v ↔ s a=v)
    (root last v : V) (l : List A) (hl : Prefix s t orders root l last)
    (e : A) (he : (orders v).getLast?=some e)
    (missing : ∃ a, s a=v ∧ a∉l) : e∉l := by
  intro hel
  have hemem : e∈orders v := List.mem_of_getLast? he
  have hes : s e=v := (orders_mem v e).mp hemem
  have henil : orders v≠[] := List.ne_nil_of_mem hemem
  have hlast : (orders v).getLast henil=e := by
    simpa only [List.getLast?_eq_some_getLast henil,Option.some.injEq] using he
  have hef : (orders v).getLast henil∈l.filter (fun a => decide (s a=v)) := by
    rw [hlast]
    simp [hel,hes]
  have hfull := List.Nodup.eq_of_getLast_mem_of_prefix (hl.2.2 v) hef (orders_nd v)
  obtain ⟨a,has,han⟩:=missing
  have ham : a∈orders v := (orders_mem v a).mpr has
  rw [← hfull] at ham
  exact han (List.mem_filter.mp ham).1

/-- The last-exit-tree part of BEST: every prescribed set of local orders
is realized by a complete Euler tour when last exits decrease a height. -/
theorem ordered_euler_tour_exists {A V : Type*} [Fintype A]
    (s t : A → V) (p : Equiv.Perm A) (hp : ∀ a, s (p a)=t a)
    (orders : V → List A) (orders_nd : ∀ v, (orders v).Nodup)
    (orders_mem : ∀ v a, a∈orders v ↔ s a=v)
    (root : V) (height : V → ℕ)
    (last_exit : ∀ v, v≠root → ∃ e, (orders v).getLast?=some e ∧ height (t e)<height v) :
    ∃ l : List A, l.Nodup ∧ Runs s t l root root ∧
      (∀ v, l.filter (fun a => decide (s a=v))=orders v) ∧ ∀ a, a∈l := by
  obtain ⟨l,last,hl,hfull⟩:=maximal_prefix s t orders orders_nd orders_mem root
  have hclosed := maximal_prefix_closed s t p hp orders orders_nd orders_mem root last l hl hfull
  subst last
  have cover : ∀ a, a∈l := by
    by_contra hn
    push Not at hn
    obtain ⟨a,ha⟩:=hn
    let U : V → Prop := fun v => ∃ b, s b=v ∧ b∉l
    have hex : ∃ k : ℕ, ∃ v : V, U v ∧ height v=k :=
      ⟨height (s a),s a,⟨a,rfl,ha⟩,rfl⟩
    obtain ⟨v,hv,hheight⟩:=Nat.find_spec hex
    have hvroot : v≠root := by
      intro h
      obtain ⟨b,hs,hn⟩:=hv
      exact hn (hfull b (hs.trans h))
    obtain ⟨e,helast,helower⟩:=last_exit v hvroot
    have henot := last_exit_missing s t orders orders_nd orders_mem root root v l hl e helast hv
    have next := missing_target_has_missing_source s t p hp orders orders_nd orders_mem root l hl e henot
    have hmin := Nat.find_min' hex ⟨t e,next,rfl⟩
    omega
  refine ⟨l,hl.1,hl.2.1,?_,cover⟩
  intro v
  apply (hl.2.2 v).eq_of_length
  exact source_count_full s t orders orders_nd orders_mem root root v l hl (fun a _ => cover a)

theorem runs_last {A V : Type*} (s t : A → V) (l : List A) (r z : V)
    (h : Runs s t l r z) (hn : l≠[]) : t (l.getLast hn)=z := by
  induction l generalizing r with
  | nil => exact (hn rfl).elim
  | cons a l ih =>
    cases l with
    | nil => exact h.2
    | cons b l => exact ih (t a) h.2 (by simp)

theorem runs_next {A V : Type*} (s t : A → V) (l : List A) (r z : V)
    (h : Runs s t l r z) (i : ℕ) (hi : i+1<l.length) :
    t l[i]=s l[i+1] := by
  induction l generalizing r i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      cases l with
      | nil => simp at hi
      | cons b l => exact h.2.1.symm
    | succ i =>
      exact ih (t a) h.2 i (by simpa using hi)

theorem tour_transition {A V : Type*} (s t : A → V) (l : List A)
    (hn : l.Nodup) (root : V) (hrun : Runs s t l root root) (cover : ∀ a, a∈l) :
    ∀ a, s (l.formPerm a)=t a := by
  intro a
  cases l with
  | nil => exact (List.not_mem_nil (cover a)).elim
  | cons first l =>
    obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem (cover a)
    by_cases hnext : i+1<(first::l).length
    · rw [List.formPerm_apply_lt_getElem (first::l) hn i hnext]
      exact (runs_next s t (first::l) root root hrun i hnext).symm
    · have hi' : i=l.length := by simp only [List.length_cons] at hi hnext;omega
      subst i
      rw [List.formPerm_apply_getElem_length]
      have hlast := runs_last s t (first::l) root root hrun (by simp)
      rw [← List.getElem_cons_length rfl] at hlast
      exact hrun.1.trans hlast.symm

theorem full_list_length {A : Type*} [Fintype A] (l : List A) (hn : l.Nodup)
    (cover : ∀ a, a∈l) : l.length=Fintype.card A := by
  have hs : l.toFinset=Finset.univ := by ext a;simp [cover a]
  have hc := List.toFinset_card_of_nodup hn
  rw [hs,Finset.card_univ] at hc
  exact hc.symm

theorem tours_unique_of_head {A : Type*} (l k : List A) (hn : l.Nodup) (hk : k.Nodup)
    (a : A) (hlhead : l.head?=some a) (hkhead : k.head?=some a)
    (hlength : l.length=k.length) (hperm : l.formPerm=k.formPerm) : l=k := by
  cases l with
  | nil => simp at hlhead
  | cons b l =>
    have hba : b=a := by simpa using hlhead
    subst b
    cases k with
    | nil => simp at hkhead
    | cons b k =>
      have hba : b=a := by simpa using hkhead
      subst b
      apply List.ext_getElem hlength
      intro i hi hik
      have h₁:=List.formPerm_pow_apply_head a l hn i
      have h₂:=List.formPerm_pow_apply_head a k hk i
      simp only [Nat.mod_eq_of_lt hi] at h₁
      simp only [Nat.mod_eq_of_lt hik] at h₂
      rw [hperm] at h₁
      exact h₁.symm.trans h₂

noncomputable def indexColour {A : Type*} (l : List A) (a : A) : Bool :=
  decide (Even (l.idxOf a))

theorem even_next_colour (n i : ℕ) (hn : Even n) (hi : i<n) :
    decide (Even ((i+1)%n))=!(decide (Even i)) := by
  by_cases h : i+1<n
  · rw [Nat.mod_eq_of_lt h]
    simp only [Nat.even_add_one,decide_not]
  · have eq : i+1=n := by omega
    have not_even : ¬Even i := by
      intro he
      obtain ⟨k,hk⟩:=hn
      obtain ⟨j,hj⟩:=he
      omega
    simp [eq,not_even]

theorem tour_alternates {A : Type*} (l : List A) (hn : l.Nodup)
    (he : Even l.length) (cover : ∀ a, a∈l) :
    ∀ a, indexColour l (l.formPerm a)=!(indexColour l a) := by
  intro a
  obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem (cover a)
  rw [List.formPerm_apply_getElem l hn i hi]
  simp only [indexColour,hn.idxOf_getElem]
  exact even_next_colour l.length i he hi

abbrev ColouredTransitions {A V : Type*} (s t : A → V) :=
  {pc : Equiv.Perm A × (A → Bool) //
    (∀ a, s (pc.1 a)=t a) ∧ (∀ a, pc.2 (pc.1 a)=!(pc.2 a))}

noncomputable instance colouredTransitionsFintype {A V : Type*} [Fintype A] (s t : A → V) :
    Fintype (ColouredTransitions s t) := Fintype.ofFinite _

theorem runs_filter_head {A V : Type*} (s t : A → V) (l : List A) (r z : V)
    (h : Runs s t l r z) :
    (l.filter (fun a => decide (s a=r))).head?=l.head? := by
  cases l with
  | nil => rfl
  | cons a l => simp [h.1]

/-- Independent local-order choices inject into actual alternating-colour
transition systems; the first arc fixes the cyclic starting-point ambiguity. -/
theorem ordered_colour_injection {A V I : Type*} [Fintype A]
    (s t : A → V) (p : Equiv.Perm A) (hp : ∀ a, s (p a)=t a)
    (orders : I → V → List A) (orders_inj : Function.Injective orders)
    (orders_nd : ∀ i v, (orders i v).Nodup)
    (orders_mem : ∀ i v a, a∈orders i v ↔ s a=v)
    (root : V) (first : A) (heads : ∀ i, (orders i root).head?=some first)
    (height : V → ℕ)
    (last_exit : ∀ i v, v≠root →
      ∃ a, (orders i v).getLast?=some a ∧ height (t a)<height v)
    (heven : Even (Fintype.card A)) :
    ∃ enc : I → ColouredTransitions s t, Function.Injective enc := by
  have hex : ∀ i, ∃ l : List A, l.Nodup ∧ Runs s t l root root ∧
      (∀ v, l.filter (fun a => decide (s a=v))=orders i v) ∧ ∀ a, a∈l :=
    fun i => ordered_euler_tour_exists s t p hp (orders i) (orders_nd i) (orders_mem i)
      root height (last_exit i)
  let tour : I → List A := fun i => Classical.choose (hex i)
  have prop : ∀ i, (tour i).Nodup ∧ Runs s t (tour i) root root ∧
      (∀ v, (tour i).filter (fun a => decide (s a=v))=orders i v) ∧ ∀ a, a∈tour i :=
    fun i => Classical.choose_spec (hex i)
  have lengths : ∀ i, (tour i).length=Fintype.card A :=
    fun i => full_list_length (tour i) (prop i).1 (prop i).2.2.2
  have tour_heads : ∀ i, (tour i).head?=some first := by
    intro i
    calc
      _ = ((tour i).filter (fun a => decide (s a=root))).head? :=
        (runs_filter_head s t (tour i) root root (prop i).2.1).symm
      _ = (orders i root).head? := congrArg List.head? ((prop i).2.2.1 root)
      _ = _ := heads i
  let enc : I → ColouredTransitions s t := fun i =>
    ⟨((tour i).formPerm,indexColour (tour i)),
      tour_transition s t (tour i) (prop i).1 root (prop i).2.1 (prop i).2.2.2,
      tour_alternates (tour i) (prop i).1 ((lengths i).symm ▸ heven) (prop i).2.2.2⟩
  refine ⟨enc,?_⟩
  intro i j hij
  have hp' := congrArg (fun q : ColouredTransitions s t => q.val.1) hij
  change (tour i).formPerm=(tour j).formPerm at hp'
  have htour := tours_unique_of_head (tour i) (tour j) (prop i).1 (prop j).1 first
    (tour_heads i) (tour_heads j) ((lengths i).trans (lengths j).symm) hp'
  apply orders_inj
  funext v
  rw [← (prop i).2.2.1 v,← (prop j).2.2.1 v,htour]

end DigraphEulerResearch



namespace DigraphEulerResearch

open scoped BigOperators Classical

theorem monotone_colour_is_constant {A : Type*} [Fintype A] (p : Equiv.Perm A)
    (colour : A → Bool) (h : ∀ a, colour (p a)=true → colour a=true) :
    ∀ a, colour (p a)=colour a := by
  let f : A → ℕ := fun a => if colour a then 1 else 0
  have hpoint : ∀ a, f (p a)≤f a := by
    intro a
    have ha:=h a
    cases hs : colour a <;> cases ht : colour (p a) <;> simp_all [f]
  have hsum : (∑ a,f (p a))=∑ a,f a := Equiv.sum_comp p f
  have heq : ∀ a, f (p a)=f a := by
    intro a
    exact (Finset.sum_eq_sum_iff_of_le (fun b _ => hpoint b)).mp hsum a (Finset.mem_univ a)
  intro a
  cases hs : colour a <;> cases ht : colour (p a) <;>
    first | rfl | (have bad:=heq a;simp [f,hs,ht] at bad)

def Undirected {A V : Type*} (s t : A → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ a, s a=u ∧ t a=v

def DirectedReach {A V : Type*} (s t : A → V) (u v : V) : Prop :=
  ∃ l : List A, Runs s t l u v

/-- Finite balance turns weak connectivity into directed reachability. -/
theorem directed_reach_of_weak {A V : Type*} [Fintype A]
    (s t : A → V) (p : Equiv.Perm A) (hp : ∀ a, s (p a)=t a)
    (root : V) (weak : ∀ v, (Undirected s t).Reachable v root) :
    ∀ v, DirectedReach s t v root := by
  let good : V → Bool := fun v => decide (DirectedReach s t v root)
  have hmono : ∀ a, good (s (p a))=true → good (s a)=true := by
    intro a ha
    simp only [good,hp,decide_eq_true_eq] at ha ⊢
    obtain ⟨l,hl⟩:=ha
    exact ⟨a::l,rfl,hl⟩
  have hc := monotone_colour_is_constant p (fun a => good (s a)) hmono
  have ends : ∀ a, good (s a)=good (t a) := by
    intro a
    simpa only [hp] using (hc a).symm
  have adj_same : ∀ u v, (Undirected s t).Adj u v → good u=good v := by
    intro u v hadj
    obtain ⟨_,h|h⟩:= (SimpleGraph.fromRel_adj _ _ _).mp hadj
    · obtain ⟨a,rfl,rfl⟩:=h
      exact ends a
    · obtain ⟨a,rfl,rfl⟩:=h
      exact (ends a).symm
  have root_good : good root=true := by
    have hr : DirectedReach s t root root := ⟨[],rfl⟩
    simp only [good,hr,decide_true]
  intro v
  obtain ⟨walk⟩:=weak v
  have walk_same : ∀ {u w}, (Undirected s t).Walk u w → good u=good w := by
    intro u w path
    induction path with
    | nil => rfl
    | @cons u v w hadj path ih => exact (adj_same u v hadj).trans ih
  have same : good v=good root := walk_same walk
  simpa only [good,decide_eq_true_eq] using same.trans root_good

/-- Shortest directed runs supply the last-exit height data, without any
enumeration of spanning trees or use of the matrix-tree theorem. -/
theorem exists_last_exit_height {A V : Type*} (s t : A → V) (root : V)
    (reach : ∀ v, DirectedReach s t v root) :
    ∃ height : V → ℕ, ∀ v, v≠root → ∃ a, s a=v ∧ height (t a)<height v := by
  have hex : ∀ v, ∃ k : ℕ, ∃ l : List A, l.length=k ∧ Runs s t l v root := by
    intro v
    obtain ⟨l,hl⟩:=reach v
    exact ⟨l.length,l,rfl,hl⟩
  let height : V → ℕ := fun v => Nat.find (hex v)
  refine ⟨height,?_⟩
  intro v hv
  obtain ⟨l,hlen,hrun⟩:=Nat.find_spec (hex v)
  cases l with
  | nil => exact (hv hrun).elim
  | cons a l =>
    refine ⟨a,hrun.1,?_⟩
    have hmin := Nat.find_min' (hex (t a)) ⟨l,rfl,hrun.2⟩
    change height (t a)≤l.length at hmin
    change l.length+1=height v at hlen
    omega

end DigraphEulerResearch



namespace DigraphOrderFamilyResearch

open scoped BigOperators Classical

abbrev Out {A V : Type*} (s : A → V) (v : V) := {a : A // s a=v}
abbrev Rem {A V : Type*} (s : A → V) (sel : ∀ v, Out s v) (v : V) :=
  {a : Out s v // a≠sel v}
abbrev Family {A V : Type*} (s : A → V) (sel : ∀ v, Out s v) :=
  ∀ v, Equiv.Perm (Rem s sel v)

theorem rem_value_ne {A V : Type*} (s : A → V) (sel : ∀ v, Out s v) (v : V)
    (a : Rem s sel v) : a.val.val≠(sel v).val := by
  intro h
  exact a.property (Subtype.ext h)

noncomputable def restList {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (σ : Family s sel) (v : V) : List A :=
  Finset.univ.toList.map (fun a : Rem s sel v => ((σ v) a).val.val)

theorem restList_nodup {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (σ : Family s sel) (v : V) : (restList s sel σ v).Nodup := by
  apply (Finset.nodup_toList (Finset.univ : Finset (Rem s sel v))).map
  intro a b h
  exact (σ v).injective (Subtype.ext (Subtype.ext h))

theorem restList_mem {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (σ : Family s sel) (v : V) (a : A) :
    a∈restList s sel σ v ↔ s a=v ∧ a≠(sel v).val := by
  constructor
  · intro h
    obtain ⟨b,_,rfl⟩:=List.mem_map.mp h
    exact ⟨((σ v) b).val.property,rem_value_ne s sel v ((σ v) b)⟩
  · rintro ⟨ha,hne⟩
    let b : Rem s sel v := ⟨⟨a,ha⟩,by intro h;exact hne (congrArg Subtype.val h)⟩
    apply List.mem_map.mpr
    exact ⟨(σ v).symm b,by simp,by simp [b]⟩

theorem selected_not_mem_rest {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (σ : Family s sel) (v : V) : (sel v).val∉restList s sel σ v := by
  simp only [restList_mem,ne_eq,not_true_eq_false,and_false,not_false_eq_true]

noncomputable def orders {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (root : V) (σ : Family s sel) (v : V) : List A :=
  if v=root then (sel v).val::restList s sel σ v
  else restList s sel σ v++[(sel v).val]

theorem orders_nodup {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (root : V) (σ : Family s sel) (v : V) :
    (orders s sel root σ v).Nodup := by
  by_cases hv : v=root
  · simp only [orders,if_pos hv,List.nodup_cons]
    exact ⟨selected_not_mem_rest s sel σ v,restList_nodup s sel σ v⟩
  · simp only [orders,if_neg hv]
    apply List.nodup_append.mpr
    refine ⟨restList_nodup s sel σ v,by simp,?_⟩
    intro a ha b hb hab
    have hbeq := List.mem_singleton.mp hb
    exact (restList_mem s sel σ v a).mp ha |>.2 (hab.trans hbeq)

theorem orders_mem {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (root : V) (σ : Family s sel) (v : V) (a : A) :
    a∈orders s sel root σ v ↔ s a=v := by
  unfold orders
  split_ifs with hv <;> simp only [List.mem_cons,
    List.mem_append,List.not_mem_nil,or_false,restList_mem]
  all_goals
    constructor
    · intro h
      rcases h with h|h
      · first | exact h.1 | (subst a;exact (sel v).property)
      · first | exact h.1 | (subst a;exact (sel v).property)
    · intro h
      by_cases ha : a=(sel v).val
      · simp [ha]
      · simp [ha,h]

theorem orders_head {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (root : V) (σ : Family s sel) :
    (orders s sel root σ root).head?=some (sel root).val := by simp [orders]

theorem orders_last {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (root : V) (σ : Family s sel) (v : V) (hv : v≠root) :
    (orders s sel root σ v).getLast?=some (sel v).val := by simp [orders,hv]

theorem filter_orders {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (root : V) (σ : Family s sel) (v : V) :
    (orders s sel root σ v).filter (fun a => decide (a≠(sel v).val))=restList s sel σ v := by
  have hr : (restList s sel σ v).filter (fun a => decide (a≠(sel v).val))=restList s sel σ v := by
    apply List.filter_eq_self.mpr
    intro a ha
    simpa only [decide_eq_true_eq] using ((restList_mem s sel σ v a).mp ha).2
  unfold orders
  split_ifs <;> simpa only [List.filter_append,List.filter_cons,List.filter_nil,
    ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,List.append_nil] using hr

theorem orders_injective {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (root : V) : Function.Injective (orders s sel root) := by
  intro σ τ h
  funext v
  apply Equiv.ext
  intro a
  have hv := congrFun h v
  have hf := congrArg (List.filter (fun b => decide (b≠(sel v).val))) hv
  rw [filter_orders,filter_orders] at hf
  have hm := List.map_inj_left.mp hf a (by simp)
  exact Subtype.ext (Subtype.ext hm)

theorem rem_card {A V : Type*} [Fintype A] (s : A → V)
    (sel : ∀ v, Out s v) (v : V) :
    Fintype.card (Rem s sel v)=Fintype.card (Out s v)-1 := by
  simpa only [Fintype.card_unique] using
    Fintype.card_subtype_compl (fun a : Out s v => a=sel v)

theorem family_card {A V : Type*} [Fintype A] [Fintype V] (s : A → V)
    (sel : ∀ v, Out s v) :
    Fintype.card (Family s sel)=∏ v, (Fintype.card (Out s v)-1).factorial := by
  simp only [Family,Fintype.card_pi,Fintype.card_perm,rem_card]

end DigraphOrderFamilyResearch



namespace DigraphSwitchResearch

open scoped BigOperators Classical

noncomputable def Switch {V : Type*} (A : V → V → Bool) (a c b e : V) : V → V → Bool :=
  fun i j => if (i=a ∨ i=c) ∧ (j=b ∨ j=e) then !(A i j) else A i j

noncomputable def zEntry {V : Type*} (A : V → V → Bool) (i j : V) : ℤ :=
  if A i j then 1 else 0

noncomputable def rowZ {V : Type*} [Fintype V] (A : V → V → Bool) (i : V) : ℤ :=
  ∑ j,zEntry A i j

noncomputable def colZ {V : Type*} [Fintype V] (A : V → V → Bool) (j : V) : ℤ :=
  ∑ i,zEntry A i j

theorem switch_involutive {V : Type*} (a c b e : V) :
    Function.Involutive (fun A : V → V → Bool => Switch A a c b e) := by
  intro A
  funext i j
  by_cases h : (i=a ∨ i=c) ∧ (j=b ∨ j=e) <;> simp [Switch,h]

theorem switch_swap_columns {V : Type*} (A : V → V → Bool) (a c b e : V) :
    Switch A a c b e=Switch A a c e b := by
  funext i j
  simp only [Switch,or_comm]

theorem switch_zformula {V : Type*} (A : V → V → Bool) (a c b e : V)
    (hac : a≠c) (hbe : b≠e)
    (hab : A a b=true) (hce : A c e=true) (hae : A a e=false) (hcb : A c b=false)
    (i j : V) :
    zEntry (Switch A a c b e) i j=zEntry A i j+
      (if i=a ∧ j=e then 1 else 0)+(if i=c ∧ j=b then 1 else 0)-
      (if i=a ∧ j=b then 1 else 0)-(if i=c ∧ j=e then 1 else 0) := by
  by_cases hi₁ : i=a <;> by_cases hi₂ : i=c <;>
    by_cases hj₁ : j=b <;> by_cases hj₂ : j=e <;> simp_all [Switch,zEntry]

theorem switch_row {V : Type*} [Fintype V] (A : V → V → Bool) (a c b e : V)
    (hac : a≠c) (hbe : b≠e)
    (hab : A a b=true) (hce : A c e=true) (hae : A a e=false) (hcb : A c b=false)
    (i : V) : rowZ (Switch A a c b e) i=rowZ A i := by
  have single : ∀ u v : V, (∑ j : V, if i=u ∧ j=v then (1 : ℤ) else 0)=
      if i=u then 1 else 0 := by
    intro u v
    by_cases h : i=u <;> simp [h]
  unfold rowZ
  simp_rw [switch_zformula A a c b e hac hbe hab hce hae hcb]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,single]
  ring

theorem switch_col {V : Type*} [Fintype V] (A : V → V → Bool) (a c b e : V)
    (hac : a≠c) (hbe : b≠e)
    (hab : A a b=true) (hce : A c e=true) (hae : A a e=false) (hcb : A c b=false)
    (j : V) : colZ (Switch A a c b e) j=colZ A j := by
  have single : ∀ u v : V, (∑ i : V, if i=u ∧ j=v then (1 : ℤ) else 0)=
      if j=v then 1 else 0 := by
    intro u v
    by_cases h : j=v <;> simp [h]
  unfold colZ
  simp_rw [switch_zformula A a c b e hac hbe hab hce hae hcb]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,single]
  ring

noncomputable def Repair {V : Type*} (A : V → V → Bool) (a b c e : V) (full : Bool) :
    V → V → Bool :=
  if full then Switch A b e c a else Switch A a c b e

noncomputable def Recover {V : Type*} (A : V → V → Bool)
    (x y : V × V) (full : Bool) : V → V → Bool :=
  if full then Switch A y.2 x.2 x.1 y.1 else Switch A x.1 y.1 x.2 y.2

theorem recover_repair {V : Type*} (A : V → V → Bool) (a b c e : V) (full : Bool) :
    Recover (Repair A a b c e full) (a,e) (c,b) full=A := by
  cases full <;> simp only [Repair,Recover,Bool.false_eq_true,ite_false,ite_true]
  · rw [← switch_swap_columns]
    exact switch_involutive a c b e A
  · rw [← switch_swap_columns]
    exact switch_involutive b e c a A

theorem rowZ_card {V : Type*} [Fintype V] (A : V → V → Bool) (i : V) :
    rowZ A i=((Finset.univ.filter (fun j => A i j=true)).card : ℤ) := by
  simp only [rowZ,zEntry]
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  simp

theorem colZ_card {V : Type*} [Fintype V] (A : V → V → Bool) (j : V) :
    colZ A j=((Finset.univ.filter (fun i => A i j=true)).card : ℤ) := by
  simp only [colZ,zEntry]
  rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
  simp

def oriented {V : Type*} (A : V → V → Bool) : V → V → Bool :=
  fun i j => A i j && !(A j i)

theorem oriented_repair {V : Type*} (A : V → V → Bool) (a b c e : V) (full : Bool)
    (hab' : a≠b) (hac' : a≠c) (hae' : a≠e) (hbc' : b≠c) (hbe' : b≠e) (hce' : c≠e)
    (hab : A a b=true) (hba : A b a=false) (hce : A c e=true) (hec : A e c=false)
    (hae : A a e=full) (hea : A e a=full) (hbc : A b c=full) (hcb : A c b=full) :
    oriented (Repair A a b c e full)=Switch (oriented A) a c b e := by
  have hba' : b≠a := hab'.symm
  have hca' : c≠a := hac'.symm
  have hea' : e≠a := hae'.symm
  have hcb' : c≠b := hbc'.symm
  have heb' : e≠b := hbe'.symm
  have hec' : e≠c := hce'.symm
  funext u v
  by_cases hu : u=a ∨ u=b ∨ u=c ∨ u=e
  · by_cases hv : v=a ∨ v=b ∨ v=c ∨ v=e
    · rcases hu with rfl|rfl|rfl|rfl <;>
        rcases hv with rfl|rfl|rfl|rfl <;>
        cases full <;> simp_all [oriented,Repair,Switch]
    · push Not at hv
      rcases hu with rfl|rfl|rfl|rfl <;>
        cases full <;> simp_all [oriented,Repair,Switch]
  · push Not at hu
    cases full <;> simp_all [oriented,Repair,Switch]

end DigraphSwitchResearch



namespace DigraphJoinResearch

open scoped Classical

def Joined {V : Type*} (G : SimpleGraph V) (a b u v : V) : Prop :=
  G.Reachable u v ∨ (G.Reachable u a ∧ G.Reachable b v) ∨
    (G.Reachable u b ∧ G.Reachable a v)

theorem joined_symm {V : Type*} (G : SimpleGraph V) (a b u v : V)
    (h : Joined G a b u v) : Joined G a b v u := by
  rcases h with h|⟨hua,hbv⟩|⟨hub,hav⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr ⟨hbv.symm,hua.symm⟩)
  · exact Or.inr (Or.inl ⟨hav.symm,hub.symm⟩)

theorem joined_trans {V : Type*} (G : SimpleGraph V) (a b u v w : V)
    (huv : Joined G a b u v) (hvw : Joined G a b v w) : Joined G a b u w := by
  rcases huv with huv|⟨hua,hbv⟩|⟨hub,hav⟩
  · rcases hvw with hvw|⟨hva,hbw⟩|⟨hvb,haw⟩
    · exact Or.inl (huv.trans hvw)
    · exact Or.inr (Or.inl ⟨huv.trans hva,hbw⟩)
    · exact Or.inr (Or.inr ⟨huv.trans hvb,haw⟩)
  · rcases hvw with hvw|⟨hva,hbw⟩|⟨hvb,haw⟩
    · exact Or.inr (Or.inl ⟨hua,hbv.trans hvw⟩)
    · exact Or.inr (Or.inl ⟨hua,hbw⟩)
    · exact Or.inl (hua.trans haw)
  · rcases hvw with hvw|⟨hva,hbw⟩|⟨hvb,haw⟩
    · exact Or.inr (Or.inr ⟨hub,hav.trans hvw⟩)
    · exact Or.inl (hub.trans hbw)
    · exact Or.inr (Or.inr ⟨hub,haw⟩)

theorem reachable_of_adj_reachable {V : Type*} (G H : SimpleGraph V)
    (h : ∀ u v,G.Adj u v → H.Reachable u v) : ∀ u v,G.Reachable u v → H.Reachable u v := by
  intro u v huv
  obtain ⟨walk⟩:=huv
  induction walk with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy walk ih => exact (h x y hxy).trans ih

theorem reachable_iff_joined {V : Type*} (G H : SimpleGraph V) (a b : V)
    (old_paths : ∀ u v,G.Reachable u v → H.Reachable u v)
    (new_edges : ∀ u v,H.Adj u v → Joined G a b u v)
    (cross : H.Reachable a b) : ∀ u v,H.Reachable u v ↔ Joined G a b u v := by
  intro u v
  constructor
  · intro huv
    obtain ⟨walk⟩:=huv
    have all_walks : ∀ {x y},H.Walk x y → Joined G a b x y := by
      intro x y path
      induction path with
      | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
      | @cons x y z hxy path ih => exact joined_trans G a b x y z (new_edges x y hxy) ih
    exact all_walks walk
  · intro h
    rcases h with h|⟨hua,hbv⟩|⟨hub,hav⟩
    · exact old_paths u v h
    · exact (old_paths u a hua).trans (cross.trans (old_paths b v hbv))
    · exact (old_paths u b hub).trans (cross.symm.trans (old_paths a v hav))

theorem joined_iff_of_left {V : Type*} (G : SimpleGraph V) (a b u v : V)
    (hu : G.Reachable u a) :
    Joined G a b u v ↔ G.Reachable a v ∨ G.Reachable b v := by
  constructor
  · rintro (h|⟨_,h⟩|⟨_,h⟩)
    · exact Or.inl (hu.symm.trans h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h|h)
    · exact Or.inl (hu.trans h)
    · exact Or.inr (Or.inl ⟨hu,h⟩)

theorem joined_iff_of_right {V : Type*} (G : SimpleGraph V) (a b u v : V)
    (hu : G.Reachable u b) :
    Joined G a b u v ↔ G.Reachable a v ∨ G.Reachable b v := by
  constructor
  · rintro (h|⟨_,h⟩|⟨_,h⟩)
    · exact Or.inr (hu.symm.trans h)
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h|h)
    · exact Or.inr (Or.inr ⟨hu,h⟩)
    · exact Or.inl (hu.trans h)

noncomputable def reachSet {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V :=
  Finset.univ.filter fun w => G.Reachable v w

theorem mem_reachSet {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) :
    v∈reachSet G u ↔ G.Reachable u v := by simp [reachSet]

theorem reachSet_update {V : Type*} [Fintype V] (G H : SimpleGraph V) (a b : V)
    (h : ∀ u v,H.Reachable u v ↔ Joined G a b u v) (v : V) :
    reachSet H v=if v∈reachSet G a∪reachSet G b then reachSet G a∪reachSet G b else reachSet G v := by
  have belongs : v∈reachSet G a∪reachSet G b ↔ G.Reachable v a ∨ G.Reachable v b := by
    simp only [Finset.mem_union,mem_reachSet]
    exact or_congr ⟨SimpleGraph.Reachable.symm,SimpleGraph.Reachable.symm⟩
      ⟨SimpleGraph.Reachable.symm,SimpleGraph.Reachable.symm⟩
  by_cases hv : v∈reachSet G a∪reachSet G b
  · rw [if_pos hv]
    ext w
    simp only [mem_reachSet,Finset.mem_union,h]
    rcases belongs.mp hv with ha|hb
    · exact joined_iff_of_left G a b v w ha
    · exact joined_iff_of_right G a b v w hb
  · rw [if_neg hv]
    have hn : ¬G.Reachable v a ∧ ¬G.Reachable v b := by simpa only [not_or] using (mt belongs.mpr hv)
    ext w
    simp only [mem_reachSet,h,Joined,hn.1,hn.2,false_and,or_false]

end DigraphJoinResearch


namespace DigraphEulerResearch

open scoped BigOperators Classical

theorem connected_coloured_count_lower {A V : Type*} [Fintype A] [Fintype V]
    (s t : A → V) (p : Equiv.Perm A) (hp : ∀ a, s (p a)=t a)
    (first : A) (weak : ∀ v, (Undirected s t).Reachable v (s first))
    (heven : Even (Fintype.card A)) :
    (∏ v, (Fintype.card (DigraphOrderFamilyResearch.Out s v)-1).factorial) ≤
      Fintype.card (ColouredTransitions s t) := by
  classical
  obtain ⟨height,exits⟩:=exists_last_exit_height s t (s first)
    (directed_reach_of_weak s t p hp (s first) weak)
  let sel : ∀ v, DigraphOrderFamilyResearch.Out s v := fun v =>
    if h : v=s first then ⟨first,h.symm⟩
    else ⟨Classical.choose (exits v h),(Classical.choose_spec (exits v h)).1⟩
  have sel_lower : ∀ v, v≠s first → height (t (sel v).val)<height v := by
    intro v hv
    simpa only [sel,dif_neg hv] using (Classical.choose_spec (exits v hv)).2
  let orders := DigraphOrderFamilyResearch.orders s sel (s first)
  have heads : ∀ σ, (orders σ (s first)).head?=some first := by
    intro σ
    simpa only [sel,dif_pos rfl] using
      DigraphOrderFamilyResearch.orders_head s sel (s first) σ
  have last_exit : ∀ σ v, v≠s first →
      ∃ a, (orders σ v).getLast?=some a ∧ height (t a)<height v := by
    intro σ v hv
    exact ⟨(sel v).val,DigraphOrderFamilyResearch.orders_last s sel (s first) σ v hv,
      sel_lower v hv⟩
  obtain ⟨enc,henc⟩:=ordered_colour_injection s t p hp orders
    (DigraphOrderFamilyResearch.orders_injective s sel (s first))
    (DigraphOrderFamilyResearch.orders_nodup s sel (s first))
    (DigraphOrderFamilyResearch.orders_mem s sel (s first))
    (s first) first heads height last_exit heven
  have card:=Fintype.card_le_of_injective enc henc
  rwa [DigraphOrderFamilyResearch.family_card] at card

end DigraphEulerResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch

noncomputable instance matrixFamilyFintype {V : Type*} [Fintype V]
    (P : (V → V → Bool) → Prop) : Fintype {A // P A} := Fintype.ofFinite _

noncomputable def rowCount {V : Type*} [Fintype V] (A : V → V → Bool) (v : V) : ℕ :=
  (Finset.univ.filter fun w => A v w=true).card

def common {V : Type*} (A : V → V → Bool) : V → V → Bool := fun u v => A u v && A v u

def Balanced {V : Type*} [Fintype V] (A : V → V → Bool) : Prop := ∀ v,rowZ A v=colZ A v

theorem common_symm {V : Type*} (A : V → V → Bool) (u v : V) :
    common A u v=common A v u := Bool.and_comm _ _

theorem oriented_common_partition {V : Type*} (A : V → V → Bool) (u v : V) :
    zEntry (oriented A) u v+zEntry (common A) u v=zEntry A u v := by
  cases ha : A u v <;> cases hb : A v u <;> simp [oriented,common,zEntry,ha,hb]

theorem oriented_balanced {V : Type*} [Fintype V] (A : V → V → Bool) (hA : Balanced A) :
    Balanced (oriented A) := by
  intro v
  have rows : rowZ (oriented A) v+rowZ (common A) v=rowZ A v := by
    unfold rowZ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => oriented_common_partition A v w)
  have cols : colZ (oriented A) v+colZ (common A) v=colZ A v := by
    unfold colZ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => oriented_common_partition A w v)
  have common_eq : rowZ (common A) v=colZ (common A) v := by
    apply Finset.sum_congr rfl
    intro w _
    exact congrArg (fun b : Bool => if b then (1 : ℤ) else 0) (common_symm A v w)
  have := hA v
  omega

theorem oriented_no_loops {V : Type*} (A : V → V → Bool) (v : V) : oriented A v v=false := by
  cases h : A v v <;> simp [oriented,h]

theorem oriented_no_reverse {V : Type*} (A : V → V → Bool) (u v : V)
    (h : oriented A u v=true) : oriented A v u=false := by
  cases ha : A u v <;> cases hb : A v u <;> simp_all [oriented]

def graph {V : Type*} (A : V → V → Bool) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => oriented A u v=true

theorem graph_adj_of_arc {V : Type*} (A : V → V → Bool) (u v : V)
    (h : oriented A u v=true) : (graph A).Adj u v := by
  have huv : u≠v := by intro h';subst v;rw [oriented_no_loops] at h;contradiction
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huv,Or.inl h⟩

noncomputable def component {V : Type*} [Fintype V] (A : V → V → Bool) (v : V) : Finset V :=
  Finset.univ.filter fun w => (graph A).Reachable v w

noncomputable def components {V : Type*} [Fintype V] (A : V → V → Bool) : Finset (Finset V) :=
  Finset.univ.image (component A)

theorem mem_component {V : Type*} [Fintype V] (A : V → V → Bool) (u v : V) :
    v∈component A u ↔ (graph A).Reachable u v := by simp [component]

theorem self_mem_component {V : Type*} [Fintype V] (A : V → V → Bool) (v : V) :
    v∈component A v := by simp [component]

theorem component_mem_components {V : Type*} [Fintype V] (A : V → V → Bool) (v : V) :
    component A v∈components A := by simp [components]

theorem component_eq_of_reachable {V : Type*} [Fintype V] (A : V → V → Bool) (u v : V)
    (h : (graph A).Reachable u v) : component A u=component A v := by
  ext w
  simp only [mem_component]
  exact ⟨fun hw => h.symm.trans hw,fun hw => h.trans hw⟩

theorem component_eq_of_member {V : Type*} [Fintype V] (A : V → V → Bool)
    (C : Finset V) (hC : C∈components A) (v : V) (hv : v∈C) : component A v=C := by
  obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp hC
  exact (component_eq_of_reachable A u v ((mem_component A u v).mp hv)).symm

theorem components_disjoint {V : Type*} [Fintype V] (A : V → V → Bool)
    (C D : Finset V) (hC : C∈components A) (hD : D∈components A) (hne : C≠D) : Disjoint C D := by
  apply Finset.disjoint_left.mpr
  intro v hvC hvD
  exact hne ((component_eq_of_member A C hC v hvC).symm.trans (component_eq_of_member A D hD v hvD))

theorem arc_component_membership {V : Type*} [Fintype V] (A : V → V → Bool)
    (C : Finset V) (hC : C∈components A) (u v : V) (h : oriented A u v=true) :
    u∈C ↔ v∈C := by
  have hr := (graph_adj_of_arc A u v h).reachable
  constructor
  · intro hu
    rw [← component_eq_of_member A C hC u hu]
    exact (mem_component A u v).mpr hr
  · intro hv
    rw [← component_eq_of_member A C hC v hv]
    exact (mem_component A v u).mpr hr.symm

abbrev From {V : Type*} (A : V → V → Bool) (C : Finset V) :=
  {e : Arcs (oriented A) // source e∈C}

def fromEquiv {V : Type*} (A : V → V → Bool) (C : Finset V) :
    From A C ≃ (Σ u : C, {v : V // oriented A u.val v=true}) where
  toFun e := ⟨⟨e.val.val.1,e.property⟩,⟨e.val.val.2,e.val.property⟩⟩
  invFun uv := ⟨⟨(uv.1.val,uv.2.val),uv.2.property⟩,uv.1.property⟩
  left_inv := by intro e;rfl
  right_inv := by intro uv;rfl

theorem from_card {V : Type*} [Fintype V] (A : V → V → Bool) (C : Finset V) :
    Fintype.card (From A C)=∑ u∈C,rowCount (oriented A) u := by
  rw [Fintype.card_congr (fromEquiv A C),Fintype.card_sigma]
  simp only [Fintype.card_subtype]
  exact Finset.sum_attach C (rowCount (oriented A))

noncomputable def weight {V : Type*} [Fintype V] (A : V → V → Bool) (C : Finset V) : ℕ :=
  ∑ u∈C,rowCount (oriented A) u

noncomputable def oddComponents {V : Type*} [Fintype V] (A : V → V → Bool) : Finset (Finset V) :=
  (components A).filter fun C => Odd (weight A C)

def IsEven {V : Type*} [Fintype V] (A : V → V → Bool) : Prop :=
  ∀ C∈components A, Even (weight A C)

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphJoinResearch

theorem transition_exists {V : Type*} [Fintype V] (A : V → V → Bool)
    (hA : Balanced A) :
    ∃ p : Equiv.Perm (Arcs (oriented A)), ∀ e,source (p e)=target e := by
  apply balanced_transition
  intro v
  have h := oriented_balanced A hA v
  rw [rowZ_card,colZ_card] at h
  simp only [Fintype.card_subtype]
  exact_mod_cast h

noncomputable def componentTransition {V : Type*} [Fintype V] (A : V → V → Bool)
    (p : Equiv.Perm (Arcs (oriented A))) (hp : ∀ e,source (p e)=target e)
    (C : Finset V) (hC : C∈components A) : Equiv.Perm (From A C) :=
  p.subtypeEquiv (fun e => by
    change source e∈C ↔ source (p e)∈C
    rw [hp]
    exact arc_component_membership A C hC (source e) (target e) e.property)

theorem componentTransition_respects {V : Type*} [Fintype V] (A : V → V → Bool)
    (p : Equiv.Perm (Arcs (oriented A))) (hp : ∀ e,source (p e)=target e)
    (C : Finset V) (hC : C∈components A) (e : From A C) :
    source (componentTransition A p hp C hC e).val=target e.val := hp e.val

theorem cross_symmetric {V : Type*} [Fintype V] (A : V → V → Bool)
    (C D : Finset V) (hC : C∈components A) (hD : D∈components A) (hne : C≠D)
    (u v : V) (hu : u∈C) (hv : v∈D) : A u v=A v u := by
  have hdis := components_disjoint A C D hC hD hne
  have hvC : v∉C := fun hv' => Finset.disjoint_left.mp hdis hv' hv
  have huv : oriented A u v=false := by
    cases h : oriented A u v
    · rfl
    · exact (hvC ((arc_component_membership A C hC u v h).mp hu)).elim
  have hvu : oriented A v u=false := by
    cases h : oriented A v u
    · rfl
    · exact (hvC ((arc_component_membership A C hC v u h).mpr hu)).elim
  cases ha : A u v <;> cases hb : A v u <;> simp_all [oriented]

theorem exists_compatible {V : Type*} [Fintype V] (A : V → V → Bool)
    (hA : Balanced A) (C D : Finset V)
    (hC : C∈components A) (hD : D∈components A) (hne : C≠D)
    (hoddC : Odd (weight A C)) (hoddD : Odd (weight A D)) :
    ∃ (a b c e : V) (full : Bool),
      a∈C ∧ b∈C ∧ c∈D ∧ e∈D ∧
      a≠b ∧ a≠c ∧ a≠e ∧ b≠c ∧ b≠e ∧ c≠e ∧
      A a b=true ∧ A b a=false ∧ A c e=true ∧ A e c=false ∧
      A a e=full ∧ A e a=full ∧ A b c=full ∧ A c b=full := by
  obtain ⟨p,hp⟩:=transition_exists A hA
  have oddC : Odd (Fintype.card (From A C)) := by simpa only [from_card,weight] using hoddC
  have oddD : Odd (Fintype.card (From A D)) := by simpa only [from_card,weight] using hoddD
  obtain ⟨x,y,hcross⟩:=odd_arc_compatibility
    (componentTransition A p hp C hC) (componentTransition A p hp D hD)
    (fun x : From A C => source x.val) (fun x : From A C => target x.val)
    (fun y : From A D => source y.val) (fun y : From A D => target y.val)
    (componentTransition_respects A p hp C hC) (componentTransition_respects A p hp D hD)
    A oddC oddD
  let a:=source x.val
  let b:=target x.val
  let c:=source y.val
  let e:=target y.val
  have ha : a∈C := x.property
  have hb : b∈C := (arc_component_membership A C hC a b x.val.property).mp ha
  have hc : c∈D := y.property
  have he : e∈D := (arc_component_membership A D hD c e y.val.property).mp hc
  have dis := Finset.disjoint_left.mp (components_disjoint A C D hC hD hne)
  have neq : ∀ u∈C,∀ v∈D,u≠v := by intro u hu v hv heq;subst v;exact dis hu hv
  have ab : A a b=true ∧ A b a=false := by
    have h := x.val.property
    change oriented A a b=true at h
    cases h₁ : A a b <;> cases h₂ : A b a <;> simp_all [oriented]
  have ce : A c e=true ∧ A e c=false := by
    have h := y.val.property
    change oriented A c e=true at h
    cases h₁ : A c e <;> cases h₂ : A e c <;> simp_all [oriented]
  have hab : a≠b := by
    intro h
    have hh := x.val.property
    change oriented A a b=true at hh
    rw [← h,oriented_no_loops] at hh
    contradiction
  have hce : c≠e := by
    intro h
    have hh := y.val.property
    change oriented A c e=true at hh
    rw [← h,oriented_no_loops] at hh
    contradiction
  refine ⟨a,b,c,e,A a e,ha,hb,hc,he,hab,neq a ha c hc,neq a ha e he,
    neq b hb c hc,neq b hb e he,hce,ab.1,ab.2,ce.1,ce.2,rfl,?_,?_,?_⟩
  · exact (cross_symmetric A C D hC hD hne a e ha he).symm
  · exact hcross.symm
  · exact (cross_symmetric A C D hC hD hne b c hb hc).symm.trans hcross.symm

structure RepairData {V : Type*} (A : V → V → Bool) where
  a : V
  b : V
  c : V
  e : V
  full : Bool
  hab' : a≠b
  hac' : a≠c
  hae' : a≠e
  hbc' : b≠c
  hbe' : b≠e
  hce' : c≠e
  hab : A a b=true
  hba : A b a=false
  hce : A c e=true
  hec : A e c=false
  hae : A a e=full
  hea : A e a=full
  hbc : A b c=full
  hcb : A c b=full

noncomputable def RepairData.repaired {V : Type*} {A : V → V → Bool} (r : RepairData A) :=
  Repair A r.a r.b r.c r.e r.full

open RepairData

theorem repair_preserves_rows_cols {V : Type*} [Fintype V] {A : V → V → Bool}
    (r : RepairData A) (v : V) :
    rowZ r.repaired v=rowZ A v ∧ colZ r.repaired v=colZ A v := by
  rcases r with ⟨a,b,c,e,full,hab',hac',hae',hbc',hbe',hce',hab,hba,hce,hec,hae,hea,hbc,hcb⟩
  cases full
  · exact ⟨switch_row A a c b e hac' hbe' hab hce hae hcb v,
      switch_col A a c b e hac' hbe' hab hce hae hcb v⟩
  · exact ⟨switch_row A b e c a hbe' hac'.symm hbc hea hba hec v,
      switch_col A b e c a hbe' hac'.symm hbc hea hba hec v⟩

theorem repair_preserves_balanced {V : Type*} [Fintype V] {A : V → V → Bool}
    (r : RepairData A) (hA : Balanced A) : Balanced r.repaired := by
  intro v
  rw [(repair_preserves_rows_cols r v).1,(repair_preserves_rows_cols r v).2,hA v]

theorem repair_preserves_no_loops {V : Type*} {A : V → V → Bool}
    (r : RepairData A) (hA : ∀ v,A v v=false) : ∀ v,r.repaired v v=false := by
  intro v
  have hba' := r.hab'.symm
  have hca' := r.hac'.symm
  have hea' := r.hae'.symm
  have hcb' := r.hbc'.symm
  have heb' := r.hbe'.symm
  have hec' := r.hce'.symm
  have hh : ¬((v=r.a ∨ v=r.c) ∧ (v=r.b ∨ v=r.e)) := by
    rintro ⟨h|h,h'|h'⟩ <;> simp_all
  have hh' : ¬((v=r.b ∨ v=r.e) ∧ (v=r.c ∨ v=r.a)) := by
    rintro ⟨h|h,h'|h'⟩ <;> simp_all
  cases hfull : r.full <;> simp [repaired,Repair,hfull,Switch,hh,hh',hA]

theorem repaired_oriented {V : Type*} {A : V → V → Bool} (r : RepairData A) :
    oriented r.repaired=Switch (oriented A) r.a r.c r.b r.e :=
  oriented_repair A r.a r.b r.c r.e r.full r.hab' r.hac' r.hae' r.hbc' r.hbe' r.hce'
    r.hab r.hba r.hce r.hec r.hae r.hea r.hbc r.hcb

theorem repair_preserves_oriented_rows {V : Type*} [Fintype V] {A : V → V → Bool}
    (r : RepairData A) (v : V) : rowCount (oriented r.repaired) v=rowCount (oriented A) v := by
  have hab : oriented A r.a r.b=true := by simp [oriented,r.hab,r.hba]
  have hce : oriented A r.c r.e=true := by simp [oriented,r.hce,r.hec]
  have hae : oriented A r.a r.e=false := by simp [oriented,r.hae,r.hea]
  have hcb : oriented A r.c r.b=false := by simp [oriented,r.hcb,r.hbc]
  have h := switch_row (oriented A) r.a r.c r.b r.e r.hac' r.hbe' hab hce hae hcb v
  rw [← repaired_oriented r,rowZ_card,rowZ_card] at h
  exact_mod_cast h

theorem repair_preserves_weight {V : Type*} [Fintype V] {A : V → V → Bool}
    (r : RepairData A) (C : Finset V) : weight r.repaired C=weight A C := by
  unfold weight
  exact Finset.sum_congr rfl (fun v _ => repair_preserves_oriented_rows r v)

theorem repaired_arc_iff {V : Type*} {A : V → V → Bool} (r : RepairData A) (u v : V) :
    oriented r.repaired u v=true ↔
      (oriented A u v=true ∧ ¬(u=r.a ∧ v=r.b) ∧ ¬(u=r.c ∧ v=r.e)) ∨
      (u=r.a ∧ v=r.e) ∨ (u=r.c ∧ v=r.b) := by
  rw [repaired_oriented]
  have hab : oriented A r.a r.b=true := by simp [oriented,r.hab,r.hba]
  have hce : oriented A r.c r.e=true := by simp [oriented,r.hce,r.hec]
  have hae : oriented A r.a r.e=false := by simp [oriented,r.hae,r.hea]
  have hcb : oriented A r.c r.b=false := by simp [oriented,r.hcb,r.hbc]
  have hac' := r.hac'
  have hbe' := r.hbe'
  by_cases hu : u=r.a <;> by_cases hu' : u=r.c <;>
    by_cases hv : v=r.b <;> by_cases hv' : v=r.e <;> simp_all [Switch]

theorem component_avoiding_route {V : Type*} [Fintype V] (A : V → V → Bool)
    (p : Equiv.Perm (Arcs (oriented A))) (hp : ∀ e,source (p e)=target e)
    (C : Finset V) (hC : C∈components A) (e : From A C) (H : SimpleGraph V)
    (stay : ∀ f : From A C,f≠e → H.Reachable (source f.val) (target f.val)) :
    H.Reachable (source e.val) (target e.val) := by
  have route := removed_arc_ends_reachable
    (fun f : From A C => source f.val) (fun f : From A C => target f.val)
    (componentTransition A p hp C hC) (componentTransition_respects A p hp C hC) e
  apply reachable_of_adj_reachable _ H _ _ _ route
  intro u v hadj
  obtain ⟨_,h|h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hadj
  · obtain ⟨f,hf,rfl,rfl⟩ := h
    exact stay f hf
  · obtain ⟨f,hf,rfl,rfl⟩ := h
    exact (stay f hf).symm

structure ComponentRepair {V : Type*} [Fintype V] (A : V → V → Bool) extends RepairData A where
  C : Finset V
  D : Finset V
  hC : C∈components A
  hD : D∈components A
  hne : C≠D
  ha : a∈C
  hb : b∈C
  hc : c∈D
  he : e∈D

theorem repair_old_paths {V : Type*} [Fintype V] {A : V → V → Bool}
    (r : ComponentRepair A) (hA : Balanced A) :
    ∀ u v,(graph A).Reachable u v → (graph r.toRepairData.repaired).Reachable u v := by
  let R := r.toRepairData
  let H := graph R.repaired
  obtain ⟨p,hp⟩:=transition_exists A hA
  have hab : oriented A r.a r.b=true := by simp [oriented,r.hab,r.hba]
  have hce : oriented A r.c r.e=true := by simp [oriented,r.hce,r.hec]
  let x : From A r.C := ⟨⟨(r.a,r.b),hab⟩,r.ha⟩
  let y : From A r.D := ⟨⟨(r.c,r.e),hce⟩,r.hc⟩
  have dis := Finset.disjoint_left.mp (components_disjoint A r.C r.D r.hC r.hD r.hne)
  have route_x : H.Reachable r.a r.b := by
    apply component_avoiding_route A p hp r.C r.hC x H
    intro f hf
    apply (graph_adj_of_arc R.repaired _ _ _).reachable
    apply (repaired_arc_iff R _ _).mpr
    apply Or.inl
    refine ⟨f.val.property,?_,?_⟩
    · rintro ⟨hs,ht⟩
      apply hf
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hs ht
    · rintro ⟨hs,_⟩
      have hcC : r.c∈r.C := hs ▸ f.property
      exact dis hcC r.hc
  have route_y : H.Reachable r.c r.e := by
    apply component_avoiding_route A p hp r.D r.hD y H
    intro f hf
    apply (graph_adj_of_arc R.repaired _ _ _).reachable
    apply (repaired_arc_iff R _ _).mpr
    apply Or.inl
    refine ⟨f.val.property,?_,?_⟩
    · rintro ⟨hs,_⟩
      have haD : r.a∈r.D := hs ▸ f.property
      exact dis r.ha haD
    · rintro ⟨hs,ht⟩
      apply hf
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext hs ht
  have each_arc : ∀ u v,oriented A u v=true → H.Reachable u v := by
    intro u v huv
    by_cases hx : u=r.a ∧ v=r.b
    · simpa only [hx.1,hx.2] using route_x
    by_cases hy : u=r.c ∧ v=r.e
    · simpa only [hy.1,hy.2] using route_y
    exact (graph_adj_of_arc R.repaired u v ((repaired_arc_iff R u v).mpr
      (Or.inl ⟨huv,hx,hy⟩))).reachable
  apply reachable_of_adj_reachable (graph A) H
  intro u v hadj
  obtain ⟨_,h|h⟩:=(SimpleGraph.fromRel_adj _ _ _).mp hadj
  · exact each_arc u v h
  · exact (each_arc v u h).symm

theorem component_members_reachable {V : Type*} [Fintype V] (A : V → V → Bool)
    (C : Finset V) (hC : C∈components A) (u v : V) (hu : u∈C) (hv : v∈C) :
    (graph A).Reachable u v := by
  rw [← component_eq_of_member A C hC u hu] at hv
  exact (mem_component A u v).mp hv

theorem repair_components_update {V : Type*} [Fintype V] {A : V → V → Bool}
    (r : ComponentRepair A) (hA : Balanced A) (v : V) :
    component r.toRepairData.repaired v=
      if v∈r.C∪r.D then r.C∪r.D else component A v := by
  let R := r.toRepairData
  let G := graph A
  let H := graph R.repaired
  have cab := component_members_reachable A r.C r.hC r.a r.b r.ha r.hb
  have cce := component_members_reachable A r.D r.hD r.c r.e r.hc r.he
  have arc_join : ∀ u v,oriented R.repaired u v=true → Joined G r.a r.e u v := by
    intro u v huv
    rcases (repaired_arc_iff R u v).mp huv with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (graph_adj_of_arc A u v h.1).reachable
    · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _,SimpleGraph.Reachable.refl _⟩)
    · exact Or.inr (Or.inr ⟨cce,cab⟩)
  have new_edges : ∀ u v,H.Adj u v → Joined G r.a r.e u v := by
    intro u v hadj
    obtain ⟨_,h|h⟩:=(SimpleGraph.fromRel_adj _ _ _).mp hadj
    · exact arc_join u v h
    · exact joined_symm G r.a r.e v u (arc_join v u h)
  have cross : H.Reachable r.a r.e :=
    (graph_adj_of_arc R.repaired r.a r.e
      ((repaired_arc_iff R r.a r.e).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))).reachable
  have change:=reachSet_update G H r.a r.e
    (reachable_iff_joined G H r.a r.e (repair_old_paths r hA) new_edges cross) v
  change component R.repaired v=
    if v∈component A r.a∪component A r.e then component A r.a∪component A r.e else component A v at change
  rwa [component_eq_of_member A r.C r.hC r.a r.ha,
    component_eq_of_member A r.D r.hD r.e r.he] at change

theorem repair_odd_components {V : Type*} [Fintype V] {A : V → V → Bool}
    (r : ComponentRepair A) (hA : Balanced A)
    (hoddC : Odd (weight A r.C)) (hoddD : Odd (weight A r.D)) :
    oddComponents r.toRepairData.repaired=((oddComponents A).erase r.C).erase r.D := by
  let R := r.toRepairData
  have even_union : Even (weight R.repaired (r.C∪r.D)) := by
    rw [repair_preserves_weight]
    unfold weight
    rw [Finset.sum_union (components_disjoint A r.C r.D r.hC r.hD r.hne)]
    exact hoddC.add_odd hoddD
  ext X
  simp only [Finset.mem_erase,ne_eq]
  constructor
  · intro hx
    obtain ⟨hcomp,hodd⟩:=Finset.mem_filter.mp hx
    obtain ⟨v,_,hv⟩:=Finset.mem_image.mp hcomp
    have update:=repair_components_update r hA v
    rw [hv] at update
    by_cases hvin : v∈r.C∪r.D
    · rw [if_pos hvin] at update
      rw [update] at hodd
      exact ((Nat.not_even_iff_odd.mpr hodd) even_union).elim
    · rw [if_neg hvin] at update
      have oldmem : X∈components A := by rw [update];exact component_mem_components A v
      have oldodd : Odd (weight A X) := by
        rwa [repair_preserves_weight] at hodd
      have hvX : v∈X := by rw [update];exact self_mem_component A v
      have hnC : X≠r.C := by
        intro heq
        rw [heq] at hvX
        exact hvin (Finset.mem_union_left _ hvX)
      have hnD : X≠r.D := by
        intro heq
        rw [heq] at hvX
        exact hvin (Finset.mem_union_right _ hvX)
      exact ⟨hnD,hnC,Finset.mem_filter.mpr ⟨oldmem,oldodd⟩⟩
  · rintro ⟨hnD,hnC,hx⟩
    obtain ⟨hcomp,hodd⟩:=Finset.mem_filter.mp hx
    obtain ⟨v,_,hv⟩:=Finset.mem_image.mp hcomp
    have hvX : v∈X := by rw [← hv];exact self_mem_component A v
    have hvin : v∉r.C∪r.D := by
      intro h
      rcases Finset.mem_union.mp h with hc|hd
      · exact hnC (hv.symm.trans (component_eq_of_member A r.C r.hC v hc))
      · exact hnD (hv.symm.trans (component_eq_of_member A r.D r.hD v hd))
    have update : component R.repaired v=X := by
      simpa only [if_neg hvin,hv] using repair_components_update r hA v
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · rw [← update]
      exact component_mem_components R.repaired v
    · rwa [repair_preserves_weight]

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch RepairData

theorem exists_component_repair {V : Type*} [Fintype V] (A : V → V → Bool)
    (hA : Balanced A) (C D : Finset V)
    (hC : C∈oddComponents A) (hD : D∈oddComponents A) (hne : C≠D) :
    ∃ r : ComponentRepair A,r.C=C ∧ r.D=D := by
  obtain ⟨hc,hoC⟩:=Finset.mem_filter.mp hC
  obtain ⟨hd,hoD⟩:=Finset.mem_filter.mp hD
  obtain ⟨a,b,c,e,full,ha,hb,hc',he,hab',hac',hae',hbc',hbe',hce',
    hab,hba,hce,hec,hae,hea,hbc,hcb⟩:=exists_compatible A hA C D hc hd hne hoC hoD
  exact ⟨{
    a:=a,b:=b,c:=c,e:=e,full:=full,hab':=hab',hac':=hac',hae':=hae',hbc':=hbc',
    hbe':=hbe',hce':=hce',hab:=hab,hba:=hba,hce:=hce,hec:=hec,hae:=hae,hea:=hea,hbc:=hbc,hcb:=hcb,
    C:=C,D:=D,hC:=hc,hD:=hd,hne:=hne,ha:=ha,hb:=hb,hc:=hc',he:=he},rfl,rfl⟩

noncomputable def oddVertices {V : Type*} [Fintype V] (A : V → V → Bool) : Finset V :=
  (oddComponents A).biUnion id

theorem repair_unchanged_outside {V : Type*} [Fintype V] {A : V → V → Bool}
    (r : ComponentRepair A) (v : V) (hvC : v∉r.C) (hvD : v∉r.D) (w : V) :
    r.toRepairData.repaired v w=A v w := by
  have hva : v≠r.a := by intro h;apply hvC;simpa only [h] using r.ha
  have hvb : v≠r.b := by intro h;apply hvC;simpa only [h] using r.hb
  have hvc : v≠r.c := by intro h;apply hvD;simpa only [h] using r.hc
  have hve : v≠r.e := by intro h;apply hvD;simpa only [h] using r.he
  cases hf : r.full <;> simp [repaired,Repair,Switch,hf,hva,hvb,hvc,hve]

theorem removed_components_protected {V : Type*} [Fintype V] {A : V → V → Bool}
    (r : ComponentRepair A) (hA : Balanced A)
    (hC : Odd (weight A r.C)) (hD : Odd (weight A r.D)) (v : V)
    (hv : v∈r.C∪r.D) : v∉oddVertices r.toRepairData.repaired := by
  intro h
  obtain ⟨X,hX,hvX⟩:=Finset.mem_biUnion.mp h
  rw [repair_odd_components r hA hC hD] at hX
  obtain ⟨hneD,hX⟩:=Finset.mem_erase.mp hX
  obtain ⟨hneC,hX⟩:=Finset.mem_erase.mp hX
  have hcomp := (Finset.mem_filter.mp hX).1
  rcases Finset.mem_union.mp hv with hvC|hvD
  · exact Finset.disjoint_left.mp (components_disjoint A X r.C hcomp r.hC hneC) hvX hvC
  · exact Finset.disjoint_left.mp (components_disjoint A X r.D hcomp r.hD hneD) hvX hvD

structure RepairCode (V : Type*) where
  x : V×V
  y : V×V
  full : Bool

noncomputable def decode {V : Type*} (B : V → V → Bool) : List (RepairCode V) → V → V → Bool
  | [] => B
  | q::qs => Recover (decode B qs) q.x q.y q.full

def codeTails {V : Type*} (qs : List (RepairCode V)) : List V :=
  qs.flatMap fun q => [q.x.1,q.y.1]

structure BatchOutput {V : Type*} [Fintype V] (A : V → V → Bool) (Cs : List (Finset V)) where
  B : V → V → Bool
  qs : List (RepairCode V)
  even : IsEven B
  length : qs.length*2=Cs.length
  tails : List.Forall₂ (fun C v => v∈C) Cs (codeTails qs)
  arcs : ∀ q∈qs,B q.x.1 q.x.2=true ∧ B q.y.1 q.y.2=true
  inverse : decode B qs=A
  rows : ∀ v,rowZ B v=rowZ A v
  cols : ∀ v,colZ B v=colZ A v
  orows : ∀ v,rowCount (oriented B) v=rowCount (oriented A) v
  loops : (∀ v,A v v=false) → ∀ v,B v v=false
  outside : ∀ v,v∉oddVertices A → ∀ w,B v w=A v w

theorem isEven_of_no_odd {V : Type*} [Fintype V] (A : V → V → Bool)
    (h : oddComponents A=∅) : IsEven A := by
  intro C hC
  apply Nat.not_odd_iff_even.mp
  intro hodd
  have hm : C∈oddComponents A := Finset.mem_filter.mpr ⟨hC,hodd⟩
  simpa [h] using hm

theorem oriented_implies_arc {V : Type*} (A : V → V → Bool) (u v : V)
    (h : oriented A u v=true) : A u v=true := by
  cases hu : A u v <;> simp_all [oriented]

theorem exists_batch {V : Type*} [Fintype V] (A : V → V → Bool)
    (Cs : List (Finset V)) (hA : Balanced A) (hn : Cs.Nodup)
    (heven : Even Cs.length) (hall : Cs.toFinset=oddComponents A) :
    Nonempty (BatchOutput A Cs) := by
  induction Cs using List.twoStepInduction generalizing A with
  | nil =>
    have hempty : oddComponents A=∅ := by simpa only [List.toFinset_nil] using hall.symm
    exact ⟨{
      B:=A,qs:=[],even:=isEven_of_no_odd A hempty,length:=rfl,tails:=List.Forall₂.nil,
      arcs:=by simp,inverse:=rfl,rows:=fun _ => rfl,cols:=fun _ => rfl,
      orows:=fun _ => rfl,loops:=fun h => h,outside:=by intros;rfl}⟩
  | singleton C => norm_num at heven
  | cons_cons C D Cs ih _ =>
    obtain ⟨hnC,hnDCs⟩:=List.nodup_cons.mp hn
    obtain ⟨hnD,hnCs⟩:=List.nodup_cons.mp hnDCs
    have hne : C≠D := by intro h;apply hnC;simp [h]
    have hnC' : C∉Cs := fun h => hnC (List.mem_cons_of_mem D h)
    have hC : C∈oddComponents A := by rw [← hall];simp
    have hD : D∈oddComponents A := by rw [← hall];simp
    obtain ⟨r,hrC,hrD⟩:=exists_component_repair A hA C D hC hD hne
    let R:=r.toRepairData
    have hoC : Odd (weight A r.C) := by rw [hrC];exact (Finset.mem_filter.mp hC).2
    have hoD : Odd (weight A r.D) := by rw [hrD];exact (Finset.mem_filter.mp hD).2
    have hall' : Cs.toFinset=oddComponents R.repaired := by
      rw [repair_odd_components r hA hoC hoD,hrC,hrD,← hall]
      simp [hne,hne.symm,hnC',hnD]
    have heven' : Even Cs.length := by
      rw [Nat.even_iff] at heven ⊢
      simp only [List.length_cons] at heven
      omega
    obtain ⟨out⟩:=ih R.repaired (repair_preserves_balanced R hA) hnCs heven' hall'
    let q : RepairCode V := ⟨(r.a,r.e),(r.c,r.b),r.full⟩
    have protected_a : r.a∉oddVertices R.repaired :=
      removed_components_protected r hA hoC hoD r.a (Finset.mem_union_left _ r.ha)
    have protected_c : r.c∉oddVertices R.repaired :=
      removed_components_protected r hA hoC hoD r.c (Finset.mem_union_right _ r.hc)
    have qa : out.B r.a r.e=true := by
      rw [out.outside r.a protected_a r.e]
      exact oriented_implies_arc R.repaired r.a r.e
        ((repaired_arc_iff R _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
    have qc : out.B r.c r.b=true := by
      rw [out.outside r.c protected_c r.b]
      exact oriented_implies_arc R.repaired r.c r.b
        ((repaired_arc_iff R _ _).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩)))
    refine ⟨{
      B:=out.B,qs:=q::out.qs,even:=out.even,length:=?_,tails:=?_,arcs:=?_,
      inverse:=?_,rows:=?_,cols:=?_,orows:=?_,loops:=?_,outside:=?_}⟩
    · simp only [List.length_cons]
      have hl:=out.length
      omega
    · change List.Forall₂ (fun C v => v∈C) (C::D::Cs) (r.a::r.c::codeTails out.qs)
      exact List.Forall₂.cons (by simpa only [hrC] using r.ha)
        (List.Forall₂.cons (by simpa only [hrD] using r.hc) out.tails)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨qa,qc⟩
      · exact out.arcs z hz
    · change Recover (decode out.B out.qs) (r.a,r.e) (r.c,r.b) r.full=A
      rw [out.inverse]
      exact recover_repair A r.a r.b r.c r.e r.full
    · intro v
      exact (out.rows v).trans (repair_preserves_rows_cols R v).1
    · intro v
      exact (out.cols v).trans (repair_preserves_rows_cols R v).2
    · intro v
      exact (out.orows v).trans (repair_preserves_oriented_rows R v)
    · intro h
      exact out.loops (repair_preserves_no_loops R h)
    · intro v hv w
      have hvC : v∉r.C := by
        intro hh
        exact hv (Finset.mem_biUnion.mpr ⟨r.C,by simpa only [hrC] using hC,hh⟩)
      have hvD : v∉r.D := by
        intro hh
        exact hv (Finset.mem_biUnion.mpr ⟨r.D,by simpa only [hrD] using hD,hh⟩)
      have hvnew : v∉oddVertices R.repaired := by
        intro hh
        obtain ⟨X,hX,hvX⟩:=Finset.mem_biUnion.mp hh
        rw [repair_odd_components r hA hoC hoD] at hX
        have hXold := (Finset.mem_erase.mp (Finset.mem_erase.mp hX).2).2
        exact hv (Finset.mem_biUnion.mpr ⟨X,hXold,hvX⟩)
      exact (out.outside v hvnew w).trans (repair_unchanged_outside r v hvC hvD w)

theorem batch_order_recovery {V : Type*} [Fintype V] (A : V → V → Bool)
    (Cs : List (Finset V)) (hall : Cs.toFinset=oddComponents A) (out : BatchOutput A Cs) :
    Cs=(codeTails out.qs).map (component A) := by
  have recover : ∀ (Cs : List (Finset V)) (vs : List V),
      List.Forall₂ (fun C v => v∈C) Cs vs →
      (∀ C∈Cs,C∈components A) → Cs=vs.map (component A) := by
    intro Cs vs hr
    induction hr with
    | nil => intro _;rfl
    | @cons C v Cs vs hv hr ih =>
      intro hc
      simp only [List.map_cons]
      congr 1
      · exact (component_eq_of_member A C (hc C (by simp)) v hv).symm
      · exact ih (fun X hX => hc X (List.mem_cons_of_mem _ hX))
  apply recover Cs _ out.tails
  intro C hC
  have : C∈oddComponents A := by rw [← hall];exact List.mem_toFinset.mpr hC
  exact (Finset.mem_filter.mp this).1

noncomputable def arcCode {V : Type*} [Fintype V] {A : V → V → Bool}
    {Cs : List (Finset V)} (out : BatchOutput A Cs) (t : ℕ) (ht : out.qs.length=t) :
    Fin t → Arcs out.B × Arcs out.B × Bool := fun i =>
  let q:=out.qs[i.val]'(by omega)
  let hq:=out.arcs q (List.getElem_mem (by omega))
  (⟨q.x,hq.1⟩,⟨q.y,hq.2⟩,q.full)

def forgetCode {V : Type*} {B : V → V → Bool} {t : ℕ}
    (code : Fin t → Arcs B × Arcs B × Bool) : List (RepairCode V) :=
  List.ofFn fun i => ⟨(code i).1.val,(code i).2.1.val,(code i).2.2⟩

theorem forget_arcCode {V : Type*} [Fintype V] {A : V → V → Bool}
    {Cs : List (Finset V)} (out : BatchOutput A Cs) (t : ℕ) (ht : out.qs.length=t) :
    forgetCode (arcCode out t ht)=out.qs := by
  apply List.ext_getElem
  · simpa only [forgetCode,List.length_ofFn] using ht.symm
  · intro i hi hi'
    simp only [forgetCode,List.getElem_ofFn,arcCode]

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch RepairData

abbrev Layer {V : Type*} [Fintype V] (P : (V → V → Bool) → Prop) (q : ℕ) :=
  {A : V → V → Bool // P A ∧ (oddComponents A).card=q}

abbrev EvenMatrices {V : Type*} [Fintype V] (P : (V → V → Bool) → Prop) :=
  {A : V → V → Bool // P A ∧ IsEven A}

noncomputable def layerEnumeration {V : Type*} [Fintype V] {P : (V → V → Bool) → Prop}
    {q : ℕ} (A : Layer P q) : Fin q ≃ (oddComponents A.val) :=
  Fintype.equivOfCardEq (by simp [A.property.2])

noncomputable def orderList {V : Type*} [Fintype V] {P : (V → V → Bool) → Prop}
    {q : ℕ} (A : Layer P q) (σ : Equiv.Perm (Fin q)) : List (Finset V) :=
  List.ofFn fun i => (layerEnumeration A (σ i)).val

theorem orderList_length {V : Type*} [Fintype V] {P : (V → V → Bool) → Prop}
    {q : ℕ} (A : Layer P q) (σ : Equiv.Perm (Fin q)) : (orderList A σ).length=q := by
  simp [orderList]

theorem orderList_nodup {V : Type*} [Fintype V] {P : (V → V → Bool) → Prop}
    {q : ℕ} (A : Layer P q) (σ : Equiv.Perm (Fin q)) : (orderList A σ).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j hij
  exact σ.injective ((layerEnumeration A).injective (Subtype.ext hij))

theorem orderList_all {V : Type*} [Fintype V] {P : (V → V → Bool) → Prop}
    {q : ℕ} (A : Layer P q) (σ : Equiv.Perm (Fin q)) :
    (orderList A σ).toFinset=oddComponents A.val := by
  ext C
  simp only [List.mem_toFinset,orderList,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩
    exact (layerEnumeration A (σ i)).property
  · intro hC
    refine ⟨σ.symm ((layerEnumeration A).symm ⟨C,hC⟩),?_⟩
    simp

theorem orderList_injective {V : Type*} [Fintype V] {P : (V → V → Bool) → Prop}
    {q : ℕ} (A : Layer P q) : Function.Injective (orderList A) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  apply (layerEnumeration A).injective
  apply Subtype.ext
  exact congrFun (List.ofFn_injective h) i

noncomputable def recoveredKey {V : Type*} [Fintype V] {P : (V → V → Bool) → Prop}
    {t : ℕ} (z : Σ B : EvenMatrices P,Fin t → Arcs B.val × Arcs B.val × Bool) :
    (V → V → Bool) × List (Finset V) :=
  let qs:=forgetCode z.2
  let A:=decode z.1.val qs
  (A,(codeTails qs).map (component A))

/-- This supplies the actual graph-theoretic injection behind factorial cancellation.
The family predicate may fix both full and oriented vertex degrees. -/
theorem repair_layer_count {V : Type*} [Fintype V]
    (P : (V → V → Bool) → Prop) (hbalance : ∀ A,P A → Balanced A)
    (hinvariant : ∀ A Cs (out : BatchOutput A Cs),P A → P out.B)
    (N t : ℕ) (hN : ∀ A,P A → Fintype.card (Arcs A)=N) :
    Fintype.card (Layer P (2*t))*(2*t).factorial ≤
      Fintype.card (EvenMatrices P)*N^(2*t)*2^t := by
  classical
  let I:=Layer P (2*t)
  let complete : ∀ x : I×Equiv.Perm (Fin (2*t)),BatchOutput x.1.val (orderList x.1 x.2) :=
    fun x => Classical.choice (exists_batch x.1.val (orderList x.1 x.2)
      (hbalance _ x.1.property.1) (orderList_nodup x.1 x.2)
      (by rw [orderList_length];exact even_two_mul t) (orderList_all x.1 x.2))
  let len : ∀ x : I×Equiv.Perm (Fin (2*t)),(complete x).qs.length=t := by
    intro x
    have h:=(complete x).length
    rw [orderList_length] at h
    omega
  let enc : I×Equiv.Perm (Fin (2*t)) →
      (Σ B : EvenMatrices P,Fin t → Arcs B.val × Arcs B.val × Bool) := fun x =>
    ⟨⟨(complete x).B,hinvariant _ _ (complete x) x.1.property.1,(complete x).even⟩,
      arcCode (complete x) t (len x)⟩
  have key : ∀ x : I×Equiv.Perm (Fin (2*t)),
      recoveredKey (enc x)=(x.1.val,orderList x.1 x.2) := by
    intro x
    dsimp only [enc,recoveredKey]
    rw [forget_arcCode,(complete x).inverse]
    rw [← batch_order_recovery x.1.val _ (orderList_all x.1 x.2) (complete x)]
  have inj : Function.Injective enc := by
    intro x y h
    have hkey : (x.1.val,orderList x.1 x.2)=(y.1.val,orderList y.1 y.2) := by
      rw [← key x,← key y,h]
    rcases x with ⟨A,σ⟩
    rcases y with ⟨B,τ⟩
    have hAB : A=B := Subtype.ext (congrArg Prod.fst hkey)
    subst B
    have hστ : σ=τ := orderList_injective A (congrArg Prod.snd hkey)
    subst τ
    rfl
  have h:=Fintype.card_le_of_injective enc inj
  have hc : ∀ B : EvenMatrices P,Fintype.card (Arcs B.val)=N :=
    fun B => hN B.val B.property.1
  have hp : (N*(N*2))^t=N^(2*t)*2^t := by
    rw [mul_pow,mul_pow,show 2*t=t+t by omega,pow_add]
    ring
  simpa [Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,Fintype.card_sigma,
    hc,hp,Finset.sum_const,mul_assoc,I] using h

end DigraphModelResearch



namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch

theorem odd_components_le_vertices {V : Type*} [Fintype V] (A : V → V → Bool) :
    (oddComponents A).card≤Fintype.card V := by
  calc
    _ ≤ (components A).card := Finset.card_filter_le _ _
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = _ := Finset.card_univ

theorem components_cover {V : Type*} [Fintype V] (A : V → V → Bool) :
    (components A).biUnion id=Finset.univ := by
  ext v
  simp only [Finset.mem_univ,iff_true]
  exact Finset.mem_biUnion.mpr ⟨component A v,component_mem_components A v,self_mem_component A v⟩

theorem component_weight_sum {V : Type*} [Fintype V] (A : V → V → Bool) :
    (∑ C∈components A,weight A C)=Fintype.card (Arcs (oriented A)) := by
  have hd : (↑(components A) : Set (Finset V)).PairwiseDisjoint id := by
    intro C hC D hD hne
    exact components_disjoint A C D hC hD hne
  have hs:=Finset.sum_biUnion (f:=rowCount (oriented A)) hd
  rw [components_cover] at hs
  rw [arcs_card]
  calc
    _ = ∑ v,rowCount (oriented A) v := hs.symm
    _ = _ := by simp only [rowCount,Fintype.card_subtype]

theorem odd_components_even {V : Type*} [Fintype V] (A : V → V → Bool)
    (h : Even (Fintype.card (Arcs (oriented A)))) : Even (oddComponents A).card := by
  rw [← component_weight_sum] at h
  exact (Finset.even_sum_iff_even_card_odd (weight A)).mp h

theorem symmetric_arc_card_even {V : Type*} [Fintype V] (A : V → V → Bool)
    (hsymm : ∀ u v,A u v=A v u) (hloop : ∀ v,A v v=false) :
    Even (Fintype.card (Arcs A)) := by
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  apply Nat.not_odd_iff_even.mp
  intro hodd
  let p : Equiv.Perm (Arcs A) := {
    toFun:=fun e => ⟨e.val.swap,by simpa only [Prod.fst_swap,Prod.snd_swap,hsymm] using e.property⟩
    invFun:=fun e => ⟨e.val.swap,by simpa only [Prod.fst_swap,Prod.snd_swap,hsymm] using e.property⟩
    left_inv:=by intro e;rfl
    right_inv:=by intro e;rfl}
  obtain ⟨e,h⟩:=odd_card_same_colour p (fun e => decide (e.val.1<e.val.2)) hodd
  have hne : e.val.1≠e.val.2 := by
    intro heq
    have he:=e.property
    rw [heq,hloop] at he
    contradiction
  change decide (e.val.2<e.val.1)=decide (e.val.1<e.val.2) at h
  have hiff : e.val.2<e.val.1 ↔ e.val.1<e.val.2 := by simpa only [decide_eq_decide] using h
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact (not_lt_of_ge hlt.le) (hiff.mpr hlt)
  · exact (not_lt_of_ge hgt.le) (hiff.mp hgt)

theorem arc_card_partition {V : Type*} [Fintype V] (A : V → V → Bool) :
    Fintype.card (Arcs (oriented A))+Fintype.card (Arcs (common A))=Fintype.card (Arcs A) := by
  have rows : ∀ v,rowZ (oriented A) v+rowZ (common A) v=rowZ A v := by
    intro v
    unfold rowZ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => oriented_common_partition A v w)
  have hs:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun v _ => rows v)
  simp only [Finset.sum_add_distrib,rowZ_card] at hs
  rw [arcs_card,arcs_card,arcs_card]
  simp only [Fintype.card_subtype]
  exact_mod_cast hs

theorem oriented_arc_card_even {V : Type*} [Fintype V] (A : V → V → Bool)
    (hloop : ∀ v,A v v=false) (h : Even (Fintype.card (Arcs A))) :
    Even (Fintype.card (Arcs (oriented A))) := by
  have hc := symmetric_arc_card_even (common A) (common_symm A) (by intro v;simp [common,hloop])
  have hp := arc_card_partition A
  rw [Nat.even_iff] at h hc ⊢
  omega

end DigraphModelResearch


namespace DigraphEulerResearch

open scoped BigOperators Classical

theorem coloured_transport_injection {A B V W : Type*}
    (s t : A → V) (s' t' : B → W) (e : A≃B) (f : V → W)
    (hs : ∀ a,s' (e a)=f (s a)) (ht : ∀ a,t' (e a)=f (t a)) :
    ∃ enc : ColouredTransitions s t → ColouredTransitions s' t',Function.Injective enc := by
  let enc : ColouredTransitions s t → ColouredTransitions s' t' := fun pc =>
    ⟨(e.symm.trans (pc.val.1.trans e),fun b => pc.val.2 (e.symm b)),by
      constructor
      · intro b
        change s' (e (pc.val.1 (e.symm b)))=t' b
        rw [hs,pc.property.1,← ht,e.apply_symm_apply]
      · intro b
        change pc.val.2 (e.symm (e (pc.val.1 (e.symm b))))= !(pc.val.2 (e.symm b))
        rw [e.symm_apply_apply,pc.property.2]⟩
  refine ⟨enc,?_⟩
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · apply Equiv.ext
    intro a
    have hh:=congrArg (fun pc : ColouredTransitions s' t' => e.symm (pc.val.1 (e a))) h
    simpa only [enc,Equiv.trans_apply,e.symm_apply_apply] using hh
  · funext a
    have hh:=congrArg (fun pc : ColouredTransitions s' t' => pc.val.2 (e a)) h
    simpa only [enc,e.symm_apply_apply] using hh

theorem coloured_sigma_injection {I : Type*} (A V : I → Type*) (W : Type*)
    (s t : ∀ i,A i → V i) (f : ∀ i,V i → W) :
    ∃ enc : (∀ i,ColouredTransitions (s i) (t i)) →
      ColouredTransitions (fun a : Σ i,A i => f a.1 (s a.1 a.2))
        (fun a : Σ i,A i => f a.1 (t a.1 a.2)),Function.Injective enc := by
  let enc : (∀ i,ColouredTransitions (s i) (t i)) →
      ColouredTransitions (fun a : Σ i,A i => f a.1 (s a.1 a.2))
        (fun a : Σ i,A i => f a.1 (t a.1 a.2)) := fun pc =>
    ⟨(Equiv.sigmaCongrRight (fun i => (pc i).val.1),fun a => (pc a.1).val.2 a.2),by
      constructor
      · rintro ⟨i,a⟩
        change f i (s i ((pc i).val.1 a))=f i (t i a)
        rw [(pc i).property.1]
      · rintro ⟨i,a⟩
        exact (pc i).property.2 a⟩
  refine ⟨enc,?_⟩
  intro x y h
  funext i
  apply Subtype.ext
  apply Prod.ext
  · apply Equiv.ext
    intro a
    have hh:=congrArg (fun pc => pc.val.1 ⟨i,a⟩) h
    change (⟨i,(x i).val.1 a⟩ : Σ i,A i)=⟨i,(y i).val.1 a⟩ at hh
    exact eq_of_heq (Sigma.mk.inj hh).2
  · funext a
    exact congrArg (fun pc => pc.val.2 ⟨i,a⟩) h

end DigraphEulerResearch

namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEulerResearch

def fromSource {V : Type*} (A : V → V → Bool) (C : Finset V) : From A C → C :=
  fun e => ⟨source e.val,e.property⟩

def fromTarget {V : Type*} [Fintype V] (A : V → V → Bool) (C : Finset V)
    (hC : C∈components A) : From A C → C := fun e =>
  ⟨target e.val,(arc_component_membership A C hC _ _ e.val.property).mp e.property⟩

noncomputable def componentArcEquiv {V : Type*} [Fintype V] (A : V → V → Bool) :
    (Σ C : components A,From A C.val)≃Arcs (oriented A) where
  toFun x := x.2.val
  invFun e := ⟨⟨component A (source e),component_mem_components A (source e)⟩,
    ⟨e,self_mem_component A (source e)⟩⟩
  left_inv := by
    rintro ⟨⟨C,hC⟩,⟨e,he⟩⟩
    have hh:=component_eq_of_member A C hC (source e) he
    cases hh
    rfl
  right_inv := by intro e;rfl

theorem from_graph_eq {V : Type*} [Fintype V] (A : V → V → Bool) (C : Finset V)
    (hC : C∈components A) :
    Undirected (fromSource A C) (fromTarget A C hC)=(graph A).induce (C : Set V) := by
  ext u v
  change (Undirected (fromSource A C) (fromTarget A C hC)).Adj u v ↔ (graph A).Adj u.val v.val
  constructor
  · intro h
    obtain ⟨_,h|h⟩:=(SimpleGraph.fromRel_adj _ _ _).mp h
    · obtain ⟨e,hs,ht⟩:=h
      have hs':=congrArg Subtype.val hs
      have ht':=congrArg Subtype.val ht
      change source e.val=u.val at hs'
      change target e.val=v.val at ht'
      rw [← hs',← ht']
      exact graph_adj_of_arc A _ _ e.val.property
    · obtain ⟨e,hs,ht⟩:=h
      have hs':=congrArg Subtype.val hs
      have ht':=congrArg Subtype.val ht
      change source e.val=v.val at hs'
      change target e.val=u.val at ht'
      rw [← hs',← ht']
      exact (graph_adj_of_arc A _ _ e.val.property).symm
  · intro h
    have hne : u≠v := by intro heq;subst v;exact h.ne rfl
    apply (SimpleGraph.fromRel_adj _ _ _).mpr
    refine ⟨hne,?_⟩
    obtain ⟨_,h|h⟩:=(SimpleGraph.fromRel_adj _ _ _).mp h
    · let e : From A C := ⟨⟨(u.val,v.val),h⟩,u.property⟩
      exact Or.inl ⟨e,Subtype.ext rfl,Subtype.ext rfl⟩
    · let e : From A C := ⟨⟨(v.val,u.val),h⟩,v.property⟩
      exact Or.inr ⟨e,Subtype.ext rfl,Subtype.ext rfl⟩

theorem reachable_induce_component {V : Type*} [Fintype V] (A : V → V → Bool)
    (C : Finset V) (hC : C∈components A) (u v : C) :
    ((graph A).induce (C : Set V)).Reachable u v := by
  obtain ⟨walk⟩:=component_members_reachable A C hC u.val v.val u.property v.property
  have lift : ∀ {x y : V},(graph A).Walk x y →
      ∀ (hx : x∈C) (hy : y∈C),((graph A).induce (C : Set V)).Walk ⟨x,hx⟩ ⟨y,hy⟩ := by
    intro x y path
    induction path with
    | nil => intro hx hy;exact SimpleGraph.Walk.nil
    | @cons x y z hxy path ih =>
      intro hx hz
      have hy : y∈C := by
        rw [← component_eq_of_member A C hC x hx]
        exact (mem_component A x y).mpr hxy.reachable
      have hedge : ((graph A).induce (C : Set V)).Adj ⟨x,hx⟩ ⟨y,hy⟩ := hxy
      exact SimpleGraph.Walk.cons hedge (ih hy hz)
  exact (lift walk u.property v.property).reachable

def fromOutEquiv {V : Type*} (A : V → V → Bool) (C : Finset V) (v : C) :
    {e : From A C // fromSource A C e=v} ≃ {w : V // oriented A v.val w=true} where
  toFun e := ⟨target e.val.val,by
    have h:=e.val.val.property
    have hs:=congrArg Subtype.val e.property
    change source e.val.val=v.val at hs
    change oriented A (source e.val.val) (target e.val.val)=true at h
    rwa [hs] at h⟩
  invFun w := ⟨⟨⟨(v.val,w.val),w.property⟩,v.property⟩,Subtype.ext rfl⟩
  left_inv := by
    rintro ⟨⟨⟨⟨u,w⟩,h⟩,hu⟩,hs⟩
    have huv:=congrArg Subtype.val hs
    change u=v.val at huv
    subst u
    rfl
  right_inv := by intro w;rfl

theorem from_out_card {V : Type*} [Fintype V] (A : V → V → Bool) (C : Finset V) (v : C) :
    Fintype.card {e : From A C // fromSource A C e=v}=rowCount (oriented A) v.val := by
  rw [Fintype.card_congr (fromOutEquiv A C v)]
  simp only [Fintype.card_subtype,rowCount]

theorem from_out_nat_card {V : Type*} [Fintype V] (A : V → V → Bool) (C : Finset V) (v : C) :
    Nat.card {e : From A C // fromSource A C e=v}=rowCount (oriented A) v.val := by
  rw [Nat.card_congr (fromOutEquiv A C v),Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype,rowCount]

theorem component_coloured_lower {V : Type*} [Fintype V] (A : V → V → Bool)
    (hA : Balanced A) (C : Finset V) (hC : C∈components A) (heven : Even (weight A C)) :
    (∏ v : C,(rowCount (oriented A) v.val-1).factorial) ≤
      Nat.card (ColouredTransitions (fromSource A C) (fromTarget A C hC)) := by
  classical
  by_cases hne : Nonempty (From A C)
  · obtain ⟨p,hp⟩:=transition_exists A hA
    let q:=componentTransition A p hp C hC
    have hq : ∀ a,fromSource A C (q a)=fromTarget A C hC a :=
      fun a => Subtype.ext (componentTransition_respects A p hp C hC a)
    let first:=Classical.choice hne
    have weak : ∀ v,(Undirected (fromSource A C) (fromTarget A C hC)).Reachable v (fromSource A C first) := by
      intro v
      rw [from_graph_eq]
      exact reachable_induce_component A C hC v _
    have hev : Even (Fintype.card (From A C)) := by simpa only [from_card,weight] using heven
    have h:=connected_coloured_count_lower (fromSource A C) (fromTarget A C hC) q hq first weak hev
    simp only [Fintype.card_eq_nat_card] at h
    have hp : (∏ v : C,(Nat.card (DigraphOrderFamilyResearch.Out (fromSource A C) v)-1).factorial)=
        ∏ v : C,(rowCount (oriented A) v.val-1).factorial := by
      apply Finset.prod_congr rfl
      intro v _
      rw [from_out_nat_card A C v]
    exact hp.symm.le.trans h
  · letI : IsEmpty (From A C) := not_nonempty_iff.mp hne
    have hc : ∀ v : C,rowCount (oriented A) v.val=0 := by
      intro v
      rw [← from_out_card A C v]
      exact Fintype.card_of_isEmpty
    have pc : Nonempty (ColouredTransitions (fromSource A C) (fromTarget A C hC)) :=
      ⟨⟨(Equiv.refl _,fun _ => false),⟨fun a => isEmptyElim a,fun a => isEmptyElim a⟩⟩⟩
    have hpos : 0<Nat.card (ColouredTransitions (fromSource A C) (fromTarget A C hC)) := by
      simpa only [Fintype.card_eq_nat_card] using (Fintype.card_pos_iff.mpr pc)
    simp only [hc,Nat.zero_sub,Nat.factorial_zero,Finset.prod_const_one]
    omega

theorem all_coloured_lower {V : Type*} [Fintype V] (A : V → V → Bool)
    (hA : Balanced A) (heven : IsEven A) :
    (∏ v,(rowCount (oriented A) v-1).factorial) ≤
      Nat.card (ColouredTransitions (source (A:=oriented A)) target) := by
  classical
  let S:=fun (C : components A) => fromSource A C.val
  let T:=fun (C : components A) => fromTarget A C.val C.property
  let SS := fun a : Σ C : components A,From A C.val => (S a.1 a.2).val
  let TT := fun a : Σ C : components A,From A C.val => (T a.1 a.2).val
  obtain ⟨enc,henc⟩:=coloured_sigma_injection
    (fun C : components A => From A C.val) (fun C : components A => C.val) V S T
    (fun _ => Subtype.val)
  obtain ⟨trans,htrans⟩:=coloured_transport_injection
    SS TT
    (source (A:=oriented A)) target (componentArcEquiv A) id (by intro a;rfl) (by intro a;rfl)
  have hprod : (∏ v,(rowCount (oriented A) v-1).factorial)=
      ∏ C : components A,∏ v : C.val,(rowCount (oriented A) v.val-1).factorial := by
    have hd : (↑(components A) : Set (Finset V)).PairwiseDisjoint id := by
      intro C hC D hD hne
      exact components_disjoint A C D hC hD hne
    have hb:=Finset.prod_biUnion (f:=fun v => (rowCount (oriented A) v-1).factorial) hd
    rw [components_cover] at hb
    calc
      _ = ∏ C∈components A,∏ v∈C,(rowCount (oriented A) v-1).factorial := hb
      _ = ∏ C : components A,∏ v∈C.val,(rowCount (oriented A) v-1).factorial :=
        (Finset.prod_coe_sort (components A) _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro C _
        exact (Finset.prod_coe_sort C.val _).symm
  calc
    _ = _ := hprod
    _ ≤ ∏ C : components A,Nat.card (ColouredTransitions (S C) (T C)) := by
      apply Finset.prod_le_prod
      · intros;exact Nat.zero_le _
      · intro C _
        exact component_coloured_lower A hA C.val C.property (heven C.val C.property)
    _ = Nat.card (∀ C : components A,ColouredTransitions (S C) (T C)) := (Nat.card_pi).symm
    _ ≤ _ := Nat.card_le_card_of_injective enc henc
    _ ≤ _ := Nat.card_le_card_of_injective trans htrans

end DigraphModelResearch



namespace DigraphAnalyticResearch

theorem count_bound_finish (n : ℕ) (x D G : ℝ) (hx : 0≤x) (hG : 0≤G)
    (hD : D≤G^2*(Real.exp 1*(1+4*x)*(1+2*x)^2)^n) :
    Real.sqrt D*Real.exp (-4*(n : ℝ)*Real.log (2+x))≤G := by
  have hb : 0<2+x := by linarith
  have he : Real.exp 1≤(2+x)^2 := by
    have := Real.exp_one_lt_three
    nlinarith [sq_nonneg x]
  have h1 : 1+4*x≤(2+x)^2 := by nlinarith [sq_nonneg x]
  have h2 : 1+2*x≤(2+x)^2 := by nlinarith [sq_nonneg x]
  have hbase : Real.exp 1*(1+4*x)*(1+2*x)^2≤(2+x)^8 := by
    calc
      _ ≤ (2+x)^2*((2+x)^2)*(((2+x)^2)^2) := by gcongr
      _ = _ := by ring
  have hsq : D≤(G*(2+x)^(4*n))^2 := by
    calc
      _ ≤ G^2*(Real.exp 1*(1+4*x)*(1+2*x)^2)^n := hD
      _ ≤ G^2*((2+x)^8)^n := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hbase n) (sq_nonneg G)
      _ = _ := by
        simp only [mul_pow,← pow_mul]
        congr 1
        congr 1
        omega
  have hroot : Real.sqrt D≤G*(2+x)^(4*n) :=
    (Real.sqrt_le_iff).mpr ⟨by positivity,hsq⟩
  have cancel : (2+x)^(4*n)*Real.exp (-4*(n : ℝ)*Real.log (2+x))=1 := by
    have hp : (2+x)^(4*n)=Real.exp ((4*n : ℕ)*Real.log (2+x)) := by
      rw [Real.exp_nat_mul,Real.exp_log hb]
    rw [hp,← Real.exp_add]
    have hz : ((4*n : ℕ) : ℝ)*Real.log (2+x)+(-4*(n : ℝ)*Real.log (2+x))=0 := by
      push_cast
      ring
    rw [hz,Real.exp_zero]
  calc
    _ ≤ (G*(2+x)^(4*n))*Real.exp (-4*(n : ℝ)*Real.log (2+x)) :=
      mul_le_mul_of_nonneg_right hroot (Real.exp_pos _).le
    _ = G := by rw [mul_assoc,cancel,mul_one]

end DigraphAnalyticResearch



namespace DigraphNormResearch

open scoped BigOperators Classical

def ones {n : ℕ} (f : Fin n → Bool) : ℕ := ∑ i,if f i then 1 else 0

theorem ones_cons {n : ℕ} (b : Bool) (f : Fin n → Bool) :
    ones (Fin.cons b f)=ones f+if b then 1 else 0 := by
  simp only [ones,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  omega

theorem ones_le {n : ℕ} (f : Fin n → Bool) : ones f≤n := by
  calc
    _ ≤ ∑ _ : Fin n,1 := Finset.sum_le_sum (by intro i _;split_ifs <;> omega)
    _ = _ := by simp

theorem sum_by_ones (n : ℕ) (g : ℕ → ℝ) :
    (∑ f : Fin n → Bool,g (ones f))=∑ k∈Finset.range (n+1),(n.choose k : ℝ)*g k := by
  induction n generalizing g with
  | zero => simp [ones]
  | succ n ih =>
    have split : (∑ f : Fin (n+1) → Bool,g (ones f))=
        (∑ f : Fin n → Bool,g (ones f))+(∑ f : Fin n → Bool,g (ones f+1)) := by
      have h:=((Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun f => g (ones f))).symm
      simpa [Fintype.sum_prod_type,Fin.consEquiv,ones_cons,add_comm] using h
    rw [split,ih g,ih (fun k => g (k+1))]
    simpa only [Nat.add_assoc] using
      (Finset.sum_choose_succ_mul (fun k _ => g k) n).symm

def localWeight (c k l : ℕ) : ℝ :=
  if k+l=c then (k.factorial : ℝ)*(c-k).factorial else 0

theorem squared_weight_sum (c : ℕ) :
    (∑ f : Fin c → Bool,∑ g : Fin c → Bool,localWeight c (ones f) (ones g)^2)=
      (c+1 : ℕ)*(c.factorial : ℝ)^2 := by
  have inner_dist (k : ℕ) : (∑ g : Fin c → Bool,localWeight c k (ones g)^2)=
      ∑ l∈Finset.range (c+1),(c.choose l : ℝ)*localWeight c k l^2 :=
    sum_by_ones c (fun l => localWeight c k l^2)
  simp_rw [inner_dist]
  rw [sum_by_ones c (fun k => ∑ l∈Finset.range (c+1),(c.choose l : ℝ)*localWeight c k l^2)]
  calc
    _ = ∑ _k∈Finset.range (c+1),(c.factorial : ℝ)^2 := ?_
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkc : k≤c := by have:=Finset.mem_range.mp hk;omega
  have hck : c-k∈Finset.range (c+1) := Finset.mem_range.mpr (by omega)
  have inner : (∑ l∈Finset.range (c+1),(c.choose l : ℝ)*localWeight c k l^2)=
      (c.choose (c-k) : ℝ)*((k.factorial : ℝ)*(c-k).factorial)^2 := by
    rw [Finset.sum_eq_single (c-k)]
    · simp [localWeight,Nat.add_sub_of_le hkc]
    · intro l hl hne
      have hn : k+l≠c := by omega
      simp [localWeight,hn]
    · intro hn
      exact (hn hck).elim
  rw [inner,Nat.choose_symm hkc]
  have hc : (c.choose k : ℝ)*(k.factorial : ℝ)*(c-k).factorial=(c.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkc
  calc
    _ = ((c.choose k : ℝ)*(k.factorial : ℝ)*(c-k).factorial)^2 := by ring
    _ = _ := by rw [hc]

end DigraphNormResearch



namespace DigraphLabelResearch

open scoped BigOperators Classical

abbrev LabelPerm {A L : Type*} (s t : A → L) :=
  {p : Equiv.Perm A // ∀ a,s (p a)=t a}

def labelFiberEquiv {A L : Type*} (s t : A → L) (p : LabelPerm s t) (l : L) :
    {a // t a=l} ≃ {a // s a=l} :=
  p.val.subtypeEquiv (fun a => by rw [p.property])

theorem label_counts_equal {A L : Type*} [Fintype A] (s t : A → L)
    (p : LabelPerm s t) (l : L) :
    Fintype.card {a // s a=l}=Fintype.card {a // t a=l} :=
  Fintype.card_congr (labelFiberEquiv s t p l).symm

theorem label_perm_count_le {A L : Type*} [Fintype A] [Fintype L] (s t : A → L) :
    Fintype.card (LabelPerm s t)≤∏ l,(Fintype.card {a // s a=l}).factorial := by
  classical
  by_cases h : Nonempty (LabelPerm s t)
  · let q:=Classical.choice h
    let enc : LabelPerm s t → (∀ l,Equiv.Perm {a // s a=l}) := fun p l =>
      (labelFiberEquiv s t q l).symm.trans (labelFiberEquiv s t p l)
    have inj : Function.Injective enc := by
      intro p r hpr
      apply Subtype.ext
      apply Equiv.ext
      intro a
      have hh:=congrArg (fun f => f (t a) (labelFiberEquiv s t q (t a) ⟨a,rfl⟩)) hpr
      dsimp only [enc,Equiv.trans_apply] at hh
      rw [Equiv.symm_apply_apply] at hh
      exact congrArg Subtype.val hh
    have hc:=Fintype.card_le_of_injective enc inj
    simpa only [Fintype.card_pi,Fintype.card_perm] using hc
  · haveI : IsEmpty (LabelPerm s t) := not_nonempty_iff.mp h
    simp only [Fintype.card_of_isEmpty,Nat.zero_le]

theorem label_perm_count_zero {A L : Type*} [Fintype A] (s t : A → L) (l : L)
    (hne : Fintype.card {a // s a=l}≠Fintype.card {a // t a=l}) :
    Fintype.card (LabelPerm s t)=0 := by
  haveI : IsEmpty (LabelPerm s t) := ⟨fun p => hne (label_counts_equal s t p l)⟩
  exact Fintype.card_of_isEmpty

end DigraphLabelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEulerResearch

noncomputable def coloured {V : Type*} (A : V → V → Bool)
    (colour : Arcs (oriented A) → Bool) (b : Bool) : V → V → Bool :=
  fun u v => if h : oriented A u v=true then decide (colour ⟨(u,v),h⟩=b) else false

theorem coloured_true {V : Type*} (A : V → V → Bool) (colour : Arcs (oriented A) → Bool)
    (b : Bool) (u v : V) : coloured A colour b u v=true ↔
      ∃ h : oriented A u v=true,colour ⟨(u,v),h⟩=b := by
  by_cases h : oriented A u v=true
  · simp [coloured,h]
  · simp [coloured,h]

theorem coloured_no_loops {V : Type*} (A : V → V → Bool) (colour : Arcs (oriented A) → Bool)
    (b : Bool) (v : V) : coloured A colour b v v=false := by
  simp [coloured,oriented_no_loops]

theorem coloured_no_reverse {V : Type*} (A : V → V → Bool) (colour : Arcs (oriented A) → Bool)
    (b : Bool) (u v : V) (h : coloured A colour b u v=true) : coloured A colour b v u=false := by
  obtain ⟨ho,_⟩:=(coloured_true A colour b u v).mp h
  simp [coloured,oriented_no_reverse A u v ho]

theorem coloured_partition {V : Type*} (A : V → V → Bool) (colour : Arcs (oriented A) → Bool)
    (u v : V) : zEntry (coloured A colour true) u v+zEntry (coloured A colour false) u v=
      zEntry (oriented A) u v := by
  by_cases h : oriented A u v=true
  · cases hc : colour ⟨(u,v),h⟩ <;> simp [coloured,zEntry,h,hc]
  · have ho : oriented A u v=false := by cases hh : oriented A u v <;> simp_all
    simp [coloured,zEntry,h,ho]

def colouredOutEquiv {V : Type*} (A : V → V → Bool) (colour : Arcs (oriented A) → Bool)
    (b : Bool) (v : V) :
    {e : Arcs (oriented A) // source e=v ∧ colour e=b} ≃ {w // coloured A colour b v w=true} where
  toFun e := ⟨target e.val,by
    rcases e with ⟨⟨⟨u,w⟩,hu⟩,hs,hc⟩
    change u=v at hs
    subst u
    exact (coloured_true A colour b v w).mpr ⟨hu,hc⟩⟩
  invFun w := ⟨⟨(v,w.val),by
    obtain ⟨h,_⟩:=(coloured_true A colour b v w.val).mp w.property
    exact h⟩,rfl,by
    obtain ⟨_,hc⟩:=(coloured_true A colour b v w.val).mp w.property
    exact hc⟩
  left_inv := by
    rintro ⟨⟨⟨u,w⟩,hu⟩,hs,hc⟩
    change u=v at hs
    subst u
    rfl
  right_inv := by intro w;rfl

def colouredInEquiv {V : Type*} (A : V → V → Bool) (colour : Arcs (oriented A) → Bool)
    (b : Bool) (v : V) :
    {e : Arcs (oriented A) // target e=v ∧ colour e=b} ≃ {w // coloured A colour b w v=true} where
  toFun e := ⟨source e.val,by
    rcases e with ⟨⟨⟨u,w⟩,hu⟩,hs,hc⟩
    change w=v at hs
    subst w
    exact (coloured_true A colour b u v).mpr ⟨hu,hc⟩⟩
  invFun w := ⟨⟨(w.val,v),by
    obtain ⟨h,_⟩:=(coloured_true A colour b w.val v).mp w.property
    exact h⟩,rfl,by
    obtain ⟨_,hc⟩:=(coloured_true A colour b w.val v).mp w.property
    exact hc⟩
  left_inv := by
    rintro ⟨⟨⟨u,w⟩,hu⟩,hs,hc⟩
    change w=v at hs
    subst w
    rfl
  right_inv := by intro w;rfl

theorem coloured_balance {V : Type*} [Fintype V] (A : V → V → Bool)
    (pc : ColouredTransitions (source (A:=oriented A)) target) (b : Bool) (v : V) :
    colZ (coloured A pc.val.2 b) v=rowZ (coloured A pc.val.2 (!b)) v := by
  let e : {a : Arcs (oriented A) // target a=v ∧ pc.val.2 a=b} ≃
      {a : Arcs (oriented A) // source a=v ∧ pc.val.2 a=(!b)} :=
    pc.val.1.subtypeEquiv (fun a => by
      rw [pc.property.1,pc.property.2]
      cases hc : pc.val.2 a <;> cases b <;> simp [hc])
  have hc:=Fintype.card_congr ((colouredInEquiv A pc.val.2 b v).symm.trans
    (e.trans (colouredOutEquiv A pc.val.2 (!b) v)))
  rw [colZ_card,rowZ_card]
  simpa only [Fintype.card_subtype] using congrArg (fun n : ℕ => (n : ℤ)) hc

noncomputable def graphColour {V : Type*} (A : V → V → Bool)
    (colour : Arcs (oriented A) → Bool) (b : Bool) : V → V → Bool := fun u v =>
  common A u v || coloured A colour b u v || coloured A colour b v u

theorem graphColour_symm {V : Type*} (A : V → V → Bool) (colour : Arcs (oriented A) → Bool)
    (b : Bool) (u v : V) : graphColour A colour b u v=graphColour A colour b v u := by
  simp only [graphColour,common_symm A v u,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

theorem graphColour_no_loops {V : Type*} (A : V → V → Bool) (colour : Arcs (oriented A) → Bool)
    (b : Bool) (hA : ∀ v,A v v=false) (v : V) : graphColour A colour b v v=false := by
  simp [graphColour,common,hA,coloured_no_loops]

theorem graphColour_entry {V : Type*} (A : V → V → Bool) (colour : Arcs (oriented A) → Bool)
    (b : Bool) (u v : V) : zEntry (graphColour A colour b) u v=
      zEntry (common A) u v+zEntry (coloured A colour b) u v+zEntry (coloured A colour b) v u := by
  have h1 : common A u v=true → coloured A colour b u v=false := by
    intro h
    have ho : oriented A u v=false := by
      cases ha : A u v <;> cases hb : A v u <;> simp_all [common,oriented]
    simp [coloured,ho]
  have h2 : common A u v=true → coloured A colour b v u=false := by
    intro h
    have ho : oriented A v u=false := by
      cases ha : A u v <;> cases hb : A v u <;> simp_all [common,oriented]
    simp [coloured,ho]
  have h3:=coloured_no_reverse A colour b u v
  cases hh : common A u v <;> cases hr : coloured A colour b u v <;>
    cases hs : coloured A colour b v u <;> simp_all [graphColour,zEntry]

theorem graphColour_rows {V : Type*} [Fintype V] (A : V → V → Bool)
    (pc : ColouredTransitions (source (A:=oriented A)) target) (b : Bool) (v : V) :
    rowZ (graphColour A pc.val.2 b) v=rowZ A v := by
  have hg : rowZ (graphColour A pc.val.2 b) v=
      rowZ (common A) v+rowZ (coloured A pc.val.2 b) v+colZ (coloured A pc.val.2 b) v := by
    unfold rowZ colZ
    simp only [graphColour_entry,Finset.sum_add_distrib]
  have hp : rowZ (coloured A pc.val.2 true) v+rowZ (coloured A pc.val.2 false) v=
      rowZ (oriented A) v := by
    unfold rowZ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => coloured_partition A pc.val.2 v w)
  have ha : rowZ (oriented A) v+rowZ (common A) v=rowZ A v := by
    unfold rowZ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => oriented_common_partition A v w)
  rw [hg,coloured_balance]
  cases b <;> simp only [Bool.not_false,Bool.not_true] <;> omega

theorem graphColour_at_arc {V : Type*} (A : V → V → Bool)
    (colour : Arcs (oriented A) → Bool) (b : Bool) (u v : V) (h : oriented A u v=true) :
    graphColour A colour b u v=decide (colour ⟨(u,v),h⟩=b) := by
  have hh : common A u v=false := by
    cases ha : A u v <;> cases hb : A v u <;> simp_all [common,oriented]
  simp [graphColour,hh,coloured,h,oriented_no_reverse A u v h]

theorem graphColour_intersection {V : Type*} (A : V → V → Bool)
    (colour : Arcs (oriented A) → Bool) (u v : V) :
    (graphColour A colour true u v && graphColour A colour false u v)=common A u v := by
  by_cases h : oriented A u v=true
  · have hh : common A u v=false := by
      cases ha : A u v <;> cases hb : A v u <;> simp_all [common,oriented]
    rw [graphColour_at_arc A colour true u v h,graphColour_at_arc A colour false u v h,hh]
    cases colour ⟨(u,v),h⟩ <;> decide
  · by_cases h' : oriented A v u=true
    · rw [graphColour_symm A colour true u v,graphColour_symm A colour false u v,
        graphColour_at_arc A colour true v u h',graphColour_at_arc A colour false v u h']
      have hh : common A u v=false := by
        cases ha : A u v <;> cases hb : A v u <;> simp_all [common,oriented]
      rw [hh]
      cases colour ⟨(v,u),h'⟩ <;> decide
    · simp [graphColour,coloured,h,h']

theorem graphColour_exclusive {V : Type*} (A : V → V → Bool)
    (colour : Arcs (oriented A) → Bool) (u v : V) :
    graphColour A colour true u v≠graphColour A colour false u v ↔
      oriented A u v=true ∨ oriented A v u=true := by
  by_cases h : oriented A u v=true
  · rw [graphColour_at_arc A colour true u v h,graphColour_at_arc A colour false u v h]
    cases colour ⟨(u,v),h⟩ <;> simp [h]
  · by_cases h' : oriented A v u=true
    · rw [graphColour_symm A colour true u v,graphColour_symm A colour false u v,
        graphColour_at_arc A colour true v u h',graphColour_at_arc A colour false v u h']
      cases colour ⟨(v,u),h'⟩ <;> simp [h']
    · simp [graphColour,coloured,h,h']

theorem matrix_recovery {V : Type*} [LinearOrder V] (A B : V → V → Bool)
    (ca : Arcs (oriented A) → Bool) (cb : Arcs (oriented B) → Bool)
    (ha : ∀ v,A v v=false) (hb : ∀ v,B v v=false)
    (hg : ∀ b,graphColour A ca b=graphColour B cb b)
    (ho : ∀ u v,u<v → oriented A u v=oriented B u v) : A=B := by
  funext u v
  by_cases huv : u=v
  · subst v
    rw [ha,hb]
  have hh : common A u v=common B u v := by
    rw [← graphColour_intersection A ca u v,hg true,hg false,graphColour_intersection]
  have hs : (oriented A u v=true ∨ oriented A v u=true) ↔
      (oriented B u v=true ∨ oriented B v u=true) := by
    rw [← graphColour_exclusive A ca u v,hg true,hg false,graphColour_exclusive]
  rcases lt_or_gt_of_ne huv with hlt|hgt
  · have hf:=ho u v hlt
    cases h₁ : A u v <;> cases h₂ : A v u <;> cases h₃ : B u v <;> cases h₄ : B v u <;>
      simp_all [common,oriented]
  · have hf:=ho v u hgt
    cases h₁ : A u v <;> cases h₂ : A v u <;> cases h₃ : B u v <;> cases h₄ : B v u <;>
      simp_all [common,oriented]

theorem colour_recovery {V : Type*} (A : V → V → Bool)
    (ca cb : Arcs (oriented A) → Bool) (hg : graphColour A ca true=graphColour A cb true) : ca=cb := by
  funext e
  have hh:=congrArg (fun F => F (source e) (target e)) hg
  change graphColour A ca true e.val.1 e.val.2=graphColour A cb true e.val.1 e.val.2 at hh
  rw [graphColour_at_arc A ca true _ _ e.property,graphColour_at_arc A cb true _ _ e.property] at hh
  change decide (ca e=true)=decide (cb e=true) at hh
  cases ha : ca e <;> cases hb : cb e <;> simp_all

end DigraphModelResearch


namespace DigraphNormResearch

open scoped BigOperators Classical
open DigraphHolderResearch

abbrev LocalBits (c q z : ℕ) :=
  (Fin c → Bool) × (Fin c → Bool) × (Fin q → Bool) × (Fin z → Bool)

noncomputable def localFactor {c q z : ℕ} (b : LocalBits c q z) : ℝ :=
  if b.2.2.1=(fun _ => false) then localWeight c (ones b.1) (ones b.2.1) else 0

theorem local_factor_nonneg {c q z : ℕ} (b : LocalBits c q z) : 0≤localFactor b := by
  unfold localFactor localWeight
  split_ifs <;> positivity

theorem local_factor_squared_sum (c q z : ℕ) :
    (∑ b : LocalBits c q z,localFactor b^2)=
      (2 : ℝ)^z*((c+1 : ℕ)*(c.factorial : ℝ)^2) := by
  have hd (w : ℝ) : (∑ d : Fin q → Bool,∑ _o : Fin z → Bool,
      (if d=(fun _ => false) then w else 0)^2)=(2 : ℝ)^z*w^2 := by
    simp [ite_pow,Finset.sum_ite_eq',nsmul_eq_mul]
  simp only [Fintype.sum_prod_type,localFactor]
  simp_rw [hd]
  calc
    _ = (2 : ℝ)^z*(∑ r : Fin c → Bool,∑ b : Fin c → Bool,localWeight c (ones r) (ones b)^2) := by
      simp only [Finset.mul_sum]
    _ = _ := by rw [squared_weight_sum]

theorem local_norm_bound (m c q z : ℕ) (hsize : 2*c+q+z=m)
    (e : (Fin m → Bool)≃LocalBits c q z) (f : (Fin m → Bool) → ℝ)
    (hf : ∀ b,f (e.symm b)=localFactor b) :
    avg m (fun x => f x^2)≤((c+1).factorial : ℝ)^2/(2 : ℝ)^(2*c+q) := by
  have hsum : (∑ x : Fin m → Bool,f x^2)=
      (2 : ℝ)^z*((c+1 : ℕ)*(c.factorial : ℝ)^2) := by
    calc
      _ = ∑ b : LocalBits c q z,f (e.symm b)^2 := (e.symm.sum_comp (fun x => f x^2)).symm
      _ = ∑ b : LocalBits c q z,localFactor b^2 := by simp_rw [hf]
      _ = _ := local_factor_squared_sum c q z
  rw [avg_eq_sum_div,hsum,← hsize,pow_add]
  have hpos : (0 : ℝ)<2^(2*c+q) := by positivity
  have hcancel : (2 : ℝ)^z*((c+1 : ℕ)*(c.factorial : ℝ)^2)/
      ((2 : ℝ)^(2*c+q)*2^z)=((c+1 : ℕ)*(c.factorial : ℝ)^2)/2^(2*c+q) := by
    field_simp
  rw [hcancel]
  apply div_le_div_of_nonneg_right _ hpos.le
  rw [Nat.factorial_succ,Nat.cast_mul]
  have hc : (1 : ℝ)≤(c+1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le c)
  nlinarith [sq_nonneg (c.factorial : ℝ)]

end DigraphNormResearch



namespace DigraphCoordinatesResearch

open scoped Classical

abbrev FourIndex (c q z : ℕ) := Fin c ⊕ Fin c ⊕ Fin q ⊕ Fin z
abbrev FourBits (c q z : ℕ) :=
  (Fin c → Bool) × (Fin c → Bool) × (Fin q → Bool) × (Fin z → Bool)

def xorEquiv (b : Bool) : Bool≃Bool where
  toFun a:=a.xor b
  invFun a:=a.xor b
  left_inv:=by intro a;cases a <;> cases b <;> rfl
  right_inv:=by intro a;cases a <;> cases b <;> rfl

def fourPiEquiv (c q z : ℕ) : (FourIndex c q z → Bool)≃FourBits c q z where
  toFun f := (fun i => f (.inl i),fun i => f (.inr (.inl i)),
    fun i => f (.inr (.inr (.inl i))),fun i => f (.inr (.inr (.inr i))))
  invFun f := Sum.elim f.1 (Sum.elim f.2.1 (Sum.elim f.2.2.1 f.2.2.2))
  left_inv := by intro f;funext i;rcases i with i|i|i|i <;> rfl
  right_inv := by intro f;rfl

def reindexBits {E F : Type*} (e : E≃F) : (E → Bool)≃(F → Bool) where
  toFun f j := f (e.symm j)
  invFun g i := g (e i)
  left_inv := by intro f;funext i;change f (e.symm (e i))=f i;rw [e.symm_apply_apply]
  right_inv := by intro g;funext j;change g (e (e.symm j))=g j;rw [e.apply_symm_apply]

def bitCoordinates {E : Type*} (c q z : ℕ) (e : E≃FourIndex c q z) (bias : E → Bool) :
    (E → Bool)≃FourBits c q z :=
  (Equiv.piCongrRight (fun i => xorEquiv (bias i))).trans
    ((reindexBits e).trans (fourPiEquiv c q z))

theorem bitCoordinates_red {E : Type*} (c q z : ℕ) (e : E≃FourIndex c q z)
    (bias : E → Bool) (f : E → Bool) (i : Fin c) :
    (bitCoordinates c q z e bias f).1 i=(f (e.symm (.inl i))).xor (bias (e.symm (.inl i))) := rfl

theorem bitCoordinates_blue {E : Type*} (c q z : ℕ) (e : E≃FourIndex c q z)
    (bias : E → Bool) (f : E → Bool) (i : Fin c) :
    (bitCoordinates c q z e bias f).2.1 i=
      (f (e.symm (.inr (.inl i)))).xor (bias (e.symm (.inr (.inl i)))) := rfl

def fourClass {c q z : ℕ} : FourIndex c q z → Fin 4
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

noncomputable def fourTo {E : Type*} (l : E → Fin 4) (c q z : ℕ)
    (er : {a // l a=0}≃Fin c) (eb : {a // l a=1}≃Fin c)
    (ed : {a // l a=2}≃Fin q) (eo : {a // l a=3}≃Fin z) (a : E) : FourIndex c q z :=
  if h₀ : l a=0 then .inl (er ⟨a,h₀⟩)
  else if h₁ : l a=1 then .inr (.inl (eb ⟨a,h₁⟩))
  else if h₂ : l a=2 then .inr (.inr (.inl (ed ⟨a,h₂⟩)))
  else .inr (.inr (.inr (eo ⟨a,by omega⟩)))

def fourFrom {E : Type*} {l : E → Fin 4} {c q z : ℕ}
    (er : {a // l a=0}≃Fin c) (eb : {a // l a=1}≃Fin c)
    (ed : {a // l a=2}≃Fin q) (eo : {a // l a=3}≃Fin z) : FourIndex c q z → E
  | .inl r => (er.symm r).val
  | .inr (.inl b) => (eb.symm b).val
  | .inr (.inr (.inl d)) => (ed.symm d).val
  | .inr (.inr (.inr o)) => (eo.symm o).val

noncomputable def fourClassEquiv {E : Type*} (l : E → Fin 4) (c q z : ℕ)
    (er : {a // l a=0}≃Fin c) (eb : {a // l a=1}≃Fin c)
    (ed : {a // l a=2}≃Fin q) (eo : {a // l a=3}≃Fin z) : E≃FourIndex c q z where
  toFun := fourTo l c q z er eb ed eo
  invFun := fourFrom er eb ed eo
  left_inv := by
    intro a
    unfold fourTo
    split_ifs <;> simp [fourFrom]
  right_inv := by
    intro j
    rcases j with r|b|d|o
    · simp [fourFrom,fourTo,(er.symm r).property]
    · simp [fourFrom,fourTo,(eb.symm b).property]
    · simp [fourFrom,fourTo,(ed.symm d).property]
    · simp [fourFrom,fourTo,(eo.symm o).property]

theorem fourClassEquiv_class {E : Type*} (l : E → Fin 4) (c q z : ℕ)
    (er : {a // l a=0}≃Fin c) (eb : {a // l a=1}≃Fin c)
    (ed : {a // l a=2}≃Fin q) (eo : {a // l a=3}≃Fin z) (a : E) :
    fourClass (fourClassEquiv l c q z er eb ed eo a)=l a := by
  change fourClass (fourTo l c q z er eb ed eo a)=l a
  unfold fourTo
  split_ifs <;> simp_all [fourClass]
  omega

end DigraphCoordinatesResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch

theorem family_card_eq_sum_layers (n : ℕ) (P : (Fin n → Fin n → Bool) → Prop) :
    Nat.card {A // P A}=∑ q : Fin (n+1),Nat.card (Layer P q.val) := by
  let idx : {A // P A} → Fin (n+1) := fun A =>
    ⟨(oddComponents A.val).card,by
      have h:=odd_components_le_vertices A.val
      simpa only [Fintype.card_fin] using Nat.lt_succ_of_le h⟩
  let ef : ∀ q : Fin (n+1),{A : {A // P A} // idx A=q}≃Layer P q.val := fun q => {
    toFun:=fun A => ⟨A.val.val,A.val.property,congrArg Fin.val A.property⟩
    invFun:=fun A => ⟨⟨A.val,A.property.1⟩,Fin.ext A.property.2⟩
    left_inv:=by intro A;rfl
    right_inv:=by intro A;rfl}
  have h:=Nat.card_congr (Equiv.sigmaFiberEquiv idx)
  rw [Nat.card_sigma] at h
  exact h.symm.trans (Finset.sum_congr rfl (fun q _ => Nat.card_congr (ef q)))

theorem repair_layer_real_bound {V : Type*} [Fintype V]
    (P : (V → V → Bool) → Prop) (hbalance : ∀ A,P A → Balanced A)
    (hinvariant : ∀ A Cs (out : BatchOutput A Cs),P A → P out.B)
    (heven : ∀ A,P A → Even (oddComponents A).card)
    (N q : ℕ) (hN : ∀ A,P A → Fintype.card (Arcs A)=N) :
    (Nat.card (Layer P q) : ℝ)≤
      (Nat.card (EvenMatrices P) : ℝ)*((2*(N : ℝ))^q/(q.factorial : ℝ)) := by
  by_cases hq : Even q
  · obtain ⟨t,ht⟩:=hq
    have hqt : q=2*t := by omega
    rw [hqt]
    have hn:=repair_layer_count P hbalance hinvariant N t hN
    simp only [Fintype.card_eq_nat_card] at hn
    have h2 : (2 : ℕ)^t≤2^(2*t) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hb : Nat.card (Layer P (2*t))*(2*t).factorial≤Nat.card (EvenMatrices P)*(2*N)^(2*t) := by
      calc
        _ ≤ Nat.card (EvenMatrices P)*N^(2*t)*2^t := hn
        _ ≤ Nat.card (EvenMatrices P)*N^(2*t)*2^(2*t) := Nat.mul_le_mul_left _ h2
        _ = _ := by rw [mul_pow];ring
    have hr : (Nat.card (Layer P (2*t)) : ℝ)*(2*t).factorial≤
        (Nat.card (EvenMatrices P) : ℝ)*(2*(N : ℝ))^(2*t) := by exact_mod_cast hb
    have hp : (0 : ℝ)<((2*t).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2*t)
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hp).mpr hr
  · haveI : IsEmpty (Layer P q) := ⟨fun A => hq (A.property.2 ▸ heven A.val A.property.1)⟩
    rw [Nat.card_eq_fintype_card,Fintype.card_of_isEmpty,Nat.cast_zero]
    positivity

theorem repair_total_real_bound (n : ℕ) (hn : 0<n)
    (P : (Fin n → Fin n → Bool) → Prop) (hbalance : ∀ A,P A → Balanced A)
    (hinvariant : ∀ A Cs (out : BatchOutput A Cs),P A → P out.B)
    (heven : ∀ A,P A → Even (oddComponents A).card)
    (N : ℕ) (hN : ∀ A,P A → Fintype.card (Arcs A)=N) :
    (Nat.card {A // P A} : ℝ)≤(Nat.card (EvenMatrices P) : ℝ)*
      ((1+2*(N : ℝ)/(n : ℝ))^n*Real.exp (n : ℝ)) := by
  have hE : (0 : ℝ)≤Nat.card (EvenMatrices P) := Nat.cast_nonneg _
  calc
    _ = ∑ q : Fin (n+1),(Nat.card (Layer P q.val) : ℝ) := by
      rw [family_card_eq_sum_layers,Nat.cast_sum]
    _ ≤ ∑ q : Fin (n+1),(Nat.card (EvenMatrices P) : ℝ)*
        ((2*(N : ℝ))^q.val/(q.val.factorial : ℝ)) :=
      Finset.sum_le_sum (fun q _ => repair_layer_real_bound P hbalance hinvariant heven N q.val hN)
    _ = (Nat.card (EvenMatrices P) : ℝ)*
        (∑ q∈Finset.range (n+1),(2*(N : ℝ))^q/(q.factorial : ℝ)) := by
      rw [← Finset.mul_sum]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun q => (2*(N : ℝ))^q/(q.factorial : ℝ)) (n+1)
    _ ≤ _ := mul_le_mul_of_nonneg_left (truncated_exp_bound n hn (2*(N : ℝ)) (by positivity)) hE

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEulerResearch

noncomputable def lastExitWeight {V : Type*} [Fintype V] (A : V → V → Bool) : ℝ :=
  ∏ v,((rowCount (oriented A) v-1).factorial : ℝ)

theorem lastExitWeight_pos {V : Type*} [Fintype V] (A : V → V → Bool) : 0<lastExitWeight A := by
  apply Finset.prod_pos
  intro v _
  exact_mod_cast Nat.factorial_pos (rowCount (oriented A) v-1)

abbrev TransitionStates {V : Type*} [Fintype V] (P : (V → V → Bool) → Prop) :=
  Σ A : {A // P A},ColouredTransitions (source (A:=oriented A.val)) target

noncomputable def finiteUniv (A : Type*) [Finite A] : Finset A :=
  @Finset.univ A (Fintype.ofFinite A)

theorem univ_finiteUniv {A : Type*} [Finite A] (I : Fintype A) :
    @Finset.univ A I=finiteUniv A := by
  ext a
  change a∈@Finset.univ A I ↔ a∈@Finset.univ A (Fintype.ofFinite A)
  simp only [Finset.mem_univ]

theorem weighted_fibre_sum {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (w : I → ℝ) :
    (∑ i,w i)=∑ j,∑ i : {i // f i=j},w i.val := by
  have h:=(Equiv.sigmaFiberEquiv f).sum_comp w
  rw [Fintype.sum_sigma] at h
  exact h.symm

theorem weighted_fibre_bound {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (w : I → ℝ) (B : ℝ)
    (h : ∀ j,(∑ i : {i // f i=j},w i.val)≤B) :
    (∑ i,w i)≤(Nat.card J : ℝ)*B := by
  rw [weighted_fibre_sum f w]
  calc
    _ ≤ ∑ _j : J,B := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card]

theorem weighted_transition_lower {V : Type*} [Fintype V]
    (P : (V → V → Bool) → Prop) (hbalance : ∀ A,P A → Balanced A) :
    (Nat.card (EvenMatrices P) : ℝ)≤
      ∑ z : TransitionStates P,1/lastExitWeight z.1.val := by
  classical
  let D:={A // P A}
  let E:={A : D // IsEven A.val}
  let e : E≃EvenMatrices P := {
    toFun:=fun A => ⟨A.val.val,A.val.property,A.property⟩
    invFun:=fun A => ⟨⟨A.val,A.property.1⟩,A.property.2⟩
    left_inv:=by intro A;rfl
    right_inv:=by intro A;rfl}
  have he : (Nat.card (EvenMatrices P) : ℝ)=∑ A : D,if IsEven A.val then 1 else 0 := by
    rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]
    simp
  have hs : (∑ z : TransitionStates P,1/lastExitWeight z.1.val)=
      ∑ A : D,(Nat.card (ColouredTransitions (source (A:=oriented A.val)) target) : ℝ)/lastExitWeight A.val := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro A _
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Fintype.card_eq_nat_card,div_eq_mul_inv,one_mul]
  rw [he,hs]
  apply Finset.sum_le_sum
  intro A _
  by_cases h : IsEven A.val
  · rw [if_pos h]
    have hl:=all_coloured_lower A.val (hbalance A.val A.property) h
    have hr : lastExitWeight A.val≤
        (Nat.card (ColouredTransitions (source (A:=oriented A.val)) target) : ℝ) := by
      unfold lastExitWeight
      exact_mod_cast hl
    exact (le_div_iff₀ (lastExitWeight_pos A.val)).mpr (by simpa only [one_mul] using hr)
  · rw [if_neg h]
    exact div_nonneg (Nat.cast_nonneg _) (lastExitWeight_pos A.val).le

theorem weighted_transition_lower_enumerated {V : Type*} [Fintype V]
    (P : (V → V → Bool) → Prop) (hbalance : ∀ A,P A → Balanced A)
    (I : Fintype (TransitionStates P)) :
    (Nat.card (EvenMatrices P) : ℝ)≤
      @Finset.sum (TransitionStates P) ℝ _ (@Finset.univ (TransitionStates P) I)
        (fun z => 1/lastExitWeight z.1.val) := by
  have h:=weighted_transition_lower P hbalance
  simp only [univ_finiteUniv] at h ⊢
  exact h

theorem weighted_fibre_bound_canonical {I J : Type*} [Fintype I] [Fintype J]
    (f : I → J) (w : I → ℝ) (B : ℝ)
    (h : ∀ j,(∑ i∈finiteUniv {i // f i=j},w i.val)≤B) :
    (∑ i∈finiteUniv I,w i)≤(Nat.card J : ℝ)*B := by
  have hs:=weighted_fibre_sum f w
  simp only [univ_finiteUniv] at hs
  rw [hs]
  calc
    _ ≤ ∑ _j∈finiteUniv J,B := Finset.sum_le_sum (fun j _ => h j)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hc : (finiteUniv J).card=Nat.card J := by
        exact @Fintype.card_eq_nat_card J (Fintype.ofFinite J)
      rw [hc]

end DigraphModelResearch



namespace DigraphEdgeResearch

open scoped BigOperators Classical

abbrev PairEdge (V : Type*) [LinearOrder V] := {e : V×V // e.1<e.2}
abbrev Inc {V : Type*} [LinearOrder V] (v : V) :=
  {e : PairEdge V // e.val.1=v ∨ e.val.2=v}

noncomputable def incidenceEquiv {V : Type*} [LinearOrder V] (v : V) :
    Inc v≃{w : V // w≠v} where
  toFun e := if h : e.val.val.1=v then ⟨e.val.val.2,by
      intro heq
      exact (ne_of_lt e.val.property) (h.trans heq.symm)⟩
    else ⟨e.val.val.1,h⟩
  invFun w := if h : v<w.val then ⟨⟨(v,w.val),h⟩,Or.inl rfl⟩
    else ⟨⟨(w.val,v),lt_of_le_of_ne (le_of_not_gt h) w.property⟩,Or.inr rfl⟩
  left_inv := by
    rintro ⟨⟨⟨a,b⟩,hab⟩,hv⟩
    rcases hv with rfl|rfl
    · simp [hab,ne_of_lt hab,ne_of_gt hab]
    · simp [not_lt_of_ge hab.le,ne_of_lt hab,ne_of_gt hab]
  right_inv := by
    rintro ⟨w,hw⟩
    by_cases h : v<w <;> simp [h,hw,hw.symm]

theorem incident_value {V : Type*} [LinearOrder V] (G : V → V → Bool)
    (hs : ∀ u v,G u v=G v u) (v : V) (e : Inc v) :
    G e.val.val.1 e.val.val.2=G v (incidenceEquiv v e).val := by
  rcases e with ⟨⟨⟨a,b⟩,hab⟩,hv⟩
  rcases hv with rfl|rfl
  · simp [incidenceEquiv]
  · simp [incidenceEquiv,ne_of_lt hab,ne_of_gt hab,hs]

noncomputable def colouredIncidenceEquiv {V : Type*} [LinearOrder V] (G : V → V → Bool)
    (hs : ∀ u v,G u v=G v u) (hl : ∀ v,G v v=false) (v : V) :
    {e : Inc v // G e.val.val.1 e.val.val.2=true}≃{w : V // G v w=true} where
  toFun e := ⟨(incidenceEquiv v e.val).val,by
    rw [← incident_value G hs v e.val]
    exact e.property⟩
  invFun w :=
    let w' : {w : V // w≠v} := ⟨w.val,by
      intro heq
      have hw:=w.property
      rw [heq,hl] at hw
      contradiction⟩
    ⟨(incidenceEquiv v).symm w',by
      rw [incident_value G hs,Equiv.apply_symm_apply]
      exact w.property⟩
  left_inv := by intro e;apply Subtype.ext;exact (incidenceEquiv v).symm_apply_apply e.val
  right_inv := by
    intro w
    let w' : {u : V // u≠v} := ⟨w.val,by
      intro heq
      have hh:=w.property
      rw [heq,hl] at hh
      contradiction⟩
    apply Subtype.ext
    change ((incidenceEquiv v) ((incidenceEquiv v).symm w')).val=w.val
    exact congrArg Subtype.val ((incidenceEquiv v).apply_symm_apply w')

theorem incidence_sum {V : Type*} [Fintype V] [LinearOrder V] :
    (∑ v : V,Nat.card (Inc v))=2*Nat.card (PairEdge V) := by
  classical
  simp only [Nat.card_eq_fintype_card]
  conv_lhs => simp only [Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  have each (e : PairEdge V) : (∑ v : V,if e.val.1=v ∨ e.val.2=v then 1 else 0)=2 := by
    have he : (Finset.univ.filter fun v => e.val.1=v ∨ e.val.2=v)={e.val.1,e.val.2} := by
      ext v
      simp [eq_comm]
    rw [← Finset.sum_filter,← Finset.card_eq_sum_ones,he,Finset.card_pair (ne_of_lt e.property)]
  simp only [each,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card]
  norm_cast
  all_goals ring

end DigraphEdgeResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEulerResearch DigraphEdgeResearch

noncomputable def colCount {V : Type*} [Fintype V] (A : V → V → Bool) (v : V) : ℕ :=
  (Finset.univ.filter fun w => A w v=true).card

def Degrees {V : Type*} [Fintype V] (d : V → ℕ) (A : V → V → Bool) : Prop :=
  (∀ v,A v v=false) ∧ ∀ v,rowCount A v=d v ∧ colCount A v=d v

abbrev UndirectedMatrices {V : Type*} [Fintype V] (d : V → ℕ) :=
  {A : V → V → Bool // Degrees d A ∧ ∀ u v,A u v=A v u}

theorem degrees_balanced {V : Type*} [Fintype V] (d : V → ℕ) (A : V → V → Bool)
    (h : Degrees d A) : Balanced A := by
  intro v
  rw [rowZ_card,colZ_card]
  exact congrArg (fun n : ℕ => (n : ℤ)) ((h.2 v).1.trans (h.2 v).2.symm)

theorem degrees_batch_invariant {V : Type*} [Fintype V] (d : V → ℕ)
    (A : V → V → Bool) (Cs : List (Finset V)) (out : BatchOutput A Cs) (h : Degrees d A) :
    Degrees d out.B := by
  refine ⟨out.loops h.1,?_⟩
  intro v
  have hr:=out.rows v
  have hc:=out.cols v
  rw [rowZ_card,rowZ_card] at hr
  rw [colZ_card,colZ_card] at hc
  have hr' : rowCount out.B v=rowCount A v := by exact_mod_cast hr
  have hc' : colCount out.B v=colCount A v := by exact_mod_cast hc
  exact ⟨hr'.trans (h.2 v).1,hc'.trans (h.2 v).2⟩

noncomputable def stateGraph {V : Type*} [Fintype V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) (b : Bool) : UndirectedMatrices d :=
  ⟨graphColour z.1.val z.2.val.2 b,by
    refine ⟨⟨graphColour_no_loops z.1.val z.2.val.2 b z.1.property.1,?_⟩,
      graphColour_symm z.1.val z.2.val.2 b⟩
    intro v
    have hr:=graphColour_rows z.1.val z.2 b v
    rw [rowZ_card,rowZ_card] at hr
    have hr' : rowCount (graphColour z.1.val z.2.val.2 b) v=rowCount z.1.val v := by exact_mod_cast hr
    have hc' : colCount (graphColour z.1.val z.2.val.2 b) v=
        rowCount (graphColour z.1.val z.2.val.2 b) v := by
      unfold colCount rowCount
      congr 1
      ext w
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      rw [graphColour_symm z.1.val z.2.val.2 b w v]
    exact ⟨hr'.trans (z.1.property.2 v).1,hc'.trans (hr'.trans (z.1.property.2 v).1)⟩⟩

noncomputable def statePair {V : Type*} [Fintype V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) : UndirectedMatrices d×UndirectedMatrices d :=
  (stateGraph d z true,stateGraph d z false)

def orientationCode {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) : PairEdge V → Bool := fun e =>
  oriented z.1.val e.val.1 e.val.2

theorem states_same_matrix {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (z w : TransitionStates (Degrees d)) (hp : statePair d z=statePair d w)
    (hc : orientationCode d z=orientationCode d w) : z.1.val=w.1.val := by
  apply matrix_recovery z.1.val w.1.val z.2.val.2 w.2.val.2 z.1.property.1 w.1.property.1
  · intro b
    cases b
    · exact congrArg (fun p => p.2.val) hp
    · exact congrArg (fun p => p.1.val) hp
  · intro u v huv
    exact congrFun hc ⟨(u,v),huv⟩

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEulerResearch DigraphLabelResearch

abbrev ColouredBases {V : Type*} [Fintype V] (P : (V → V → Bool) → Prop) :=
  Σ A : {A // P A},(Arcs (oriented A.val) → Bool)

def baseSource {V : Type*} [Fintype V] {P : (V → V → Bool) → Prop}
    (b : ColouredBases P) (a : Arcs (oriented b.1.val)) : V×Bool := (source a,b.2 a)

def baseTarget {V : Type*} [Fintype V] {P : (V → V → Bool) → Prop}
    (b : ColouredBases P) (a : Arcs (oriented b.1.val)) : V×Bool := (target a,!(b.2 a))

def transitionReindex {V : Type*} [Fintype V] (P : (V → V → Bool) → Prop) :
    TransitionStates P≃(Σ b : ColouredBases P,LabelPerm (baseSource b) (baseTarget b)) where
  toFun z := ⟨⟨z.1,z.2.val.2⟩,⟨z.2.val.1,fun a => Prod.ext (z.2.property.1 a) (z.2.property.2 a)⟩⟩
  invFun z := ⟨z.1.1,⟨(z.2.val,z.1.2),
    ⟨fun a => congrArg Prod.fst (z.2.property a),fun a => congrArg Prod.snd (z.2.property a)⟩⟩⟩
  left_inv := by rintro ⟨A,⟨⟨p,c⟩,h⟩⟩;rfl
  right_inv := by rintro ⟨⟨A,c⟩,p⟩;rfl

def sigmaFirstFiberEquiv {I : Type*} (A : I → Type*) (i : I) :
    {z : Σ i,A i // z.1=i}≃A i where
  toFun z := z.property ▸ z.val.2
  invFun a := ⟨⟨i,a⟩,rfl⟩
  left_inv := by rintro ⟨⟨j,a⟩,h⟩;cases h;rfl
  right_inv := by intro a;rfl

theorem subtype_card_le_fiber {I : Type*} (A : I → Type*) [Finite (Σ i,A i)]
    (Q : (Σ i,A i) → Prop) (i : I) (h : ∀ z,Q z → z.1=i) :
    Nat.card {z // Q z}≤Nat.card (A i) := by
  let f : {z // Q z} → {z : Σ i,A i // z.1=i} := fun z => ⟨z.val,h z.val z.property⟩
  have hf : Function.Injective f := by
    intro x y hh
    apply Subtype.ext
    exact congrArg (fun z : {z : Σ j,A j // z.1=i} => z.val) hh
  calc
    _ ≤ Nat.card {z : Σ i,A i // z.1=i} := Nat.card_le_card_of_injective f hf
    _ = _ := Nat.card_congr (sigmaFirstFiberEquiv A i)

theorem states_same_base {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (z w : TransitionStates (Degrees d)) (hp : statePair d z=statePair d w)
    (hc : orientationCode d z=orientationCode d w) :
    (transitionReindex (Degrees d) z).1=(transitionReindex (Degrees d) w).1 := by
  have hA:=states_same_matrix d z w hp hc
  rcases z with ⟨⟨A,hA'⟩,⟨⟨p,c⟩,hpc⟩⟩
  rcases w with ⟨⟨B,hB'⟩,⟨⟨q,c'⟩,hqc⟩⟩
  change A=B at hA
  subst B
  have hG : graphColour A c true=graphColour A c' true :=
    congrArg (fun g => g.1.val) hp
  have hcol:=colour_recovery A c c' hG
  subst c'
  rfl

noncomputable def stateKey {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) := (statePair d z,orientationCode d z)

theorem state_key_fibre_count {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) :
    Nat.card {w : TransitionStates (Degrees d) // stateKey d w=stateKey d z}≤
      Nat.card (LabelPerm (baseSource (transitionReindex (Degrees d) z).1)
        (baseTarget (transitionReindex (Degrees d) z).1)) := by
  let e:=transitionReindex (Degrees d)
  let Q := fun y : Σ b : ColouredBases (Degrees d),LabelPerm (baseSource b) (baseTarget b) =>
    stateKey d (e.symm y)=stateKey d z
  let ef : {w : TransitionStates (Degrees d) // stateKey d w=stateKey d z}≃{y // Q y} :=
    e.subtypeEquiv (fun w => by simp only [Q,e.symm_apply_apply])
  rw [Nat.card_congr ef]
  apply subtype_card_le_fiber _ Q (e z).1
  intro y hy
  have hbase:=states_same_base d (e.symm y) z (congrArg Prod.fst hy) (congrArg Prod.snd hy)
  change (e (e.symm y)).1=(e z).1 at hbase
  rwa [e.apply_symm_apply] at hbase

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEulerResearch DigraphEdgeResearch

def exclusive {V : Type*} (G H : V → V → Bool) : V → V → Bool :=
  fun u v => G u v && !(H u v)

def intersection {V : Type*} (G H : V → V → Bool) : V → V → Bool :=
  fun u v => G u v && H u v

theorem exclusive_symm {V : Type*} (G H : V → V → Bool)
    (hG : ∀ u v,G u v=G v u) (hH : ∀ u v,H u v=H v u) :
    ∀ u v,exclusive G H u v=exclusive G H v u := by
  intro u v
  simp only [exclusive,hG u v,hH u v]

theorem exclusive_no_loops {V : Type*} (G H : V → V → Bool)
    (hl : ∀ v,G v v=false) : ∀ v,exclusive G H v v=false := by
  intro v
  simp [exclusive,hl]

theorem pair_partition_entry {V : Type*} (G H : V → V → Bool) (u v : V) :
    zEntry (exclusive G H) u v+zEntry (intersection G H) u v=zEntry G u v := by
  cases hg : G u v <;> cases hh : H u v <;> simp [exclusive,intersection,zEntry,hg,hh]

theorem pair_partition_rows {V : Type*} [Fintype V] (G H : V → V → Bool) (v : V) :
    rowZ (exclusive G H) v+rowZ (intersection G H) v=rowZ G v := by
  unfold rowZ
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun w _ => pair_partition_entry G H v w)

theorem exclusive_degrees_equal {V : Type*} [Fintype V] (d : V → ℕ)
    (G H : UndirectedMatrices d) (v : V) :
    rowCount (exclusive G.val H.val) v=rowCount (exclusive H.val G.val) v := by
  have hG:=pair_partition_rows G.val H.val v
  have hH:=pair_partition_rows H.val G.val v
  have hi : intersection G.val H.val=intersection H.val G.val := by
    funext u w
    exact Bool.and_comm _ _
  rw [hi] at hG
  have hrG : rowZ G.val v=(d v : ℤ) := by rw [rowZ_card];exact congrArg (fun n : ℕ => (n : ℤ)) (G.property.1.2 v).1
  have hrH : rowZ H.val v=(d v : ℤ) := by rw [rowZ_card];exact congrArg (fun n : ℕ => (n : ℤ)) (H.property.1.2 v).1
  rw [hrG] at hG
  rw [hrH] at hH
  have he : rowZ (exclusive G.val H.val) v=rowZ (exclusive H.val G.val) v := by omega
  rw [rowZ_card,rowZ_card] at he
  exact_mod_cast he

theorem exclusive_degree_le {V : Type*} [Fintype V] (d : V → ℕ)
    (G H : UndirectedMatrices d) (v : V) : rowCount (exclusive G.val H.val) v≤d v := by
  rw [← (G.property.1.2 v).1]
  apply Finset.card_le_card
  intro w hw
  have hh:=(Finset.mem_filter.mp hw).2
  have hg : G.val v w=true := by
    cases ha : G.val v w <;> simp_all [exclusive]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩

theorem state_intersection {V : Type*} [Fintype V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) :
    intersection (stateGraph d z true).val (stateGraph d z false).val=common z.1.val := by
  funext u v
  exact graphColour_intersection z.1.val z.2.val.2 u v

theorem state_exclusive_degree {V : Type*} [Fintype V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) (v : V) :
    rowCount (exclusive (stateGraph d z true).val (stateGraph d z false).val) v=
      rowCount (oriented z.1.val) v := by
  have h1:=pair_partition_rows (stateGraph d z true).val (stateGraph d z false).val v
  rw [state_intersection] at h1
  have hg : rowZ (stateGraph d z true).val v=rowZ z.1.val v := graphColour_rows z.1.val z.2 true v
  rw [hg] at h1
  have h2 : rowZ (oriented z.1.val) v+rowZ (common z.1.val) v=rowZ z.1.val v := by
    unfold rowZ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => oriented_common_partition z.1.val v w)
  have he : rowZ (exclusive (stateGraph d z true).val (stateGraph d z false).val) v=
      rowZ (oriented z.1.val) v := by omega
  rw [rowZ_card,rowZ_card] at he
  exact_mod_cast he

theorem coloured_as_exclusive {V : Type*} (A : V → V → Bool)
    (colour : Arcs (oriented A) → Bool) (b : Bool) (u v : V) :
    coloured A colour b u v=
      (exclusive (graphColour A colour b) (graphColour A colour (!b)) u v && oriented A u v) := by
  simp only [exclusive]
  by_cases h : oriented A u v=true
  · rw [graphColour_at_arc A colour b u v h,graphColour_at_arc A colour (!b) u v h]
    cases hc : colour ⟨(u,v),h⟩ <;> cases b <;> simp [coloured,exclusive,h,hc]
  · have hf : oriented A u v=false := by cases hh : oriented A u v <;> simp_all
    simp [coloured,h,hf]

end DigraphModelResearch



namespace DigraphAnalyticResearch

open scoped BigOperators Classical

theorem degree_product_bound (n : ℕ) (hn : 0<n) (d : Fin n → ℕ) :
    (∏ v,(1+(d v : ℝ)))≤(1+((∑ v,d v : ℕ) : ℝ)/(n : ℝ))^n := by
  let z:=fun v : Fin n => 1+(d v : ℝ)
  have hz : ∀ v,0≤z v := by intro v;dsimp [z];positivity
  have hprod : 0≤∏ v,z v := Finset.prod_nonneg (fun v _ => hz v)
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have h:=Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => (1 : ℝ)) z
    (by intros;norm_num) (by simpa using hnR) (by intro v _;exact hz v)
  have hm : (∏ v,z v)^((n : ℝ)⁻¹)≤(∑ v,z v)/(n : ℝ) := by
    simpa only [Real.rpow_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,one_mul,mul_one] using h
  have hp:=pow_le_pow_left₀ (Real.rpow_nonneg hprod _) hm n
  have cancel : ((∏ v,z v)^((n : ℝ)⁻¹))^n=∏ v,z v := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hprod,inv_mul_cancel₀ hnR.ne',Real.rpow_one]
  rw [cancel] at hp
  have hs : (∑ v,z v)/(n : ℝ)=1+((∑ v,d v : ℕ) : ℝ)/(n : ℝ) := by
    simp only [z,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← Nat.cast_sum]
    field_simp [hnR.ne']
  simpa only [hs,z] using hp

theorem factorial_ratio_bound (c : ℕ) :
    ((c+1).factorial : ℝ)/((c-1).factorial : ℝ)≤(c+1 : ℝ)^2 := by
  have hn : (c+1).factorial≤(c-1).factorial*(c+1)^2 := by
    cases c with
    | zero => decide
    | succ k =>
      simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.factorial_succ]
      nlinarith [Nat.factorial_pos k]
  have hp : (0 : ℝ)<((c-1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (c-1)
  apply (div_le_iff₀ hp).mpr
  have hr : ((c+1).factorial : ℝ)≤((c-1).factorial : ℝ)*((c+1 : ℕ) : ℝ)^2 := by exact_mod_cast hn
  simpa only [Nat.cast_add,Nat.cast_one,mul_comm] using hr

end DigraphAnalyticResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphAnalyticResearch

theorem comparison_from_even_bound
    (hEven : ∀ (n : ℕ) (d : Fin n → ℕ),Nonempty (UndirectedMatrices d) →
      (Nat.card (EvenMatrices (Degrees d)) : ℝ)≤
        (Nat.card (UndirectedMatrices d) : ℝ)^2*(∏ v : Fin n,(1+(d v : ℝ)))^2)
    (n : ℕ) (hn : 0<n) (d : Fin n → ℕ) (hg : Nonempty (UndirectedMatrices d)) :
    Real.sqrt (Nat.card {A // Degrees d A} : ℝ)*
      Real.exp (-4*(n : ℝ)*Real.log (2+((∑ v : Fin n,d v : ℕ) : ℝ)/(2*(n : ℝ))))≤
        (Nat.card (UndirectedMatrices d) : ℝ) := by
  let N:=∑ v : Fin n,d v
  let G:=(Nat.card (UndirectedMatrices d) : ℝ)
  let D:=(Nat.card {A // Degrees d A} : ℝ)
  have hN : ∀ A,Degrees d A → Fintype.card (Arcs A)=N := by
    intro A hA
    rw [arcs_card]
    apply Finset.sum_congr rfl
    intro v _
    simpa only [Fintype.card_subtype,rowCount] using (hA.2 v).1
  have hNeven : Even N := by
    obtain ⟨g⟩:=hg
    rw [← hN g.val g.property.1]
    exact symmetric_arc_card_even g.val g.property.2 g.property.1.1
  have heven : ∀ A,Degrees d A → Even (oddComponents A).card := by
    intro A hA
    apply odd_components_even
    apply oriented_arc_card_even A hA.1
    rwa [hN A hA]
  have repair:=repair_total_real_bound n hn (Degrees d) (degrees_balanced d)
    (degrees_batch_invariant d) heven N hN
  have hprod:=degree_product_bound n hn d
  have hbase : 0≤1+(N : ℝ)/(n : ℝ) := by positivity
  have hE : (Nat.card (EvenMatrices (Degrees d)) : ℝ)≤G^2*(1+(N : ℝ)/(n : ℝ))^(2*n) := by
    calc
      _ ≤ G^2*(∏ v : Fin n,(1+(d v : ℝ)))^2 := hEven n d hg
      _ ≤ G^2*((1+(N : ℝ)/(n : ℝ))^n)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod 2) (sq_nonneg G)
      _ = _ := by rw [← pow_mul,Nat.mul_comm n 2]
  let x:=(N : ℝ)/(2*(n : ℝ))
  have hx : 0≤x := by dsimp [x];positivity
  have hnR : (0 : ℝ)<n := by exact_mod_cast hn
  have h1 : 1+(N : ℝ)/(n : ℝ)=1+2*x := by dsimp [x];field_simp [hnR.ne'] <;> ring
  have h2 : 1+2*(N : ℝ)/(n : ℝ)=1+4*x := by dsimp [x];field_simp [hnR.ne'] <;> ring
  have he : Real.exp (n : ℝ)=(Real.exp 1)^n := by
    simpa only [mul_one] using Real.exp_nat_mul 1 n
  have hD : D≤G^2*(Real.exp 1*(1+4*x)*(1+2*x)^2)^n := by
    calc
      _ ≤ (Nat.card (EvenMatrices (Degrees d)) : ℝ)*
          ((1+2*(N : ℝ)/(n : ℝ))^n*Real.exp (n : ℝ)) := repair
      _ ≤ (G^2*(1+(N : ℝ)/(n : ℝ))^(2*n))*
          ((1+2*(N : ℝ)/(n : ℝ))^n*Real.exp (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hE (by positivity)
      _ = _ := by
        rw [h1,h2,he]
        simp only [mul_pow,pow_mul]
        ring
  exact count_bound_finish n x D G hx (Nat.cast_nonneg _) hD

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEdgeResearch DigraphCoordinatesResearch

noncomputable def localClass {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (e : PairEdge V) : Fin 4 :=
  if e.val.1=v ∨ e.val.2=v then
    if exclusive g.1.val g.2.val e.val.1 e.val.2=true then 0
    else if exclusive g.2.val g.1.val e.val.1 e.val.2=true then 1 else 2
  else 3

theorem localClass_zero {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (e : PairEdge V) :
    localClass d g v e=0 ↔ (e.val.1=v ∨ e.val.2=v) ∧ exclusive g.1.val g.2.val e.val.1 e.val.2=true := by
  by_cases hi : e.val.1=v ∨ e.val.2=v <;> cases h₁ : g.1.val e.val.1 e.val.2 <;>
    cases h₂ : g.2.val e.val.1 e.val.2 <;> simp [localClass,exclusive,hi,h₁,h₂]

theorem localClass_one {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (e : PairEdge V) :
    localClass d g v e=1 ↔ (e.val.1=v ∨ e.val.2=v) ∧ exclusive g.2.val g.1.val e.val.1 e.val.2=true := by
  by_cases hi : e.val.1=v ∨ e.val.2=v <;> cases h₁ : g.1.val e.val.1 e.val.2 <;>
    cases h₂ : g.2.val e.val.1 e.val.2 <;> simp [localClass,exclusive,hi,h₁,h₂]

theorem localClass_three {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (e : PairEdge V) :
    localClass d g v e=3 ↔ ¬(e.val.1=v ∨ e.val.2=v) := by
  by_cases hi : e.val.1=v ∨ e.val.2=v <;> cases h₁ : g.1.val e.val.1 e.val.2 <;>
    cases h₂ : g.2.val e.val.1 e.val.2 <;> simp [localClass,exclusive,hi,h₁,h₂]

def localRedEquiv {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) :
    {e : PairEdge V // localClass d g v e=0}≃
      {e : Inc v // exclusive g.1.val g.2.val e.val.val.1 e.val.val.2=true} where
  toFun e := ⟨⟨e.val,((localClass_zero d g v e.val).mp e.property).1⟩,
    ((localClass_zero d g v e.val).mp e.property).2⟩
  invFun e := ⟨e.val.val,(localClass_zero d g v e.val.val).mpr ⟨e.val.property,e.property⟩⟩
  left_inv := by intro e;rfl
  right_inv := by intro e;rfl

def localBlueEquiv {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) :
    {e : PairEdge V // localClass d g v e=1}≃
      {e : Inc v // exclusive g.2.val g.1.val e.val.val.1 e.val.val.2=true} where
  toFun e := ⟨⟨e.val,((localClass_one d g v e.val).mp e.property).1⟩,
    ((localClass_one d g v e.val).mp e.property).2⟩
  invFun e := ⟨e.val.val,(localClass_one d g v e.val.val).mpr ⟨e.val.property,e.property⟩⟩
  left_inv := by intro e;rfl
  right_inv := by intro e;rfl

noncomputable def pairDegree {V : Type*} [Fintype V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) : ℕ := rowCount (exclusive g.1.val g.2.val) v

theorem local_red_card {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) :
    Nat.card {e : PairEdge V // localClass d g v e=0}=pairDegree d g v := by
  rw [Nat.card_congr (localRedEquiv d g v),Nat.card_congr (colouredIncidenceEquiv
    (exclusive g.1.val g.2.val) (exclusive_symm _ _ g.1.property.2 g.2.property.2)
    (exclusive_no_loops _ _ g.1.property.1.1) v),Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype,pairDegree,rowCount]

theorem local_blue_card {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) :
    Nat.card {e : PairEdge V // localClass d g v e=1}=pairDegree d g v := by
  rw [Nat.card_congr (localBlueEquiv d g v),Nat.card_congr (colouredIncidenceEquiv
    (exclusive g.2.val g.1.val) (exclusive_symm _ _ g.2.property.2 g.1.property.2)
    (exclusive_no_loops _ _ g.2.property.1.1) v),Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype]
  exact (exclusive_degrees_equal d g.1 g.2 v).symm

noncomputable def dummyCount {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) :=
  Nat.card {e : PairEdge V // localClass d g v e=2}

noncomputable def outsideCount {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) :=
  Nat.card {e : PairEdge V // localClass d g v e=3}

noncomputable def equivFinOfNatCard {A : Type*} [Fintype A] (n : ℕ) (h : Nat.card A=n) : A≃Fin n :=
  Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using h)

noncomputable def pairCoordinates {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) :
    PairEdge V≃FourIndex (pairDegree d g v) (dummyCount d g v) (outsideCount d g v) :=
  fourClassEquiv (localClass d g v) _ _ _
    (equivFinOfNatCard _ (local_red_card d g v)) (equivFinOfNatCard _ (local_blue_card d g v))
    (equivFinOfNatCard _ rfl) (equivFinOfNatCard _ rfl)

theorem pair_coordinate_size {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) :
    2*pairDegree d g v+dummyCount d g v+outsideCount d g v=Nat.card (PairEdge V) := by
  have h:=Nat.card_congr (pairCoordinates d g v)
  simp only [Nat.card_sum,Nat.card_fin] at h
  omega

theorem pair_coordinate_incidence {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) :
    2*pairDegree d g v+dummyCount d g v=Nat.card (Inc v) := by
  have hs:=pair_coordinate_size d g v
  have ho : outsideCount d g v=Nat.card {e : PairEdge V // ¬(e.val.1=v ∨ e.val.2=v)} :=
    Nat.card_congr (Equiv.subtypeEquivRight (localClass_three d g v))
  rw [ho] at hs
  have hc : Nat.card {e : PairEdge V // ¬(e.val.1=v ∨ e.val.2=v)}=
      Nat.card (PairEdge V)-Nat.card (Inc v) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Inc]
  have hle : Nat.card (Inc v)≤Nat.card (PairEdge V) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [hc] at hs
  omega

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEdgeResearch DigraphCoordinatesResearch
open DigraphNormResearch DigraphHolderResearch

noncomputable def localBias {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (e : PairEdge V) : Bool :=
  if localClass d g v e=0 ∨ localClass d g v e=1 then decide (e.val.2=v) else false

noncomputable def pairBitCoordinates {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) :
    (PairEdge V → Bool)≃LocalBits (pairDegree d g v) (dummyCount d g v) (outsideCount d g v) :=
  bitCoordinates _ _ _ (pairCoordinates d g v) (localBias d g v)

noncomputable def pairFactor {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (b : PairEdge V → Bool) : ℝ :=
  localFactor (pairBitCoordinates d g v b)

theorem pairCoordinates_class {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (e : PairEdge V) :
    fourClass (pairCoordinates d g v e)=localClass d g v e :=
  fourClassEquiv_class _ _ _ _ _ _ _ _ e

theorem pairCoordinates_inverse_class {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V)
    (j : FourIndex (pairDegree d g v) (dummyCount d g v) (outsideCount d g v)) :
    localClass d g v ((pairCoordinates d g v).symm j)=fourClass j := by
  calc
    _ = fourClass (pairCoordinates d g v ((pairCoordinates d g v).symm j)) :=
      (pairCoordinates_class d g v _).symm
    _ = _ := congrArg fourClass ((pairCoordinates d g v).apply_symm_apply j)

theorem localClass_incident {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (e : PairEdge V)
    (h : localClass d g v e≠3) : e.val.1=v ∨ e.val.2=v := by
  by_contra hn
  exact h ((localClass_three d g v e).mpr hn)

theorem pairFactor_depends {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (x y : PairEdge V → Bool)
    (hxy : ∀ e,v=e.val.1 ∨ v=e.val.2 → x e=y e) : pairFactor d g v x=pairFactor d g v y := by
  let pc:=pairCoordinates d g v
  let bias:=localBias d g v
  have rel (j : FourIndex (pairDegree d g v) (dummyCount d g v) (outsideCount d g v))
      (hj : fourClass j≠3) : (x (pc.symm j)).xor (bias (pc.symm j))=
        (y (pc.symm j)).xor (bias (pc.symm j)) := by
    apply congrArg (fun b : Bool => b.xor (bias (pc.symm j)))
    apply hxy
    have hi:=localClass_incident d g v (pc.symm j) (by rw [pairCoordinates_inverse_class];exact hj)
    exact hi.imp Eq.symm Eq.symm
  have hr : (pairBitCoordinates d g v x).1=(pairBitCoordinates d g v y).1 := by
    funext i
    exact rel (.inl i) (by simp [fourClass])
  have hb : (pairBitCoordinates d g v x).2.1=(pairBitCoordinates d g v y).2.1 := by
    funext i
    exact rel (.inr (.inl i)) (by simp [fourClass])
  have hd : (pairBitCoordinates d g v x).2.2.1=(pairBitCoordinates d g v y).2.2.1 := by
    funext i
    exact rel (.inr (.inr (.inl i))) (by simp [fourClass])
  unfold pairFactor localFactor
  rw [hr,hb,hd]

theorem pair_orientation_sum_bound {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) :
    (∑ b : PairEdge V → Bool,∏ v,pairFactor d g v b)≤∏ v,((pairDegree d g v+1).factorial : ℝ) := by
  let m:=Nat.card (PairEdge V)
  let em : Fin m≃PairEdge V := (equivFinOfNatCard m rfl).symm
  let pull:=(reindexBits em)
  let ends:=fun i : Fin m => (em i).val
  let f:=fun v (b : Fin m → Bool) => pairFactor d g v (pull b)
  let k:=fun v => 2*pairDegree d g v+dummyCount d g v
  have hk : ∑ v,k v=2*m := by
    simp only [k,pair_coordinate_incidence]
    exact incidence_sum
  have hn : ∀ v b,0≤f v b := fun v b => local_factor_nonneg _
  have hd : Depends ends f := by
    intro v x y hxy
    apply pairFactor_depends
    intro e he
    change x (em.symm e)=y (em.symm e)
    apply hxy
    simpa only [ends,em.apply_symm_apply] using he
  have hl : ∀ v,avg m (fun b => f v b^2)≤
      (((pairDegree d g v+1).factorial : ℝ)^2)/(2 : ℝ)^(k v) := by
    intro v
    let e:=pull.trans (pairBitCoordinates d g v)
    apply local_norm_bound m (pairDegree d g v) (dummyCount d g v) (outsideCount d g v)
      (pair_coordinate_size d g v) e (f v)
    intro b
    change localFactor ((pairBitCoordinates d g v)
      (pull (pull.symm ((pairBitCoordinates d g v).symm b))))=localFactor b
    rw [pull.apply_symm_apply,(pairBitCoordinates d g v).apply_symm_apply]
  have h:=finite_graph_sum_bound_degrees m ends (fun i => ne_of_lt (em i).property) f hn hd k hk
    (fun v => ((pairDegree d g v+1).factorial : ℝ)) (by intros;positivity) hl
  have hs:=pull.sum_comp (fun b => ∏ v,pairFactor d g v b)
  exact hs ▸ h

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEdgeResearch DigraphCoordinatesResearch
open DigraphNormResearch

def outBit {V : Type*} [LinearOrder V] (v : V) (b : PairEdge V → Bool) (e : PairEdge V) : Bool :=
  (b e).xor (decide (e.val.2=v))

theorem outBit_orientation {V : Type*} [LinearOrder V] (A : V → V → Bool) (v : V) (e : Inc v)
    (hactive : oriented A e.val.val.1 e.val.val.2=true ∨ oriented A e.val.val.2 e.val.val.1=true) :
    outBit v (fun e : PairEdge V => oriented A e.val.1 e.val.2) e.val=
      oriented A v (incidenceEquiv v e).val := by
  rcases e with ⟨⟨⟨a,b⟩,hab⟩,hv⟩
  rcases hv with rfl|rfl
  · simp [outBit,incidenceEquiv,ne_of_lt hab,ne_of_gt hab]
  · have hn:=oriented_no_reverse A a b
    cases h₁ : oriented A a b <;> cases h₂ : oriented A b a <;>
      simp_all [outBit,incidenceEquiv,ne_of_lt hab,ne_of_gt hab]

theorem ones_equiv_count {A : Type*} [Finite A] (c : ℕ) (e : Fin c≃A) (f : A → Bool) :
    ones (fun i => f (e i))=Nat.card {a // f a=true} := by
  have h : ones (fun i => f (e i))=Nat.card {i : Fin c // f (e i)=true} := by
    unfold ones
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [h]
  exact Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem outgoing_incidence_count {V : Type*} [Fintype V] [LinearOrder V]
    (A R : V → V → Bool) (hs : ∀ u v,R u v=R v u) (hl : ∀ v,R v v=false)
    (support : ∀ u v,R u v=true → oriented A u v=true ∨ oriented A v u=true) (v : V) :
    Nat.card {e : {e : Inc v // R e.val.val.1 e.val.val.2=true} //
      outBit v (fun e : PairEdge V => oriented A e.val.1 e.val.2) e.val.val=true}=
      rowCount (fun u w => R u w && oriented A u w) v := by
  let eG:=colouredIncidenceEquiv R hs hl v
  let ef : {e : {e : Inc v // R e.val.val.1 e.val.val.2=true} //
        outBit v (fun e : PairEdge V => oriented A e.val.1 e.val.2) e.val.val=true}≃
      {w : {w : V // R v w=true} // oriented A v w.val=true} := eG.subtypeEquiv (fun e => by
    change outBit v (fun e : PairEdge V => oriented A e.val.1 e.val.2) e.val.val=true ↔
      oriented A v (incidenceEquiv v e.val).val=true
    rw [outBit_orientation A v e.val (support _ _ e.property)]
    )
  have hflat : {w : {w : V // R v w=true} // oriented A v w.val=true}≃
      {w : V // (R v w && oriented A v w)=true} := {
    toFun:=fun w => ⟨w.val.val,by simpa only [Bool.and_eq_true] using And.intro w.val.property w.property⟩
    invFun:=fun w => ⟨⟨w.val,(Bool.and_eq_true_iff.mp w.property).1⟩,(Bool.and_eq_true_iff.mp w.property).2⟩
    left_inv:=by intro w;rfl
    right_inv:=by intro w;rfl}
  rw [Nat.card_congr ef,Nat.card_congr hflat,Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype,rowCount]

theorem exclusive_support_state {V : Type*} [Fintype V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) (b : Bool) (u v : V)
    (h : exclusive (stateGraph d z b).val (stateGraph d z (!b)).val u v=true) :
    oriented z.1.val u v=true ∨ oriented z.1.val v u=true := by
  have hne : (stateGraph d z b).val u v≠(stateGraph d z (!b)).val u v := by
    cases h₁ : (stateGraph d z b).val u v <;> cases h₂ : (stateGraph d z (!b)).val u v <;>
      simp_all [exclusive]
  apply (graphColour_exclusive z.1.val z.2.val.2 u v).mp
  cases b
  · exact hne.symm
  · exact hne

theorem red_coordinate_function {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (b : PairEdge V → Bool) :
    (pairBitCoordinates d g v b).1=fun i => outBit v b
      (((equivFinOfNatCard _ (local_red_card d g v)).symm i).val) := by
  funext i
  let er:=equivFinOfNatCard _ (local_red_card d g v)
  change (b (er.symm i).val).xor (localBias d g v (er.symm i).val)=outBit v b (er.symm i).val
  simp only [localBias,(er.symm i).property,true_or,if_true,outBit]

theorem blue_coordinate_function {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (v : V) (b : PairEdge V → Bool) :
    (pairBitCoordinates d g v b).2.1=fun i => outBit v b
      (((equivFinOfNatCard _ (local_blue_card d g v)).symm i).val) := by
  funext i
  let eb:=equivFinOfNatCard _ (local_blue_card d g v)
  change (b (eb.symm i).val).xor (localBias d g v (eb.symm i).val)=outBit v b (eb.symm i).val
  simp only [localBias,(eb.symm i).property,or_true,if_true,outBit]

theorem state_red_ones {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) (v : V) :
    ones (pairBitCoordinates d (statePair d z) v (orientationCode d z)).1=
      rowCount (coloured z.1.val z.2.val.2 true) v := by
  rw [red_coordinate_function]
  rw [ones_equiv_count _ (equivFinOfNatCard _ (local_red_card d (statePair d z) v)).symm
    (fun e => outBit v (orientationCode d z) e.val)]
  let eR:=localRedEquiv d (statePair d z) v
  let ef : {e : {e : PairEdge V // localClass d (statePair d z) v e=0} //
      outBit v (orientationCode d z) e.val=true}≃
      {e : {e : Inc v // exclusive (stateGraph d z true).val (stateGraph d z false).val
        e.val.val.1 e.val.val.2=true} // outBit v (orientationCode d z) e.val.val=true} :=
    eR.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr ef]
  trans rowCount (fun u w => exclusive (stateGraph d z true).val (stateGraph d z false).val u w &&
    oriented z.1.val u w) v
  · exact outgoing_incidence_count z.1.val _
      (exclusive_symm _ _ (stateGraph d z true).property.2 (stateGraph d z false).property.2)
      (exclusive_no_loops _ _ (stateGraph d z true).property.1.1)
      (exclusive_support_state d z true) v
  · apply congrArg (fun M => rowCount M v)
    funext u w
    exact (coloured_as_exclusive z.1.val z.2.val.2 true u w).symm

theorem state_blue_ones {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) (v : V) :
    ones (pairBitCoordinates d (statePair d z) v (orientationCode d z)).2.1=
      rowCount (coloured z.1.val z.2.val.2 false) v := by
  rw [blue_coordinate_function]
  rw [ones_equiv_count _ (equivFinOfNatCard _ (local_blue_card d (statePair d z) v)).symm
    (fun e => outBit v (orientationCode d z) e.val)]
  let eB:=localBlueEquiv d (statePair d z) v
  let ef : {e : {e : PairEdge V // localClass d (statePair d z) v e=1} //
      outBit v (orientationCode d z) e.val=true}≃
      {e : {e : Inc v // exclusive (stateGraph d z false).val (stateGraph d z true).val
        e.val.val.1 e.val.val.2=true} // outBit v (orientationCode d z) e.val.val=true} :=
    eB.subtypeEquiv (fun _ => Iff.rfl)
  rw [Nat.card_congr ef]
  trans rowCount (fun u w => exclusive (stateGraph d z false).val (stateGraph d z true).val u w &&
    oriented z.1.val u w) v
  · exact outgoing_incidence_count z.1.val _
      (exclusive_symm _ _ (stateGraph d z false).property.2 (stateGraph d z true).property.2)
      (exclusive_no_loops _ _ (stateGraph d z false).property.1.1)
      (exclusive_support_state d z false) v
  · apply congrArg (fun M => rowCount M v)
    funext u w
    exact (coloured_as_exclusive z.1.val z.2.val.2 false u w).symm

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEdgeResearch DigraphCoordinatesResearch
open DigraphNormResearch DigraphLabelResearch

theorem state_dummy_coordinates {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) (v : V) :
    (pairBitCoordinates d (statePair d z) v (orientationCode d z)).2.2.1=(fun _ => false) := by
  funext i
  let g:=statePair d z
  let e:=(pairCoordinates d g v).symm (.inr (.inr (.inl i)))
  have hcl : localClass d g v e=2 := pairCoordinates_inverse_class d g v _
  have hi : e.val.1=v ∨ e.val.2=v := localClass_incident d g v e (by rw [hcl];decide)
  have hr : exclusive g.1.val g.2.val e.val.1 e.val.2≠true := by
    intro h
    have hx:=(localClass_zero d g v e).mpr ⟨hi,h⟩
    rw [hcl] at hx
    contradiction
  have hb : exclusive g.2.val g.1.val e.val.1 e.val.2≠true := by
    intro h
    have hx:=(localClass_one d g v e).mpr ⟨hi,h⟩
    rw [hcl] at hx
    contradiction
  have heq : g.1.val e.val.1 e.val.2=g.2.val e.val.1 e.val.2 := by
    cases h₁ : g.1.val e.val.1 e.val.2 <;> cases h₂ : g.2.val e.val.1 e.val.2 <;>
      simp_all [exclusive]
  have ho : oriented z.1.val e.val.1 e.val.2=false := by
    cases hh : oriented z.1.val e.val.1 e.val.2
    · rfl
    · have hne:=(graphColour_exclusive z.1.val z.2.val.2 e.val.1 e.val.2).mpr (Or.inl hh)
      exact (hne heq).elim
  change (orientationCode d z e).xor (localBias d g v e)=false
  simp only [orientationCode,ho,localBias,hcl,show (2 : Fin 4)≠0 by decide,
    show (2 : Fin 4)≠1 by decide,false_or,if_false,Bool.xor_false]

theorem coloured_out_sum {V : Type*} [Fintype V] (A : V → V → Bool)
    (c : Arcs (oriented A) → Bool) (v : V) :
    rowCount (coloured A c true) v+rowCount (coloured A c false) v=rowCount (oriented A) v := by
  have h : rowZ (coloured A c true) v+rowZ (coloured A c false) v=rowZ (oriented A) v := by
    unfold rowZ
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => coloured_partition A c v w)
  rw [rowZ_card,rowZ_card,rowZ_card] at h
  exact_mod_cast h

theorem pairFactor_on_state {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) (v : V) :
    pairFactor d (statePair d z) v (orientationCode d z)=
      ((rowCount (coloured z.1.val z.2.val.2 true) v).factorial : ℝ)*
        ((rowCount (coloured z.1.val z.2.val.2 false) v).factorial : ℝ) := by
  have hs : rowCount (coloured z.1.val z.2.val.2 true) v+
      rowCount (coloured z.1.val z.2.val.2 false) v=pairDegree d (statePair d z) v := by
    rw [coloured_out_sum]
    exact (state_exclusive_degree d z v).symm
  have hsub : pairDegree d (statePair d z) v-rowCount (coloured z.1.val z.2.val.2 true) v=
      rowCount (coloured z.1.val z.2.val.2 false) v := by omega
  unfold pairFactor localFactor
  rw [state_dummy_coordinates,if_pos rfl]
  unfold localWeight
  rw [state_red_ones,state_blue_ones,if_pos hs,hsub]

theorem state_label_counts {V : Type*} [Fintype V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) (v : V) (b : Bool) :
    Nat.card {a : Arcs (oriented z.1.val) //
      baseSource (transitionReindex (Degrees d) z).1 a=(v,b)}=
      rowCount (coloured z.1.val z.2.val.2 b) v := by
  let ef : {a : Arcs (oriented z.1.val) // baseSource (transitionReindex (Degrees d) z).1 a=(v,b)}≃
      {a : Arcs (oriented z.1.val) // source a=v ∧ z.2.val.2 a=b} :=
    Equiv.subtypeEquivRight (fun a => by
      change (source a,z.2.val.2 a)=(v,b) ↔ source a=v ∧ z.2.val.2 a=b
      simp only [Prod.mk.injEq])
  rw [Nat.card_congr ef,Nat.card_congr (colouredOutEquiv z.1.val z.2.val.2 b v),Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype,rowCount]

theorem state_key_fibre_real_bound {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) :
    (Nat.card {w : TransitionStates (Degrees d) // stateKey d w=stateKey d z} : ℝ)≤
      ∏ v,pairFactor d (statePair d z) v (orientationCode d z) := by
  have h:=label_perm_count_le (baseSource (transitionReindex (Degrees d) z).1)
    (baseTarget (transitionReindex (Degrees d) z).1)
  simp only [Fintype.card_eq_nat_card,Fintype.prod_prod_type,Fintype.prod_bool] at h
  have hc:=(state_key_fibre_count d z).trans h
  have hp : (∏ v,(Nat.card {a : Arcs (oriented z.1.val) //
        baseSource (transitionReindex (Degrees d) z).1 a=(v,true)}).factorial*
      (Nat.card {a : Arcs (oriented z.1.val) //
        baseSource (transitionReindex (Degrees d) z).1 a=(v,false)}).factorial)=
      ∏ v,(rowCount (coloured z.1.val z.2.val.2 true) v).factorial*
        (rowCount (coloured z.1.val z.2.val.2 false) v).factorial := by
    apply Finset.prod_congr rfl
    intro v _
    exact congrArg₂ (fun k l : ℕ => k.factorial*l.factorial)
      (state_label_counts d z v true) (state_label_counts d z v false)
  have hc' : Nat.card {w : TransitionStates (Degrees d) // stateKey d w=stateKey d z}≤
      ∏ v,(rowCount (coloured z.1.val z.2.val.2 true) v).factorial*
        (rowCount (coloured z.1.val z.2.val.2 false) v).factorial := by
    calc
      _ ≤ _ := hc
      _ = _ := hp
  have hr : (Nat.card {w : TransitionStates (Degrees d) // stateKey d w=stateKey d z} : ℝ)≤
      ∏ v,((rowCount (coloured z.1.val z.2.val.2 true) v).factorial : ℝ)*
        ((rowCount (coloured z.1.val z.2.val.2 false) v).factorial : ℝ) := by exact_mod_cast hc'
  simpa only [pairFactor_on_state] using hr

end DigraphModelResearch


namespace DigraphModelResearch

open scoped BigOperators Classical
open DigraphCountResearch DigraphSwitchResearch DigraphEulerResearch DigraphEdgeResearch
open DigraphNormResearch DigraphAnalyticResearch

theorem arbitrary_key_fibre_bound {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) (b : PairEdge V → Bool) :
    (Nat.card {z : TransitionStates (Degrees d) // stateKey d z=(g,b)} : ℝ)≤
      ∏ v,pairFactor d g v b := by
  classical
  by_cases h : Nonempty {z : TransitionStates (Degrees d) // stateKey d z=(g,b)}
  · obtain ⟨z,hz⟩:=h
    let ef : {w : TransitionStates (Degrees d) // stateKey d w=(g,b)}≃
        {w : TransitionStates (Degrees d) // stateKey d w=stateKey d z} :=
      Equiv.subtypeEquivRight (fun w => by rw [hz])
    rw [Nat.card_congr ef]
    have hp : statePair d z=g := congrArg Prod.fst hz
    have hc : orientationCode d z=b := congrArg Prod.snd hz
    simpa only [hp,hc] using state_key_fibre_real_bound d z
  · haveI : IsEmpty {z : TransitionStates (Degrees d) // stateKey d z=(g,b)} := not_nonempty_iff.mp h
    rw [Nat.card_eq_fintype_card,Fintype.card_of_isEmpty,Nat.cast_zero]
    exact Finset.prod_nonneg (fun v _ => local_factor_nonneg _)

theorem pair_fibre_count_bound {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) :
    (Nat.card {z : TransitionStates (Degrees d) // statePair d z=g} : ℝ)≤
      ∏ v,((pairDegree d g v+1).factorial : ℝ) := by
  let F:={z : TransitionStates (Degrees d) // statePair d z=g}
  let f : F → (PairEdge V → Bool) := fun z => orientationCode d z.val
  let ef : ∀ b : PairEdge V → Bool,{z : F // f z=b}≃
      {z : TransitionStates (Degrees d) // stateKey d z=(g,b)} := fun b => {
    toFun:=fun z => ⟨z.val.val,Prod.ext z.val.property z.property⟩
    invFun:=fun z => ⟨⟨z.val,congrArg Prod.fst z.property⟩,congrArg Prod.snd z.property⟩
    left_inv:=by intro z;rfl
    right_inv:=by intro z;rfl}
  have hc:=Nat.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Nat.card_sigma] at hc
  have hsum : Nat.card F=∑ b : PairEdge V → Bool,Nat.card
      {z : TransitionStates (Degrees d) // stateKey d z=(g,b)} :=
    hc.symm.trans (Finset.sum_congr rfl (fun b _ => Nat.card_congr (ef b)))
  calc
    _ = ∑ b : PairEdge V → Bool,(Nat.card
        {z : TransitionStates (Degrees d) // stateKey d z=(g,b)} : ℝ) := by rw [hsum,Nat.cast_sum]
    _ ≤ ∑ b : PairEdge V → Bool,∏ v,pairFactor d g v b :=
      Finset.sum_le_sum (fun b _ => arbitrary_key_fibre_bound d g b)
    _ ≤ _ := pair_orientation_sum_bound d g

noncomputable def pairLastExitWeight {V : Type*} [Fintype V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) : ℝ :=
  ∏ v,((pairDegree d g v-1).factorial : ℝ)

theorem pairLastExitWeight_pos {V : Type*} [Fintype V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) : 0<pairLastExitWeight d g := by
  apply Finset.prod_pos
  intro v _
  exact_mod_cast Nat.factorial_pos (pairDegree d g v-1)

theorem state_lastExitWeight {V : Type*} [Fintype V] (d : V → ℕ)
    (z : TransitionStates (Degrees d)) : lastExitWeight z.1.val=pairLastExitWeight d (statePair d z) := by
  apply Finset.prod_congr rfl
  intro v _
  exact congrArg (fun c : ℕ => ((c-1).factorial : ℝ)) (state_exclusive_degree d z v).symm

theorem pair_fibre_weight_bound {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ)
    (g : UndirectedMatrices d×UndirectedMatrices d) :
    (∑ z : {z : TransitionStates (Degrees d) // statePair d z=g},1/lastExitWeight z.val.1.val)≤
      (∏ v,(1+(d v : ℝ)))^2 := by
  have he : ∀ z : {z : TransitionStates (Degrees d) // statePair d z=g},
      lastExitWeight z.val.1.val=pairLastExitWeight d g := by
    intro z
    rw [state_lastExitWeight,z.property]
  calc
    _ = (Nat.card {z : TransitionStates (Degrees d) // statePair d z=g} : ℝ)/pairLastExitWeight d g := by
      simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_eq_nat_card,
        div_eq_mul_inv,one_mul]
    _ ≤ (∏ v,((pairDegree d g v+1).factorial : ℝ))/pairLastExitWeight d g :=
      div_le_div_of_nonneg_right (pair_fibre_count_bound d g) (pairLastExitWeight_pos d g).le
    _ = ∏ v,((pairDegree d g v+1).factorial : ℝ)/((pairDegree d g v-1).factorial : ℝ) :=
      (Finset.prod_div_distrib _ _).symm
    _ ≤ ∏ v,(1+(d v : ℝ))^2 := by
      apply Finset.prod_le_prod
      · intro v _
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · intro v _
        calc
          _ ≤ (pairDegree d g v+1 : ℝ)^2 := factorial_ratio_bound _
          _ ≤ _ := by
            apply pow_le_pow_left₀ (by positivity)
            have hc : pairDegree d g v≤d v := exclusive_degree_le d g.1 g.2 v
            have hr : (pairDegree d g v : ℝ)≤d v := by exact_mod_cast hc
            linarith
    _ = _ := Finset.prod_pow _ _ _

theorem even_graph_pair_count_bound {V : Type*} [Fintype V] [LinearOrder V] (d : V → ℕ) :
    (Nat.card (EvenMatrices (Degrees d)) : ℝ)≤
      (Nat.card (UndirectedMatrices d) : ℝ)^2*(∏ v,(1+(d v : ℝ)))^2 := by
  have hl:=weighted_transition_lower (Degrees d) (degrees_balanced d)
  simp only [univ_finiteUniv] at hl
  have hf (g : UndirectedMatrices d×UndirectedMatrices d) :
      (∑ z∈finiteUniv {z : TransitionStates (Degrees d) // statePair d z=g},
        1/lastExitWeight z.val.1.val)≤(∏ v∈finiteUniv V,(1+(d v : ℝ)))^2 := by
    have h:=pair_fibre_weight_bound d g
    simpa only [univ_finiteUniv] using h
  have hu:=weighted_fibre_bound_canonical (statePair d) (fun z => 1/lastExitWeight z.1.val)
    ((∏ v∈finiteUniv V,(1+(d v : ℝ)))^2) hf
  have h:=hl.trans hu
  simpa only [Nat.card_prod,Nat.cast_mul,pow_two,univ_finiteUniv] using h

end DigraphModelResearch


namespace DigraphOriginalShape

open scoped BigOperators

abbrev Adjacency (n : ℕ) := Fin n → Fin n → Bool

def HasDirectedDegrees {n : ℕ} (d : Fin n → ℕ) (A : Adjacency n) : Prop :=
  (∀ i : Fin n,A i i=false) ∧ ∀ i : Fin n,
    (Finset.univ.filter fun j : Fin n => A i j=true).card=d i ∧
    (Finset.univ.filter fun j : Fin n => A j i=true).card=d i

abbrev Digraphs {n : ℕ} (d : Fin n → ℕ) := {A : Adjacency n // HasDirectedDegrees d A}
abbrev Graphs {n : ℕ} (d : Fin n → ℕ) :=
  {A : Adjacency n // HasDirectedDegrees d A ∧ ∀ i j : Fin n,A i j=A j i}

noncomputable def edgeCount {n : ℕ} (d : Fin n → ℕ) : ℝ := ((∑ i,d i : ℕ) : ℝ)/2

end DigraphOriginalShape

namespace DigraphModelResearch

open scoped BigOperators

/-- Exact statement shape, copied for scratch checking without relying on the
VM already having this root's generated OMAStatements module. -/
theorem research_root :
    ∃ C : ℝ,0<C ∧ ∀ (n : ℕ),0<n → ∀ d : Fin n → ℕ,
      (∀ i,0<d i) → Nonempty (DigraphOriginalShape.Graphs d) →
      Real.sqrt (Nat.card (DigraphOriginalShape.Digraphs d) : ℝ)*
        Real.exp (-C*(n : ℝ)*Real.log (2+DigraphOriginalShape.edgeCount d/(n : ℝ)))≤
          (Nat.card (DigraphOriginalShape.Graphs d) : ℝ) := by
  refine ⟨4,by norm_num,?_⟩
  intro n hn d _ hg
  change Nonempty (UndirectedMatrices d) at hg
  have h:=comparison_from_even_bound (fun n d _ => even_graph_pair_count_bound d) n hn d hg
  have he : DigraphOriginalShape.edgeCount d/(n : ℝ)=((∑ i,d i : ℕ) : ℝ)/(2*(n : ℝ)) := by
    unfold DigraphOriginalShape.edgeCount
    rw [div_div]
  change Real.sqrt (Nat.card {A // Degrees d A} : ℝ)*
    Real.exp (-4*(n : ℝ)*Real.log (2+DigraphOriginalShape.edgeCount d/(n : ℝ)))≤
      (Nat.card (UndirectedMatrices d) : ℝ)
  simpa only [he] using h

end DigraphModelResearch



theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02191.main := by
  exact DigraphModelResearch.research_root
