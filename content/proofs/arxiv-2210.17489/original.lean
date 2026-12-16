import OMAStatements.S_arxiv_2210_17489
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Choose
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Partition.Finpartition
import Mathlib.Tactic.NormNum

/- Explicit long-subdivision counterexample at r = 73 on 11,753 vertices.
Definitions: @SulkBash, PR39553. Source conjecture: Ajit Diwan and Aniruddha Joshi,
Clique factors in powers of graphs, arXiv:2210.17489v2,
DOI 10.48550/arXiv.2210.17489 (unrefereed preprint).
The counterexample and counting argument are our own. -/


/- Own short-walk potential for a long subdivision. No claim of a root
   counterexample is made by this auxiliary file. -/
namespace CliqueSubdivision

variable {B E : Type*} [DecidableEq B] [DecidableEq E]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
abbrev Vertex (N : E → ℕ) := B ⊕ (Σ e, Fin (N e))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def point (N : E → ℕ) (ends : E → Fin 2 → B) (e : E) :
    Fin (N e+2) → Vertex (B := B) N :=
  Fin.cons (Sum.inl (ends e 0))
    (Fin.snoc (fun i : Fin (N e) => Sum.inr ⟨e,i⟩) (Sum.inl (ends e 1)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
@[simp] noncomputable def point_zero (N : E → ℕ) (ends : E → Fin 2 → B) (e : E) :
    point N ends e 0 = Sum.inl (ends e 0) := by rw [point,Fin.cons_zero]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
@[simp] noncomputable def point_last (N : E → ℕ) (ends : E → Fin 2 → B) (e : E) :
    point N ends e (Fin.last (N e+1)) = Sum.inl (ends e 1) := by
  rw [point,Fin.cons_last,Fin.snoc_last]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
@[simp] noncomputable def point_inner (N : E → ℕ) (ends : E → Fin 2 → B) (e : E)
    (i : Fin (N e)) : point N ends e i.castSucc.succ = Sum.inr ⟨e,i⟩ := by
  rw [point,Fin.cons_succ,Fin.snoc_castSucc]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def Step (N : E → ℕ) (ends : E → Fin 2 → B)
    (x y : Vertex (B := B) N) : Prop :=
  ∃ e, ∃ i : Fin (N e+1), x=point N ends e i.castSucc ∧ y=point N ends e i.succ

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def graph (N : E → ℕ) (ends : E → Fin 2 → B) : SimpleGraph (Vertex (B := B) N) :=
  SimpleGraph.fromRel (Step N ends)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def gap (a b : ℕ) : ℕ := (a-b)+(b-a)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def gap_zero (a : ℕ) : gap a 0=a := by simp [gap]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def gap_self (a : ℕ) : gap a a=0 := by simp [gap]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def gap_succ (a b : ℕ) : gap a (b+1)  ≤  gap a b+1 ∧ gap a b  ≤  gap a (b+1)+1 := by
  unfold gap
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def radius (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (x : Vertex (B := B) N) (b : B) : ℕ :=
  match x with
  | .inl a => if a=b then 0 else cap
  | .inr ⟨e,i⟩ => min cap
      (min (if ends e 0=b then i.val+1 else cap)
           (if ends e 1=b then N e-i.val else cap))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def direct (N : E → ℕ) (cap : ℕ) (x : Vertex (B := B) N) (e : E) (t : ℕ) : ℕ :=
  match x with
  | .inl _ => cap
  | .inr ⟨f,i⟩ => if f=e then gap (i.val+1) t else cap

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def formula (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (x : Vertex (B := B) N) (e : E) (t : ℕ) : ℕ :=
  min cap (min (direct N cap x e t)
    (min (radius N ends cap x (ends e 0)+t)
         (radius N ends cap x (ends e 1)+(N e+1-t))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def potential (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (x y : Vertex (B := B) N) : ℕ :=
  match y with
  | .inl b => radius N ends cap x b
  | .inr ⟨e,i⟩ => formula N ends cap x e (i.val+1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def radius_le (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (x : Vertex (B := B) N) (b : B) : radius N ends cap x b  ≤  cap := by
  cases x with
  | inl a => simp only [radius]; split <;> omega
  | inr a => exact Nat.min_le_left _ _

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def radius_start (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (x : Vertex (B := B) N) (e : E) :
    radius N ends cap x (ends e 0)  ≤  direct N cap x e 0 := by
  cases x with
  | inl a => exact radius_le _ _ _ _ _
  | inr a =>
    obtain ⟨f,i⟩ := a
    by_cases hf : f=e
    · subst f
      simp only [direct, if_pos rfl, gap_zero, radius, if_pos rfl]
      exact (Nat.min_le_right _ _).trans (Nat.min_le_left _ _)
    · simpa only [direct, if_neg hf] using radius_le N ends cap (Sum.inr ⟨f,i⟩) (ends e 0)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def radius_end (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (x : Vertex (B := B) N) (e : E) :
    radius N ends cap x (ends e 1)  ≤  direct N cap x e (N e+1) := by
  cases x with
  | inl a => exact radius_le _ _ _ _ _
  | inr a =>
    obtain ⟨f,i⟩ := a
    by_cases hf : f=e
    · subst f
      have hi := i.isLt
      simp only [direct, if_pos rfl, radius, if_pos rfl,ite_true,ite_false]
      have hh : min cap (min (if ends e 0=ends e 1 then i.val+1 else cap) (N e-i.val))  ≤  N e-i.val :=
        (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
      unfold gap
      omega
    · simpa only [direct, if_neg hf] using radius_le N ends cap (Sum.inr ⟨f,i⟩) (ends e 1)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def formula_zero (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (hl : ∀ e, cap  ≤  N e+1) (x : Vertex (B := B) N) (e : E) :
    formula N ends cap x e 0=radius N ends cap x (ends e 0) := by
  have h1 := radius_le N ends cap x (ends e 0)
  have h2 := radius_start N ends cap x e
  have h3 := hl e
  simp only [formula, Nat.add_zero, Nat.sub_zero]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def formula_last (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (hl : ∀ e, cap  ≤  N e+1) (x : Vertex (B := B) N) (e : E) :
    formula N ends cap x e (N e+1)=radius N ends cap x (ends e 1) := by
  have h1 := radius_le N ends cap x (ends e 1)
  have h2 := radius_end N ends cap x e
  have h3 := hl e
  simp only [formula, Nat.sub_self, Nat.add_zero]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def potential_point (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (hl : ∀ e, cap  ≤  N e+1) (x : Vertex (B := B) N) (e : E)
    (i : Fin (N e+2)) :
    potential N ends cap x (point N ends e i)=formula N ends cap x e i.val := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [point_zero, potential, Fin.val_zero] using (formula_zero N ends cap hl x e).symm
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [point,Fin.cons_succ,Fin.snoc_last]
      exact (formula_last N ends cap hl x e).symm
    · simp only [point_inner, potential, Fin.val_succ, Fin.val_castSucc]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def direct_succ (N : E → ℕ) (cap : ℕ) (x : Vertex (B := B) N) (e : E) (t : ℕ) :
    direct N cap x e (t+1)  ≤  direct N cap x e t+1 ∧
      direct N cap x e t  ≤  direct N cap x e (t+1)+1 := by
  cases x with
  | inl _ => simp only [direct]; omega
  | inr a =>
    obtain ⟨f,i⟩ := a
    by_cases hf : f=e
    · simp only [direct, if_pos hf]; exact gap_succ _ _
    · simp only [direct, if_neg hf]; omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def formula_succ (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (x : Vertex (B := B) N) (e : E) (t : ℕ) :
    formula N ends cap x e (t+1)  ≤  formula N ends cap x e t+1 ∧
      formula N ends cap x e t  ≤  formula N ends cap x e (t+1)+1 := by
  have hh := direct_succ N cap x e t
  unfold formula
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def potential_adj (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (hl : ∀ e, cap  ≤  N e+1) (x y z : Vertex (B := B) N)
    (ha : (graph N ends).Adj y z) :
    potential N ends cap x z  ≤  potential N ends cap x y+1 := by
  rcases ha.2 with ⟨e,i,rfl,rfl⟩ | ⟨e,i,rfl,rfl⟩
  · rw [potential_point N ends cap hl, potential_point N ends cap hl]
    exact (formula_succ N ends cap x e i.val).1
  · rw [potential_point N ends cap hl, potential_point N ends cap hl]
    exact (formula_succ N ends cap x e i.val).2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def potential_self (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (x : Vertex (B := B) N) : potential N ends cap x x=0 := by
  cases x with
  | inl a => simp [potential,radius]
  | inr a => obtain ⟨e,i⟩ := a; simp [potential,formula,direct,gap_self]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def potential_walk (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (hl : ∀ e, cap  ≤  N e+1) (x y z : Vertex (B := B) N)
    (p : (graph N ends).Walk y z) :
    potential N ends cap x z  ≤  potential N ends cap x y+p.length := by
  induction p with
  | nil => simp
  | @cons y a z h q ih =>
    have hh := potential_adj N ends cap hl x y a h
    simp only [SimpleGraph.Walk.length_cons]
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def short_walk (N : E → ℕ) (ends : E → Fin 2 → B) (cap : ℕ)
    (hl : ∀ e, cap  ≤  N e+1) (x y : Vertex (B := B) N)
    (p : (graph N ends).Walk x y) : potential N ends cap x y  ≤  p.length := by
  simpa only [potential_self, Nat.zero_add] using potential_walk N ends cap hl x x y p

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def depth (N : E → ℕ) (e : E) (s : Fin 2) (i : Fin (N e)) : ℕ :=
  if s=0 then i.val+1 else N e-i.val

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
@[simp] noncomputable def depth_zero (N : E → ℕ) (e : E) (i : Fin (N e)) :
    depth N e 0 i=i.val+1 := by simp [depth]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
@[simp] noncomputable def depth_one (N : E → ℕ) (e : E) (i : Fin (N e)) :
    depth N e 1 i=N e-i.val := by simp [depth]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def radius_inner_small (N : E → ℕ) (ends : E → Fin 2 → B) (cap r t : ℕ)
    (hr : r < cap) (e : E) (i : Fin (N e)) (b : B) :
    radius N ends cap (Sum.inr ⟨e,i⟩) b+t ≤ r ↔
      (ends e 0=b ∧ i.val+1+t ≤ r) ∨ (ends e 1=b ∧ N e-i.val+t ≤ r) := by
  by_cases h0 : ends e 0=b <;> by_cases h1 : ends e 1=b <;>
    simp [radius,h0,h1] <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def close_centers (N : E → ℕ) (ends : E → Fin 2 → B) (cap r : ℕ)
    (hr : r < cap) (a b : B)
    (hh : potential N ends cap (Sum.inl a) (Sum.inl b) ≤ r) : a=b := by
  by_contra hab
  simp only [potential,radius,if_neg hab] at hh
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def close_inner_center (N : E → ℕ) (ends : E → Fin 2 → B) (cap r : ℕ)
    (hr : r < cap) (e : E) (i : Fin (N e)) (b : B)
    (hh : potential N ends cap (Sum.inr ⟨e,i⟩) (Sum.inl b) ≤ r) :
    ∃ s : Fin 2, ends e s=b ∧ depth N e s i ≤ r := by
  have hh' : radius N ends cap (Sum.inr ⟨e,i⟩) b+0 ≤ r := hh
  rcases (radius_inner_small N ends cap r 0 hr e i b).mp hh' with h|h
  · exact ⟨0,h.1,by simpa using h.2⟩
  · exact ⟨1,h.1,by simpa using h.2⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def close_inners (N : E → ℕ) (ends : E → Fin 2 → B) (cap r : ℕ)
    (hr : r < cap) (e f : E) (i : Fin (N e)) (j : Fin (N f))
    (hh : potential N ends cap (Sum.inr ⟨e,i⟩) (Sum.inr ⟨f,j⟩) ≤ r) :
    (e=f ∧ gap (i.val+1) (j.val+1) ≤ r) ∨
      ∃ s t : Fin 2, ends e s=ends f t ∧ depth N e s i+depth N f t j ≤ r := by
  change min cap (min (direct N cap (Sum.inr ⟨e,i⟩) f (j.val+1))
    (min (radius N ends cap (Sum.inr ⟨e,i⟩) (ends f 0)+(j.val+1))
      (radius N ends cap (Sum.inr ⟨e,i⟩) (ends f 1)+(N f+1-(j.val+1))))) ≤ r at hh
  have hc : ¬cap ≤ r := by omega
  simp only [min_le_iff,hc,false_or] at hh
  rcases hh with hd|h0|h1
  · by_cases hef : e=f
    · exact Or.inl ⟨hef,by simpa only [direct,if_pos hef] using hd⟩
    · simp only [direct,if_neg hef] at hd; omega
  · rcases (radius_inner_small N ends cap r (j.val+1) hr e i (ends f 0)).mp h0 with h|h
    · exact Or.inr ⟨0,0,h.1,by simpa only [depth_zero] using h.2⟩
    · exact Or.inr ⟨1,0,h.1,by simpa only [depth_one,depth_zero] using h.2⟩
  · have hsub : N f+1-(j.val+1)=N f-j.val := by omega
    rw [hsub] at h1
    rcases (radius_inner_small N ends cap r (N f-j.val) hr e i (ends f 1)).mp h1 with h|h
    · exact Or.inr ⟨0,1,h.1,by simpa only [depth_zero,depth_one] using h.2⟩
    · exact Or.inr ⟨1,1,h.1,by simpa only [depth_one] using h.2⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def depth_pos (N : E → ℕ) (e : E) (s : Fin 2) (i : Fin (N e)) :
    0 < depth N e s i := by
  have hi := i.isLt
  unfold depth
  split <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def depths_sum (N : E → ℕ) (e : E) (s t : Fin 2) (hst : s≠t)
    (i : Fin (N e)) : depth N e s i+depth N e t i=N e+1 := by
  have hi := i.isLt
  have hs := s.isLt
  have ht := t.isLt
  unfold depth
  split <;> split <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def Star (N : E → ℕ) (ends : E → Fin 2 → B) (r : ℕ) (b : B) : Set (Vertex (B := B) N) :=
  {x | x=Sum.inl b ∨ ∃ e, ∃ i : Fin (N e), ∃ s : Fin 2,
      x=Sum.inr ⟨e,i⟩ ∧ ends e s=b ∧ depth N e s i ≤ r}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def EdgeInterior (N : E → ℕ) (e : E) : Set (Vertex (B := B) N) :=
  {x | ∃ i : Fin (N e), x=Sum.inr ⟨e,i⟩}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def stars_disjoint (N : E → ℕ) (ends : E → Fin 2 → B) (r : ℕ)
    (hl : ∀ e, 2*r < N e+1) (a b : B) (hab : a≠b) :
    Disjoint (Star N ends r a) (Star N ends r b) := by
  apply Set.disjoint_left.mpr
  intro x ha hb
  rcases ha with rfl|⟨e,i,s,rfl,hes,hds⟩
  · rcases hb with hh|⟨f,j,t,hh,_,_⟩
    · exact hab (Sum.inl.inj hh)
    · cases hh
  · rcases hb with hh|⟨f,j,t,hh,hft,hdt⟩
    · cases hh
    · have heq : e=f := congrArg Sigma.fst (Sum.inr.inj hh)
      subst f
      have hij : i=j := by simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using Sum.inr.inj hh
      subst j
      have hst : s≠t := by intro h; subst t; exact hab (hes.symm.trans hft)
      have hsum := depths_sum N e s t hst i
      have hlen := hl e
      omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def Incident (ends : E → Fin 2 → B) (e : E) (b : B) : Prop := ∃ s, ends e s=b

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def incident_clique (ends : E → Fin 2 → B) (K : SimpleGraph B)
    (he : ∀ e, K.Adj (ends e 0) (ends e 1)) (e : E) (a b : B)
    (ha : Incident ends e a) (hb : Incident ends e b) (hne : a≠b) : K.Adj a b := by
  obtain ⟨s,rfl⟩ := ha
  obtain ⟨t,rfl⟩ := hb
  fin_cases s <;> fin_cases t
  · exact False.elim (hne rfl)
  · exact he e
  · exact (he e).symm
  · exact False.elim (hne rfl)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def incident_common (ends : E → Fin 2 → B) (K : SimpleGraph B)
    (he : ∀ e, K.Adj (ends e 0) (ends e 1))
    (htri : ∀ a b c, K.Adj a b → K.Adj b c → K.Adj c a → False)
    (hunique : ∀ e f a b, a≠b → Incident ends e a → Incident ends e b →
      Incident ends f a → Incident ends f b → e=f)
    (e f g : E) (hef : e≠f) (b : B)
    (heb : Incident ends e b) (hfb : Incident ends f b)
    (hge : ∃ a, Incident ends g a ∧ Incident ends e a)
    (hgf : ∃ a, Incident ends g a ∧ Incident ends f a) : Incident ends g b := by
  by_contra hgb
  obtain ⟨a,hga,hea⟩ := hge
  obtain ⟨c,hgc,hfc⟩ := hgf
  have hab : a≠b := by intro hh; exact hgb (hh ▸ hga)
  have hcb : c≠b := by intro hh; exact hgb (hh ▸ hgc)
  have hac : a≠c := by
    intro hh
    subst c
    exact hef (hunique e f b a (Ne.symm hab) heb hea hfb hfc)
  exact htri b a c
    (incident_clique ends K he e b a heb hea (Ne.symm hab))
    (incident_clique ends K he g a c hga hgc hac)
    (incident_clique ends K he f c b hfc hfb hcb)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def common_unique (ends : E → Fin 2 → B)
    (hunique : ∀ e f a b, a≠b → Incident ends e a → Incident ends e b →
      Incident ends f a → Incident ends f b → e=f)
    (e f : E) (hef : e≠f) (a b : B)
    (hea : Incident ends e a) (heb : Incident ends e b)
    (hfa : Incident ends f a) (hfb : Incident ends f b) : a=b := by
  by_contra hab
  exact hef (hunique e f a b hab hea heb hfa hfb)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def cross_close_star (N : E → ℕ) (ends : E → Fin 2 → B) (cap r : ℕ)
    (hr : r < cap)
    (hunique : ∀ e f a b, a≠b → Incident ends e a → Incident ends e b →
      Incident ends f a → Incident ends f b → e=f)
    (e f : E) (hef : e≠f) (i : Fin (N e)) (j : Fin (N f)) (b : B)
    (heb : Incident ends e b) (hfb : Incident ends f b)
    (hh : potential N ends cap (Sum.inr ⟨e,i⟩) (Sum.inr ⟨f,j⟩) ≤ r) :
    Sum.inr ⟨f,j⟩∈Star N ends r b := by
  rcases close_inners N ends cap r hr e f i j hh with ⟨heq,_⟩|⟨s,t,hst,hd⟩
  · exact False.elim (hef heq)
  · have hcommon : ends f t=b := common_unique ends hunique e f hef (ends f t) b
      ⟨s,hst⟩ heb ⟨t,rfl⟩ hfb
    exact Or.inr ⟨f,j,t,rfl,hcommon,by omega⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def clique_localization (N : E → ℕ) (ends : E → Fin 2 → B) (cap r : ℕ)
    (hr : r < cap) (K : SimpleGraph B)
    (he : ∀ e, K.Adj (ends e 0) (ends e 1))
    (htri : ∀ a b c, K.Adj a b → K.Adj b c → K.Adj c a → False)
    (hunique : ∀ e f a b, a≠b → Incident ends e a → Incident ends e b →
      Incident ends f a → Incident ends f b → e=f)
    (S : Set (Vertex (B := B) N)) (hS : S.Nonempty)
    (hclose : ∀ x∈S, ∀ y∈S, potential N ends cap x y ≤ r) :
    (∃ b, S⊆Star N ends r b) ∨ (∃ e, S⊆EdgeInterior N e) := by
  classical
  by_cases hc : ∃ b, Sum.inl b∈S
  · obtain ⟨b,hb⟩ := hc
    refine Or.inl ⟨b,fun x hx => ?_⟩
    cases x with
    | inl a =>
      have hab := close_centers N ends cap r hr a b (hclose _ hx _ hb)
      exact Or.inl (congrArg Sum.inl hab)
    | inr a =>
      obtain ⟨e,i⟩ := a
      obtain ⟨s,hes,hds⟩ := close_inner_center N ends cap r hr e i b (hclose _ hx _ hb)
      exact Or.inr ⟨e,i,s,rfl,hes,hds⟩
  have hinner : ∀ x∈S, ∃ e, ∃ i : Fin (N e), x=Sum.inr ⟨e,i⟩ := by
    intro x hx
    cases x with
    | inl a => exact False.elim (hc ⟨a,hx⟩)
    | inr a => obtain ⟨e,i⟩ := a; exact ⟨e,i,rfl⟩
  obtain ⟨x,hx⟩ := hS
  obtain ⟨e,i,rfl⟩ := hinner x hx
  by_cases hsame : ∀ x∈S, x∈EdgeInterior N e
  · exact Or.inr ⟨e,hsame⟩
  push Not at hsame
  obtain ⟨y,hy,hye⟩ := hsame
  obtain ⟨f,j,rfl⟩ := hinner y hy
  have hef : e≠f := by intro hh; subst f; exact hye ⟨j,rfl⟩
  obtain ⟨s,t,hst,_⟩ := (close_inners N ends cap r hr e f i j (hclose _ hx _ hy)).resolve_left
    (by rintro ⟨hh,_⟩; exact hef hh)
  let b := ends f t
  have heb : Incident ends e b := ⟨s,hst⟩
  have hfb : Incident ends f b := ⟨t,rfl⟩
  refine Or.inl ⟨b,fun z hz => ?_⟩
  obtain ⟨g,k,rfl⟩ := hinner z hz
  have hge : ∃ a, Incident ends g a ∧ Incident ends e a := by
    rcases close_inners N ends cap r hr g e k i (hclose _ hz _ hx) with ⟨hh,_⟩|⟨a,c,hac,_⟩
    · subst g; exact ⟨b,heb,heb⟩
    · exact ⟨ends e c,⟨a,hac⟩,⟨c,rfl⟩⟩
  have hgf : ∃ a, Incident ends g a ∧ Incident ends f a := by
    rcases close_inners N ends cap r hr g f k j (hclose _ hz _ hy) with ⟨hh,_⟩|⟨a,c,hac,_⟩
    · subst g; exact ⟨b,hfb,hfb⟩
    · exact ⟨ends f c,⟨a,hac⟩,⟨c,rfl⟩⟩
  have hgb := incident_common ends K he htri hunique e f g hef b heb hfb hge hgf
  by_cases hfg : f=g
  · subst g
    exact cross_close_star N ends cap r hr hunique e f hef i k b heb hfb (hclose _ hx _ hz)
  · exact cross_close_star N ends cap r hr hunique f g hfg j k b hfb hgb (hclose _ hy _ hz)

end CliqueSubdivision


namespace CliqueOwned

open Finset
variable {V B E C : Type*} [Fintype V] [Fintype C]
  [DecidableEq V] [DecidableEq B] [DecidableEq E] [DecidableEq C]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def fiber (f : V → C) (c : C) : Finset V := univ.filter (fun x => f x=c)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
@[simp] noncomputable def mem_fiber {f : V → C} {c : C} {x : V} : x∈fiber f c ↔ f x=c := by
  simp [fiber]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def fiber_perm (f : V → C) (e : V ≃ V) (c : C) :
    fiber (fun x => f (e x)) c=(fiber f c).map e.symm.toEmbedding := by
  ext x
  simp [fiber]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def card_fiber_perm (f : V → C) (e : V ≃ V) (c : C) :
    (fiber (fun x => f (e x)) c).card=(fiber f c).card := by
  rw [fiber_perm, Finset.card_map]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def owned (k : C → B ⊕ E) : Finset C := univ.filter (fun c => (k c).isLeft)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def mem_owned (k : C → B ⊕ E) (c : C) : c∈owned k ↔ (k c).isLeft=true := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def replace (k : C → B ⊕ E) (c : C) (e : E) : C → B ⊕ E :=
  fun d => if d=c then Sum.inr e else k d

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def owned_replace (k : C → B ⊕ E) (c : C) (b : B) (e : E)
    (hc : k c=Sum.inl b) : owned (replace k c e)=(owned k).erase c := by
  apply Finset.ext
  intro d
  simp only [mem_owned,Finset.mem_erase,replace]
  by_cases hd : d=c
  · subst d; simp
  · simp [hd]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def owned_replace_lt (k : C → B ⊕ E) (c : C) (b : B) (e : E)
    (hc : k c=Sum.inl b) : (owned (replace k c e)).card  <  (owned k).card := by
  rw [owned_replace k c b e hc]
  exact card_erase_lt_of_mem ((mem_owned k c).mpr (by rw [hc]; rfl))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
structure Valid (H : SimpleGraph V) (r : ℕ) (region : B ⊕ E → Finset V)
    (f : V → C) (k : C → B ⊕ E) : Prop where
  cards : ∀ c, (fiber f c).card=r
  clique : ∀ x y, f x=f y → x≠y → H.Adj x y
  region_mem : ∀ x, x∈region (k (f x))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def exists_minimal (H : SimpleGraph V) (r : ℕ) (region : B ⊕ E → Finset V)
    (f₀ : V → C) (k₀ : C → B ⊕ E) (h₀ : Valid H r region f₀ k₀) :
    ∃ (f : V → C) (k : C → B ⊕ E), Valid H r region f k ∧
      ∀ (f' : V → C) (k' : C → B ⊕ E), Valid H r region f' k' → (owned k).card  ≤  (owned k').card := by
  classical
  let P : ℕ → Prop := fun n => ∃ (f : V → C) (k : C → B ⊕ E), Valid H r region f k ∧ (owned k).card=n
  have hp : ∃ n, P n := ⟨(owned k₀).card,f₀,k₀,h₀,rfl⟩
  obtain ⟨f,k,hv,hcard⟩ := Nat.find_spec hp
  refine ⟨f,k,hv,fun f' k' hv' => ?_⟩
  rw [hcard]
  exact Nat.find_min' hp ⟨f',k',hv',rfl⟩

/- This is the local geometric input needed for the normalization. The arm
   has r vertices, its terminal tip has no neighbours elsewhere in the star,
   and the old centre can replace any member of a star clique. -/
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
structure ArmData (H : SimpleGraph V) (r : ℕ) (region : B ⊕ E → Finset V)
    (b : B) (e : E) where
  center : V
  arm : Finset V
  tip : V
  card_arm : arm.card=r
  tip_mem : tip∈arm
  center_not_mem : center∉arm
  center_star : center∈region (Sum.inl b)
  arm_edge : arm⊆region (Sum.inr e)
  arm_clique : H.IsClique (arm : Set V)
  center_adj : ∀ x∈region (Sum.inl b), x≠center → H.Adj center x
  tip_local : ∀ x∈region (Sum.inl b),
    (x=tip ∨ H.Adj tip x) → x=center ∨ x∈arm

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def reclassify (H : SimpleGraph V) (r : ℕ) (region : B ⊕ E → Finset V)
    (f : V → C) (k : C → B ⊕ E) (hv : Valid H r region f k)
    (c : C) (e : E) (hc : ∀ x, f x=c → x∈region (Sum.inr e)) :
    Valid H r region f (replace k c e) := by
  refine ⟨hv.cards,hv.clique,?_⟩
  intro x
  by_cases hx : f x=c
  · simpa [replace,hx] using hc x hx
  · simpa [replace,hx] using hv.region_mem x

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def arm_not_full (H : SimpleGraph V) (r : ℕ) (region : B ⊕ E → Finset V)
    (f : V → C) (k : C → B ⊕ E) (hv : Valid H r region f k)
    (hmin : ∀ (f' : V → C) (k' : C → B ⊕ E), Valid H r region f' k' → (owned k).card  ≤  (owned k').card)
    (b : B) (e : E) (D : ArmData H r region b e) :
    ∃ x∈D.arm, k (f x)≠Sum.inl b := by
  classical
  by_contra hn
  have hall : ∀ x∈D.arm, k (f x)=Sum.inl b := by simpa using hn
  let c := f D.tip
  have hkc : k c=Sum.inl b := hall D.tip D.tip_mem
  have hsub : fiber f c⊆insert D.center D.arm := by
    intro x hx
    have hfx : f x=c := mem_fiber.mp hx
    have hstar : x∈region (Sum.inl b) := by simpa [hfx,hkc] using hv.region_mem x
    have hadj : x=D.tip ∨ H.Adj D.tip x := by
      by_cases ht : x=D.tip
      · exact Or.inl ht
      · exact Or.inr (hv.clique D.tip x hfx.symm (Ne.symm ht))
    exact mem_insert.mpr (D.tip_local x hstar hadj)
  by_cases hcent : f D.center=c
  · have ha : ∃ a∈D.arm, f a≠c := by
      by_contra hh
      have hf : ∀ a∈D.arm, f a=c := by simpa using hh
      have hinc : insert D.center D.arm⊆fiber f c := by
        intro x hx
        rcases mem_insert.mp hx with rfl|hx
        · exact mem_fiber.mpr hcent
        · exact mem_fiber.mpr (hf x hx)
      have hsize := card_le_card hinc
      rw [card_insert_of_notMem D.center_not_mem,D.card_arm,hv.cards] at hsize
      omega
    obtain ⟨a,ham,han⟩ := ha
    have hac : a≠D.center := fun h => D.center_not_mem (h ▸ ham)
    let q := f a
    have hq : q≠c := han
    have hkq : k q=Sum.inl b := hall a ham
    let perm := Equiv.swap D.center a
    let f' : V → C := fun x => f (perm x)
    have hswapc : f' D.center=q := by simp [f',perm,q]
    have hswapa : f' a=c := by simp [f',perm,c,hcent]
    have hfix : ∀ x, x≠D.center → x≠a → f' x=f x := by
      intro x hx hy
      simp [f',perm,Equiv.swap_apply_of_ne_of_ne hx hy]
    have hnewsub : fiber f' c⊆D.arm := by
      intro x hx
      have hfx : f' x=c := mem_fiber.mp hx
      by_cases hxa : x=a
      · simpa [hxa] using ham
      have hxc : x≠D.center := by intro h; subst x; exact hq (hswapc.symm.trans hfx)
      have hh : x∈insert D.center D.arm := hsub (mem_fiber.mpr ((hfix x hxc hxa).symm.trans hfx))
      exact (mem_insert.mp hh).resolve_left hxc
    have hnewcard : (fiber f' c).card=D.arm.card := by
      rw [card_fiber_perm f perm c,hv.cards,D.card_arm]
    have hnewarm : fiber f' c=D.arm := eq_of_subset_of_card_le hnewsub hnewcard.ge
    have haP : ∀ x, f' x=c → x∈D.arm := by intro x hx; rw [← hnewarm]; exact mem_fiber.mpr hx
    have hold : ∀ x, f' x≠c → x≠D.center → f' x=f x := by
      intro x hx hxc
      apply hfix x hxc
      intro h; subst x; exact hx hswapa
    have hv' : Valid H r region f' (replace k c e) := by
      refine ⟨fun d => (card_fiber_perm f perm d).trans (hv.cards d),?_,?_⟩
      · intro x y hxy hne
        by_cases hxc : f' x=c
        · exact D.arm_clique (haP x hxc) (haP y (hxy.symm.trans hxc)) hne
        have hyc : f' y≠c := by simpa only [← hxy] using hxc
        by_cases hx0 : x=D.center
        · subst x
          have hy0 : y≠D.center := Ne.symm hne
          have hfy : f y=q := (hold y hyc hy0).symm.trans (hxy.symm.trans hswapc)
          have hys : y∈region (Sum.inl b) := by simpa [hfy,hkq] using hv.region_mem y
          exact D.center_adj y hys hy0
        by_cases hy0 : y=D.center
        · subst y
          have hfx : f x=q := (hold x hxc hx0).symm.trans (hxy.trans hswapc)
          have hxs : x∈region (Sum.inl b) := by simpa [hfx,hkq] using hv.region_mem x
          exact (D.center_adj x hxs hx0).symm
        apply hv.clique x y _ hne
        rw [← hold x hxc hx0,← hold y hyc hy0]
        exact hxy
      · intro x
        by_cases hxc : f' x=c
        · simpa [replace,hxc] using D.arm_edge (haP x hxc)
        by_cases hx0 : x=D.center
        · subst x; simpa [replace,hswapc,hq,hkq] using D.center_star
        · have hh := hv.region_mem x
          simpa [replace,hxc,← hold x hxc hx0] using hh
    have hlt := owned_replace_lt k c b e hkc
    have hle := hmin f' (replace k c e) hv'
    omega
  · have harmp : fiber f c⊆D.arm := by
      intro x hx
      rcases mem_insert.mp (hsub hx) with hxc|hxa
      · subst x; exact False.elim (hcent (mem_fiber.mp hx))
      · exact hxa
    have hv' := reclassify H r region f k hv c e (fun x hx => D.arm_edge (harmp (mem_fiber.mpr hx)))
    have hlt := owned_replace_lt k c b e hkc
    have hle := hmin f (replace k c e) hv'
    omega

end CliqueOwned


namespace CliqueCoreCharge
open scoped BigOperators

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def maxCount (p : Fin 3 → ℕ) : ℕ :=
  (if p 0=72 then 1 else 0)+(if p 1=72 then 1 else 0)+(if p 2=72 then 1 else 0)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def high (p : Fin 3 → ℕ) : ℕ := if p 0+p 1+p 2=145 then 1 else 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def charge (p : Fin 3 → ℕ) : ℕ :=
  if p 0+p 1+p 2=72 then 1+maxCount p else maxCount p-1

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def Good (p : Fin 3 → ℕ) : Prop :=
  p 0+p 1+p 2=145 ∧ ∃ s : Fin 3, p s=72 ∧ ∀ i : Fin 3, i≠s → p i ≤ 71

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def local_identity (p : Fin 3 → ℕ) (hb : ∀ i, p i ≤ 72)
    (hs : p 0+p 1+p 2=72 ∨ p 0+p 1+p 2=145)
    (hm : p 0+p 1+p 2=145 → ∃ i, p i=72) :
    2*high p+charge p=1+maxCount p := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  rcases hs with hs|hs
  · have hh : ¬p 0+p 1+p 2=145 := by omega
    simp only [charge,high,if_pos hs,if_neg hh]
    omega
  · have hh : ¬p 0+p 1+p 2=72 := by omega
    have hmax : p 0=72 ∨ p 1=72 ∨ p 2=72 := by
      obtain ⟨i,hi⟩ := hm hs
      fin_cases i <;> simp_all
    simp only [charge,high,if_pos hs,if_neg hh]
    unfold maxCount
    rcases hmax with h|h|h <;> simp only [if_pos h] <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def ports_identity (p : Fin 3 → ℕ)
    (hs : p 0+p 1+p 2=72 ∨ p 0+p 1+p 2=145) :
    p 0+p 1+p 2=72+73*high p := by
  rcases hs with hs|hs
  · have hh : ¬p 0+p 1+p 2=145 := by omega
    simp [high,hh,hs]
  · simp [high,hs]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def good_of_zero_charge (p : Fin 3 → ℕ) (hb : ∀ i, p i ≤ 72)
    (hs : p 0+p 1+p 2=72 ∨ p 0+p 1+p 2=145)
    (hmx : p 0+p 1+p 2=145 → ∃ i, p i=72)
    (hz : charge p=0) : Good p := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have hs' : p 0+p 1+p 2=145 := by
    rcases hs with hs|hs
    · simp only [charge,if_pos hs] at hz; omega
    · exact hs
  have hh : ¬p 0+p 1+p 2=72 := by omega
  have hmax : p 0=72 ∨ p 1=72 ∨ p 2=72 := by
    obtain ⟨i,hi⟩ := hmx hs'
    fin_cases i <;> simp_all
  have hm : maxCount p=1 := by
    simp only [charge,if_neg hh] at hz
    unfold maxCount at hz ⊢
    by_cases h0' : p 0=72 <;> by_cases h1' : p 1=72 <;> by_cases h2' : p 2=72 <;>
      simp only [if_pos,if_neg,h0',h1',h2',ite_true,ite_false] at hz ⊢ <;> omega
  obtain ⟨i,hi⟩ := hmx hs'
  refine ⟨hs',i,hi,?_⟩
  intro j hji
  have hj := hb j
  by_contra hn
  have hj' : p j=72 := by omega
  unfold maxCount at hm
  fin_cases i <;> fin_cases j <;> dsimp at * <;>
    simp_all only [ite_true,ite_false,if_pos,if_neg] <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def sharp_total (H S w Q s : ℕ) (hport : 2592+73*H=3833+73*(S+w))
    (hcharge : 2*H+Q=36+2*S+s) (hs : s ≤ w) : Q ≤ 2 := by omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def special_max (a b : ℕ) (ha : a ≤ 72) (hb : b ≤ 72)
    (he : a+b=70 ∨ a+b=143) :
    (if a=72 then 1 else 0)+(if b=72 then 1 else 0)  ≤ 
      (if a+b=143 then 1 else 0) := by
  split_ifs <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def ordinary_sum (a b : ℕ) (ha : a ≤ 72) (hb : b ≤ 72)
    (he : a+b=71 ∨ a+b=144) :
    a+b=71+73*(if a=72 then 1 else 0) ∧
    (if a=72 then 1 else 0)+(if b=72 then 1 else 0)=2*(if a=72 then 1 else 0) := by
  split_ifs <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def special_sum (a b : ℕ) (he : a+b=70 ∨ a+b=143) :
    a+b=70+73*(if a+b=143 then 1 else 0) := by
  split_ifs <;> omega

end CliqueCoreCharge


namespace CliquePathTools

variable {V A : Type*}

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def interval_walk (G : SimpleGraph V) {n : ℕ} (p : Fin (n+1) → V)
    (hstep : ∀ i : Fin n, G.Adj (p i.castSucc) (p i.succ))
    (a b : Fin (n+1)) (hab : a.val ≤ b.val) :
    ∃ w : G.Walk (p a) (p b), w.length=b.val-a.val := by
  have go : ∀ d : ℕ, ∀ a b : Fin (n+1), a.val ≤ b.val → b.val-a.val=d →
      ∃ w : G.Walk (p a) (p b), w.length=b.val-a.val := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a b hab hd
      by_cases heq : a=b
      · subst b; exact ⟨.nil,by simp⟩
      have hlt : a.val < b.val := by
        have hne : a.val≠b.val := by intro hh; exact heq (Fin.ext hh)
        omega
      have ha : a.val < n := by have hb := b.isLt; omega
      let i : Fin n := ⟨a.val,ha⟩
      let c : Fin (n+1) := i.succ
      have hc : c.val ≤ b.val := by dsimp [c,i]; omega
      have hdec : b.val-c.val < d := by dsimp [c,i]; omega
      obtain ⟨w,hw⟩ := ih (b.val-c.val) hdec c b hc rfl
      have hia : i.castSucc=a := Fin.ext rfl
      have hadj : G.Adj (p a) (p c) := by simpa only [hia] using hstep i
      refine ⟨.cons hadj w,?_⟩
      simp only [SimpleGraph.Walk.length_cons,hw]
      dsimp [c,i]
      omega
  exact go _ a b hab rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def reachable_lift (K : SimpleGraph A) (G : SimpleGraph V) (f : A → V)
    (hedge : ∀ a b, K.Adj a b → G.Reachable (f a) (f b))
    (a b : A) (hab : K.Reachable a b) : G.Reachable (f a) (f b) := by
  obtain ⟨p⟩ := hab
  induction p with
  | nil => exact .refl _
  | @cons a c b h q ih => exact (hedge a c h).trans ih

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def connected_via_core (K : SimpleGraph A) (G : SimpleGraph V) (f : A → V)
    (hK : K.Connected)
    (hedge : ∀ a b, K.Adj a b → G.Reachable (f a) (f b))
    (haccess : ∀ x : V, ∃ a : A, G.Reachable x (f a)) : G.Connected := by
  haveI : Nonempty A := hK.nonempty
  haveI : Nonempty V := Nonempty.map f inferInstance
  refine ⟨fun x y => ?_⟩
  obtain ⟨a,ha⟩ := haccess x
  obtain ⟨b,hb⟩ := haccess y
  exact ha.trans ((reachable_lift K G f hedge a b (hK a b)).trans hb.symm)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def connected_of_rank (K : SimpleGraph A) (P : A → Prop)
    (root : A) (hroot : P root) (rank : A → ℕ) (parent : A → A)
    (hparent : ∀ a, P a → a≠root →
      P (parent a) ∧ K.Adj a (parent a) ∧ rank (parent a) < rank a) :
    (K.induce {a | P a}).Connected := by
  let root' : {a // P a} := ⟨root,hroot⟩
  have go : ∀ n : ℕ, ∀ a : {a // P a}, rank a.val=n →
      (K.induce {a | P a}).Reachable a root' := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      by_cases har : a.val=root
      · have hh : a=root' := Subtype.ext har
        subst a; exact .refl _
      obtain ⟨hp,hAdj,hlt⟩ := hparent a.val a.property har
      have hreach : (K.induce {a | P a}).Reachable a ⟨parent a.val,hp⟩ :=
        SimpleGraph.Adj.reachable hAdj
      exact hreach.trans (ih (rank (parent a.val)) (by omega) ⟨parent a.val,hp⟩ rfl)
  haveI : Nonempty {a // P a} := ⟨root'⟩
  exact { preconnected := fun a b => (go _ a rfl).trans (go _ b rfl).symm, nonempty := ⟨root'⟩ }

end CliquePathTools

namespace CliqueSubdivision
variable {B E : Type*} [DecidableEq B] [DecidableEq E]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def point_injective (N : E → ℕ) (ends : E → Fin 2 → B) (e : E)
    (hne : ends e 0≠ends e 1) : Function.Injective (point N ends e) := by
  unfold point
  apply Fin.cons_injective_of_injective
  · rintro ⟨j,hj⟩
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last] at hj
      exact hne (Sum.inl.inj hj).symm
    | cast i =>
      rw [Fin.snoc_castSucc] at hj
      cases hj
  · apply Fin.snoc_injective_of_injective
    · intro i j hh
      have hh' := Sum.inr.inj hh
      exact eq_of_heq ((Sigma.mk.inj_iff.mp hh').2)
    · rintro ⟨i,hi⟩; cases hi

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def point_adj (N : E → ℕ) (ends : E → Fin 2 → B) (e : E)
    (hne : ends e 0≠ends e 1) (i : Fin (N e+1)) :
    (graph N ends).Adj (point N ends e i.castSucc) (point N ends e i.succ) := by
  refine ⟨?_,Or.inl ⟨e,i,rfl,rfl⟩⟩
  intro hh
  have hi := congrArg Fin.val (point_injective N ends e hne hh)
  simp only [Fin.val_castSucc,Fin.val_succ] at hi
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def same_edge_walk (N : E → ℕ) (ends : E → Fin 2 → B) (e : E)
    (hne : ends e 0≠ends e 1) (a b : Fin (N e+2)) :
    ∃ p : (graph N ends).Walk (point N ends e a) (point N ends e b),
      p.length=gap a.val b.val := by
  by_cases hab : a.val ≤ b.val
  · obtain ⟨p,hp⟩ := CliquePathTools.interval_walk (graph N ends) (point N ends e)
      (point_adj N ends e hne) a b hab
    exact ⟨p,by rw [hp]; unfold gap; omega⟩
  · obtain ⟨p,hp⟩ := CliquePathTools.interval_walk (graph N ends) (point N ends e)
      (point_adj N ends e hne) b a (by omega)
    refine ⟨p.reverse,?_⟩
    rw [SimpleGraph.Walk.length_reverse,hp]
    unfold gap
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def point_ne_center (N : E → ℕ) (ends : E → Fin 2 → B) (e : E) (b : B)
    (h0 : ends e 0≠b) (h1 : ends e 1≠b) (i : Fin (N e+2)) :
    point N ends e i≠Sum.inl b := by
  refine Fin.cases ?_ (fun j => ?_) i
  · intro hh; exact h0 (Sum.inl.inj (by simpa only [point_zero] using hh))
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · intro hh
      rw [point,Fin.cons_succ,Fin.snoc_last] at hh
      exact h1 (Sum.inl.inj hh)
    · intro hh; rw [point_inner] at hh; cases hh

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def point_ne_other_inner (N : E → ℕ) (ends : E → Fin 2 → B) (e f : E)
    (hef : e≠f) (j : Fin (N f)) (i : Fin (N e+2)) :
    point N ends e i≠Sum.inr ⟨f,j⟩ := by
  refine Fin.cases ?_ (fun t => ?_) i
  · intro hh; rw [point_zero] at hh; cases hh
  · refine Fin.lastCases ?_ (fun k => ?_) t
    · intro hh; rw [point,Fin.cons_succ,Fin.snoc_last] at hh; cases hh
    · rw [point_inner]
      intro hh
      exact hef (congrArg Sigma.fst (Sum.inr.inj hh))

end CliqueSubdivision


namespace CliqueOwned
open scoped BigOperators
open Finset
variable {V B E C : Type*} [Fintype V] [Fintype C]
  [DecidableEq V] [DecidableEq B] [DecidableEq E] [DecidableEq C]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def ownerVertices (f : V → C) (k : C → B ⊕ E) (b : B) : Finset V :=
  univ.filter (fun x => k (f x)=Sum.inl b)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def ownerLabels (k : C → B ⊕ E) (b : B) : Finset C :=
  univ.filter (fun c => k c=Sum.inl b)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def owner_card (H : SimpleGraph V) (r : ℕ) (region : B ⊕ E → Finset V)
    (f : V → C) (k : C → B ⊕ E) (hv : Valid H r region f k) (b : B) :
    (ownerVertices f k b).card=r*(ownerLabels k b).card := by
  have hh := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset V) (ownerLabels k b) f
  change (∑ c∈ownerLabels k b, (fiber f c).card)=_ at hh
  simp_rw [hv.cards] at hh
  simpa [ownerVertices,ownerLabels,Nat.mul_comm] using hh.symm

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def normalized_arm_bound (H : SimpleGraph V) (r : ℕ) (region : B ⊕ E → Finset V)
    (f : V → C) (k : C → B ⊕ E) (hv : Valid H r region f k)
    (hmin : ∀ (f' : V → C) (k' : C → B ⊕ E), Valid H r region f' k' →
      (owned k).card ≤ (owned k').card)
    (b : B) (e : E) (D : ArmData H r region b e) :
    (D.arm.filter (fun x => k (f x)=Sum.inl b)).card < r := by
  obtain ⟨x,hx,hn⟩ := arm_not_full H r region f k hv hmin b e D
  have hle := Finset.card_filter_le D.arm (fun x => k (f x)=Sum.inl b)
  have hne : (D.arm.filter (fun x => k (f x)=Sum.inl b)).card≠D.arm.card := by
    intro hh
    exact hn ((Finset.card_filter_eq_iff.mp hh) x hx)
  rw [D.card_arm] at hle hne
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def owner_star_card (H : SimpleGraph V) (r : ℕ) (region : B ⊕ E → Finset V)
    (f : V → C) (k : C → B ⊕ E) (hv : Valid H r region f k)
    (b : B) (center : V) (arm : Fin 3 → Finset V)
    (hcenter : ∀ a : B ⊕ E, center∈region a → a=Sum.inl b)
    (hstar : ∀ x, x∈region (Sum.inl b) ↔
      x=center ∨ x∈arm 0 ∨ x∈arm 1 ∨ x∈arm 2)
    (hnot : ∀ s, center∉arm s)
    (hdis : ∀ s t : Fin 3, s≠t → Disjoint (arm s) (arm t)) :
    (ownerVertices f k b).card=1+
      (arm 0∩ownerVertices f k b).card+
      (arm 1∩ownerVertices f k b).card+
      (arm 2∩ownerVertices f k b).card := by
  classical
  let U := ownerVertices f k b
  let T : Fin 3 → Finset V := fun s => arm s∩U
  have hc : center∈U := by
    simp only [U,ownerVertices,mem_filter,mem_univ,true_and]
    exact hcenter _ (hv.region_mem center)
  have hrepr : U=insert center ((T 0∪T 1)∪T 2) := by
    ext x
    constructor
    · intro hx
      have ho : k (f x)=Sum.inl b := by simpa [U,ownerVertices] using hx
      have hxstar : x∈region (Sum.inl b) := by simpa only [ho] using hv.region_mem x
      rcases (hstar x).mp hxstar with h|h|h|h
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_inter.mpr ⟨h,hx⟩))))))
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_inter.mpr ⟨h,hx⟩))))))
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr (mem_inter.mpr ⟨h,hx⟩))))
    · intro hx
      rcases mem_insert.mp hx with rfl|hx
      · exact hc
      · rcases mem_union.mp hx with hx|hx
        · rcases mem_union.mp hx with hx|hx <;> exact (mem_inter.mp hx).2
        · exact (mem_inter.mp hx).2
  have hnotT : ∀ s, center∉T s := by intro s hs; exact hnot s (mem_inter.mp hs).1
  have hdisT : ∀ s t : Fin 3, s≠t → Disjoint (T s) (T t) := by
    intro s t hst
    exact (hdis s t hst).mono inter_subset_left inter_subset_left
  have h01 : Disjoint (T 0) (T 1) := hdisT 0 1 (by decide)
  have h012 : Disjoint (T 0∪T 1) (T 2) :=
    disjoint_union_left.mpr ⟨hdisT 0 2 (by decide),hdisT 1 2 (by decide)⟩
  have hnc : center∉((T 0∪T 1)∪T 2) := by simp [hnotT]
  change U.card=1+(T 0).card+(T 1).card+(T 2).card
  rw [hrepr,card_insert_of_notMem hnc,card_union_of_disjoint h012,card_union_of_disjoint h01]
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def large_depth {r : ℕ} (S : Finset (Fin r)) (hne : S.Nonempty) :
    ∃ i∈S, S.card ≤ i.val+1 := by
  let i := S.max' hne
  have hi : i∈S := Finset.max'_mem _ _
  have hsub : S.image Fin.val ⊆ Finset.range (i.val+1) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    have hle : k ≤ i := Finset.le_max' S k hk
    exact Finset.mem_range.mpr (by omega)
  have hh := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective S Fin.val_injective,Finset.card_range] at hh
  exact ⟨i,hi,hh⟩

end CliqueOwned


namespace CliqueCoreData
open scoped BigOperators

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def edgePorts : Fin 54 → (Fin 36 × Fin 3) × (Fin 36 × Fin 3) :=
  ![((0,1),(5,0)), ((1,1),(2,0)), ((1,2),(6,0)), ((2,1),(3,0)), ((2,2),(7,0)), ((3,1),(8,0)), ((4,0),(6,1)), ((4,1),(7,1)), ((5,1),(7,2)), ((5,2),(8,1)), ((6,2),(8,2)), ((9,0),(10,0)), ((9,1),(14,0)), ((10,1),(11,0)), ((10,2),(15,0)), ((11,1),(12,0)), ((11,2),(16,0)), ((12,1),(17,0)), ((13,0),(15,1)), ((13,1),(16,1)), ((14,1),(16,2)), ((14,2),(17,1)), ((15,2),(17,2)), ((18,0),(19,0)), ((18,1),(23,0)), ((19,1),(20,0)), ((19,2),(24,0)), ((20,1),(21,0)), ((20,2),(25,0)), ((21,1),(26,0)), ((22,0),(24,1)), ((22,1),(25,1)), ((23,1),(25,2)), ((23,2),(26,1)), ((24,2),(26,2)), ((27,0),(28,0)), ((27,1),(32,0)), ((28,1),(29,0)), ((28,2),(33,0)), ((29,1),(30,0)), ((29,2),(34,0)), ((30,1),(35,0)), ((31,0),(33,1)), ((31,1),(34,1)), ((32,1),(34,2)), ((32,2),(35,1)), ((33,2),(35,2)), ((0,2),(9,2)), ((3,2),(18,2)), ((4,2),(27,2)), ((12,2),(21,2)), ((13,2),(30,2)), ((22,2),(31,2)), ((0,0),(1,0))]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def inc (q : Fin 54 × Fin 2) : Fin 36 × Fin 3 :=
  if q.2=0 then (edgePorts q.1).1 else (edgePorts q.1).2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def portEdge : Fin 36 → Fin 3 → Fin 54 × Fin 2 :=
  ![![(53,0), (0,0), (47,0)], ![(53,1), (1,0), (2,0)], ![(1,1), (3,0), (4,0)], ![(3,1), (5,0), (48,0)], ![(6,0), (7,0), (49,0)], ![(0,1), (8,0), (9,0)], ![(2,1), (6,1), (10,0)], ![(4,1), (7,1), (8,1)], ![(5,1), (9,1), (10,1)], ![(11,0), (12,0), (47,1)], ![(11,1), (13,0), (14,0)], ![(13,1), (15,0), (16,0)], ![(15,1), (17,0), (50,0)], ![(18,0), (19,0), (51,0)], ![(12,1), (20,0), (21,0)], ![(14,1), (18,1), (22,0)], ![(16,1), (19,1), (20,1)], ![(17,1), (21,1), (22,1)], ![(23,0), (24,0), (48,1)], ![(23,1), (25,0), (26,0)], ![(25,1), (27,0), (28,0)], ![(27,1), (29,0), (50,1)], ![(30,0), (31,0), (52,0)], ![(24,1), (32,0), (33,0)], ![(26,1), (30,1), (34,0)], ![(28,1), (31,1), (32,1)], ![(29,1), (33,1), (34,1)], ![(35,0), (36,0), (49,1)], ![(35,1), (37,0), (38,0)], ![(37,1), (39,0), (40,0)], ![(39,1), (41,0), (51,1)], ![(42,0), (43,0), (52,1)], ![(36,1), (44,0), (45,0)], ![(38,1), (42,1), (46,0)], ![(40,1), (43,1), (44,1)], ![(41,1), (45,1), (46,1)]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def inc_portEdge : ∀ b s, inc (portEdge b s)=(b,s) := by
  intro b
  fin_cases b <;> decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def portEdge_inc : ∀ q : Fin 54 × Fin 2, portEdge (inc q).1 (inc q).2=q := by
  rintro ⟨e,t⟩
  fin_cases e <;> fin_cases t <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def incEquiv : (Fin 54 × Fin 2) ≃ (Fin 36 × Fin 3) where
  toFun := inc
  invFun := fun q => portEdge q.1 q.2
  left_inv := portEdge_inc
  right_inv := fun q => inc_portEdge q.1 q.2

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def inc_bijective : Function.Bijective inc := incEquiv.bijective

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def portEdge_edge_injective : ∀ b s t, (portEdge b s).1=(portEdge b t).1 → s=t := by
  intro b
  fin_cases b <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def ends (e : Fin 54) (s : Fin 2) : Fin 36 := (inc (e,s)).1

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def neighbors : Fin 36 → Fin 3 → Fin 36 :=
  ![![1, 5, 9], ![0, 2, 6], ![1, 3, 7], ![2, 8, 18], ![6, 7, 27], ![0, 7, 8], ![1, 4, 8], ![2, 4, 5], ![3, 5, 6], ![10, 14, 0], ![9, 11, 15], ![10, 12, 16], ![11, 17, 21], ![15, 16, 30], ![9, 16, 17], ![10, 13, 17], ![11, 13, 14], ![12, 14, 15], ![19, 23, 3], ![18, 20, 24], ![19, 21, 25], ![20, 26, 12], ![24, 25, 31], ![18, 25, 26], ![19, 22, 26], ![20, 22, 23], ![21, 23, 24], ![28, 32, 4], ![27, 29, 33], ![28, 30, 34], ![29, 35, 13], ![33, 34, 22], ![27, 34, 35], ![28, 31, 35], ![29, 31, 32], ![30, 32, 33]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def K : SimpleGraph (Fin 36) := SimpleGraph.fromRel (fun a c => ∃ s, neighbors a s=c)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def neighbors_nonloop : ∀ a s, neighbors a s≠a := by
  intro a
  fin_cases a <;> decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def neighbors_symm : ∀ a s, ∃ t, neighbors (neighbors a s) t=a := by
  intro a
  fin_cases a <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def K_adj (a c : Fin 36) : K.Adj a c ↔ ∃ s, neighbors a s=c := by
  constructor
  · rintro ⟨hne,⟨s,hs⟩|⟨s,hs⟩⟩
    · exact ⟨s,hs⟩
    · obtain ⟨t,ht⟩ := neighbors_symm c s
      exact ⟨t,by simpa only [hs] using ht⟩
  · rintro ⟨s,rfl⟩
    exact ⟨Ne.symm (neighbors_nonloop a s),Or.inl ⟨s,rfl⟩⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def edges_adj_cert : ∀ e, ∃ s, neighbors (ends e 0) s=ends e 1 := by
  intro e
  fin_cases e <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def edges_adj (e : Fin 54) : K.Adj (ends e 0) (ends e 1) := (K_adj _ _).mpr (edges_adj_cert e)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def triangle_cert : ∀ a i j k, neighbors (neighbors a i) k≠neighbors a j := by
  intro a
  fin_cases a <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def triangle_free (a c d : Fin 36) (hac : K.Adj a c) (hcd : K.Adj c d) (hda : K.Adj d a) : False := by
  obtain ⟨i,rfl⟩ := (K_adj a c).mp hac
  obtain ⟨j,rfl⟩ := (K_adj a d).mp hda.symm
  obtain ⟨k,hk⟩ := (K_adj _ _).mp hcd
  exact triangle_cert a i j k hk

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def oriented_cert : ∀ e, (ends e 0).val < (ends e 1).val := by
  intro e
  fin_cases e <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def edgeIndex : Fin 36 → Fin 36 → Fin 54 :=
  ![![0, 53, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 49, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17, 0, 0, 0, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 19, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 51, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 27, 0, 0, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 30, 31, 0, 0, 0, 0, 0, 52, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 33, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 0, 36, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 0, 38, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39, 0, 0, 0, 40, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, 43, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44, 45], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def edgeIndex_ends : ∀ e, edgeIndex (ends e 0) (ends e 1)=e := by
  intro e
  fin_cases e <;> decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def edgePair_injective : Function.Injective (fun e => (ends e 0,ends e 1)) := by
  intro e f hh
  exact (edgeIndex_ends e).symm.trans
    ((congrArg (fun q : Fin 36 × Fin 36 => edgeIndex q.1 q.2) hh).trans (edgeIndex_ends f))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def ends_unique_cert (e f : Fin 54) (s t u v : Fin 2)
    (h1 : ends e s=ends f u) (h2 : ends e t=ends f v) (hne : ends e s≠ends e t) : e=f := by
  have he := oriented_cert e
  have hf := oriented_cert f
  fin_cases s <;> fin_cases t <;> fin_cases u <;> fin_cases v <;> dsimp only [Fin.reduceFinMk] at *
  all_goals first
    | exact False.elim (hne rfl)
    | exact edgePair_injective (Prod.ext h1 h2)
    | exact edgePair_injective (Prod.ext h2 h1)
    | have hv1 := congrArg Fin.val h1
      have hv2 := congrArg Fin.val h2
      omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def pole (q : Fin 4) (v : Fin 9) : Fin 36 := ⟨9*q.val+v.val,by omega⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def otherPole (q : Fin 3) (v : Fin 9) : Fin 36 := pole q.succ v

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def otherPole_disjoint (q t : Fin 3) (u v : Fin 9) (hh : otherPole q u=otherPole t v) : q=t := by
  have heq := congrArg Fin.val hh
  have hu := u.isLt; have hv := v.isLt
  apply Fin.ext
  dsimp [otherPole,pole] at heq
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def sum_ports (p : Fin 36 → Fin 3 → ℕ) :
    (∑ a, (p a 0+p a 1+p a 2)) =
      ∑ e, (p (edgePorts e).1.1 (edgePorts e).1.2+p (edgePorts e).2.1 (edgePorts e).2.2) := by
  have hh := incEquiv.sum_comp (fun q : Fin 36 × Fin 3 => p q.1 q.2)
  change (∑ q : Fin 54 × Fin 2, p (inc q).1 (inc q).2)=
    (∑ q : Fin 36 × Fin 3, p q.1 q.2) at hh
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_three] at hh
  change (∑ e, (p (edgePorts e).1.1 (edgePorts e).1.2+
    p (edgePorts e).2.1 (edgePorts e).2.2))=(∑ a, (p a 0+p a 1+p a 2)) at hh
  exact hh.symm

end CliqueCoreData


namespace CliquePortObstruction
open scoped BigOperators
open CliqueCoreData CliqueCoreCharge

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def leftPort (p : Fin 36 → Fin 3 → ℕ) (e : Fin 54) : ℕ :=
  p (edgePorts e).1.1 (edgePorts e).1.2
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def rightPort (p : Fin 36 → Fin 3 → ℕ) (e : Fin 54) : ℕ :=
  p (edgePorts e).2.1 (edgePorts e).2.2
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def marked (a : ℕ) : ℕ := if a=72 then 1 else 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
structure Model (p : Fin 36 → Fin 3 → ℕ) : Prop where
  bound : ∀ v i, p v i ≤ 72
  sums : ∀ v, p v 0+p v 1+p v 2=72 ∨ p v 0+p v 1+p v 2=145
  high_max : ∀ v, p v 0+p v 1+p v 2=145 → ∃ i, p v i=72
  ordinary : ∀ e : Fin 53, leftPort p e.castSucc+rightPort p e.castSucc=71 ∨
    leftPort p e.castSucc+rightPort p e.castSucc=144
  special : leftPort p (Fin.last 53)+rightPort p (Fin.last 53)=70 ∨
    leftPort p (Fin.last 53)+rightPort p (Fin.last 53)=143

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def total_charge (p : Fin 36 → Fin 3 → ℕ) (hp : Model p) :
    (∑ v, charge (p v)) ≤ 2 := by
  let H := ∑ v, high (p v)
  let Q := ∑ v, charge (p v)
  let S := ∑ e : Fin 53, marked (leftPort p e.castSucc)
  let w := if leftPort p (Fin.last 53)+rightPort p (Fin.last 53)=143 then 1 else 0
  let s := marked (leftPort p (Fin.last 53))+marked (rightPort p (Fin.last 53))
  have hvisum : (∑ v, (p v 0+p v 1+p v 2))=2592+73*H := by
    calc
      _ = ∑ v, (72+73*high (p v)) := Finset.sum_congr rfl (fun v _ => ports_identity (p v) (hp.sums v))
      _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,smul_eq_mul]; omega
  have hordinary : ∀ e : Fin 53,
      leftPort p e.castSucc+rightPort p e.castSucc=71+73*marked (leftPort p e.castSucc) := by
    intro e
    exact (ordinary_sum _ _ (hp.bound _ _) (hp.bound _ _) (hp.ordinary e)).1
  have hedsum : (∑ e, (leftPort p e+rightPort p e))=3833+73*(S+w) := by
    rw [Fin.sum_univ_castSucc]
    have hh := special_sum _ _ hp.special
    have hsum : (∑ e : Fin 53, (leftPort p e.castSucc+rightPort p e.castSucc))=3763+73*S := by
      calc
        _ = ∑ e : Fin 53, (71+73*marked (leftPort p e.castSucc)) :=
          Finset.sum_congr rfl (fun e _ => hordinary e)
        _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
            Finset.card_univ,Fintype.card_fin,smul_eq_mul]; omega
    change _+_ = _
    change _=70+73*w at hh
    omega
  have hport : 2592+73*H=3833+73*(S+w) := by
    have hh := sum_ports p
    change (∑ v, (p v 0+p v 1+p v 2))=(∑ e, (leftPort p e+rightPort p e)) at hh
    omega
  have hmarked : (∑ v, maxCount (p v))=2*S+s := by
    have hh := sum_ports (fun v i => marked (p v i))
    change (∑ v, maxCount (p v))=
      ∑ e, (marked (leftPort p e)+marked (rightPort p e)) at hh
    rw [hh,Fin.sum_univ_castSucc]
    have heq : ∀ e : Fin 53,
        marked (leftPort p e.castSucc)+marked (rightPort p e.castSucc)=2*marked (leftPort p e.castSucc) := by
      intro e
      exact (ordinary_sum _ _ (hp.bound _ _) (hp.bound _ _) (hp.ordinary e)).2
    have hsum : (∑ e : Fin 53, (marked (leftPort p e.castSucc)+marked (rightPort p e.castSucc)))=2*S := by
      simp_rw [heq]
      exact (Finset.mul_sum _ _ _).symm
    change _+_=2*S+s
    rw [hsum]
  have hlocal : (∑ v, (2*high (p v)+charge (p v)))=∑ v, (1+maxCount (p v)) :=
    Finset.sum_congr rfl (fun v _ => local_identity (p v) (hp.bound v) (hp.sums v) (hp.high_max v))
  have hcharge : 2*H+Q=36+2*S+s := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hlocal
    omega
  have hs : s ≤ w := special_max _ _ (hp.bound _ _) (hp.bound _ _) hp.special
  exact sharp_total H S w Q s hport hcharge hs

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def no_model_of_poles (p : Fin 36 → Fin 3 → ℕ) (hp : Model p)
    (hpoles : ∀ q : Fin 3, ¬∀ v : Fin 9, Good (p (otherPole q v))) : False := by
  classical
  have hpositive : ∀ q : Fin 3, ∃ v : Fin 9, 0 < charge (p (otherPole q v)) := by
    intro q
    by_contra hh
    apply hpoles q
    intro v
    have hz : charge (p (otherPole q v))=0 := by
      by_contra hn
      exact hh ⟨v,by omega⟩
    exact good_of_zero_charge _ (hp.bound _) (hp.sums _) (hp.high_max _) hz
  obtain ⟨v0,h0⟩ := hpositive 0
  obtain ⟨v1,h1⟩ := hpositive 1
  obtain ⟨v2,h2⟩ := hpositive 2
  let a := otherPole 0 v0
  let b := otherPole 1 v1
  let c := otherPole 2 v2
  have hab : a≠b := by
    intro hh
    have heq := otherPole_disjoint 0 1 v0 v1 hh
    cases heq
  have hac : a≠c := by
    intro hh
    have heq := otherPole_disjoint 0 2 v0 v2 hh
    cases heq
  have hbc : b≠c := by
    intro hh
    have heq := otherPole_disjoint 1 2 v1 v2 hh
    cases heq
  have hsum : charge (p a)+charge (p b)+charge (p c) ≤ ∑ v, charge (p v) := by
    calc
      _ = ∑ v∈({a,b,c} : Finset (Fin 36)), charge (p v) := by simp [hab,hac,hbc,Nat.add_assoc]
      _  ≤  _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have htotal := total_charge p hp
  change 0 < charge (p a) at h0
  change 0 < charge (p b) at h1
  change 0 < charge (p c) at h2
  omega

end CliquePortObstruction



/- Own finite certificate for the Petersen-minus-vertex pole. This is an
   ingredient of a whole-root counterexample candidate, not a root proof. -/
namespace CliquePoleCertificate

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def localEdges : Fin 12 → (Fin 9 × Fin 3) × (Fin 9 × Fin 3) :=
  ![((0, 0), (1, 0)), ((0, 1), (5, 0)), ((1, 1), (2, 0)), ((1, 2), (6, 0)), ((2, 1), (3, 0)), ((2, 2), (7, 0)), ((3, 1), (8, 0)), ((4, 0), (6, 1)), ((4, 1), (7, 1)), ((5, 1), (7, 2)), ((5, 2), (8, 1)), ((6, 2), (8, 2))]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def patterns : Fin 8 → Fin 9 → Fin 3 :=
  ![![2, 1, 0, 1, 0, 1, 1, 2, 0], ![2, 2, 1, 0, 1, 2, 0, 1, 1], ![0, 0, 2, 2, 0, 2, 1, 0, 1], ![1, 1, 0, 2, 1, 0, 2, 1, 2], ![1, 2, 2, 1, 2, 0, 0, 0, 0], ![0, 0, 1, 0, 2, 1, 2, 2, 2], ![2, 2, 2, 2, 2, 2, 0, 0, 1], ![2, 1, 0, 2, 2, 1, 2, 2, 2]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def Matching (f : Fin 9 → Fin 3) : Prop :=
  ∀ e : Fin 12, (f (localEdges e).1.1=(localEdges e).1.2) ↔
    (f (localEdges e).2.1=(localEdges e).2.2)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
instance (f : Fin 9 → Fin 3) : Decidable (Matching f) := by unfold Matching; infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def three (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have hi := i.isLt
  have h : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases h with h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def matching_patterns (f : Fin 9 → Fin 3) (hm : Matching f) : ∃ k : Fin 8, f=patterns k := by
  have e0 : (f 0=0 ↔ f 1=0) := hm 0
  have e1 : (f 0=1 ↔ f 5=0) := hm 1
  have e2 : (f 1=1 ↔ f 2=0) := hm 2
  have e3 : (f 1=2 ↔ f 6=0) := hm 3
  have e4 : (f 2=1 ↔ f 3=0) := hm 4
  have e5 : (f 2=2 ↔ f 7=0) := hm 5
  have e6 : (f 3=1 ↔ f 8=0) := hm 6
  have e7 : (f 4=0 ↔ f 6=1) := hm 7
  have e8 : (f 4=1 ↔ f 7=1) := hm 8
  have e9 : (f 5=1 ↔ f 7=2) := hm 9
  have e10 : (f 5=2 ↔ f 8=1) := hm 10
  have e11 : (f 6=2 ↔ f 8=2) := hm 11
  rcases three (f 0) with h0|h0|h0
  ·
    have h1 : f 1=0 := e0.mp h0
    rcases three (f 2) with h2|h2|h2
    ·
      exact False.elim ((by decide : (0 : Fin 3)≠1) (h1.symm.trans (e2.mpr h2)))
    ·
      have h3 : f 3=0 := e4.mp h2
      rcases three (f 5) with h5|h5|h5
      ·
        exact False.elim ((by decide : (0 : Fin 3)≠1) (h0.symm.trans (e1.mpr h5)))
      ·
        have h7 : f 7=2 := e9.mp h5
        rcases three (f 8) with h8|h8|h8
        ·
          exact False.elim ((by decide : (0 : Fin 3)≠1) (h3.symm.trans (e6.mpr h8)))
        ·
          exact False.elim ((by decide : (1 : Fin 3)≠2) (h5.symm.trans (e10.mpr h8)))
        ·
          have h6 : f 6=2 := e11.mpr h8
          rcases three (f 4) with h4|h4|h4
          ·
            exact False.elim ((by decide : (2 : Fin 3)≠1) (h6.symm.trans (e7.mp h4)))
          ·
            exact False.elim ((by decide : (2 : Fin 3)≠1) (h7.symm.trans (e8.mp h4)))
          ·
            refine ⟨5,?_⟩
            funext v
            fin_cases v
            · change f 0=0; exact h0
            · change f 1=0; exact h1
            · change f 2=1; exact h2
            · change f 3=0; exact h3
            · change f 4=2; exact h4
            · change f 5=1; exact h5
            · change f 6=2; exact h6
            · change f 7=2; exact h7
            · change f 8=2; exact h8
      ·
        have h8 : f 8=1 := e10.mp h5
        rcases three (f 6) with h6|h6|h6
        ·
          exact False.elim ((by decide : (0 : Fin 3)≠2) (h1.symm.trans (e3.mpr h6)))
        ·
          have h4 : f 4=0 := e7.mpr h6
          rcases three (f 7) with h7|h7|h7
          ·
            exact False.elim ((by decide : (1 : Fin 3)≠2) (h2.symm.trans (e5.mpr h7)))
          ·
            exact False.elim ((by decide : (0 : Fin 3)≠1) (h4.symm.trans (e8.mpr h7)))
          ·
            exact False.elim ((by decide : (2 : Fin 3)≠1) (h5.symm.trans (e9.mpr h7)))
        ·
          exact False.elim ((by decide : (1 : Fin 3)≠2) (h8.symm.trans (e11.mp h6)))
    ·
      have h7 : f 7=0 := e5.mp h2
      rcases three (f 5) with h5|h5|h5
      ·
        exact False.elim ((by decide : (0 : Fin 3)≠1) (h0.symm.trans (e1.mpr h5)))
      ·
        exact False.elim ((by decide : (0 : Fin 3)≠2) (h7.symm.trans (e9.mp h5)))
      ·
        have h8 : f 8=1 := e10.mp h5
        rcases three (f 3) with h3|h3|h3
        ·
          exact False.elim ((by decide : (2 : Fin 3)≠1) (h2.symm.trans (e4.mpr h3)))
        ·
          exact False.elim ((by decide : (1 : Fin 3)≠0) (h8.symm.trans (e6.mp h3)))
        ·
          rcases three (f 6) with h6|h6|h6
          ·
            exact False.elim ((by decide : (0 : Fin 3)≠2) (h1.symm.trans (e3.mpr h6)))
          ·
            have h4 : f 4=0 := e7.mpr h6
            refine ⟨2,?_⟩
            funext v
            fin_cases v
            · change f 0=0; exact h0
            · change f 1=0; exact h1
            · change f 2=2; exact h2
            · change f 3=2; exact h3
            · change f 4=0; exact h4
            · change f 5=2; exact h5
            · change f 6=1; exact h6
            · change f 7=0; exact h7
            · change f 8=1; exact h8
          ·
            exact False.elim ((by decide : (1 : Fin 3)≠2) (h8.symm.trans (e11.mp h6)))
  ·
    have h5 : f 5=0 := e1.mp h0
    rcases three (f 1) with h1|h1|h1
    ·
      exact False.elim ((by decide : (1 : Fin 3)≠0) (h0.symm.trans (e0.mpr h1)))
    ·
      have h2 : f 2=0 := e2.mp h1
      rcases three (f 7) with h7|h7|h7
      ·
        exact False.elim ((by decide : (0 : Fin 3)≠2) (h2.symm.trans (e5.mpr h7)))
      ·
        have h4 : f 4=1 := e8.mpr h7
        rcases three (f 6) with h6|h6|h6
        ·
          exact False.elim ((by decide : (1 : Fin 3)≠2) (h1.symm.trans (e3.mpr h6)))
        ·
          exact False.elim ((by decide : (1 : Fin 3)≠0) (h4.symm.trans (e7.mpr h6)))
        ·
          have h8 : f 8=2 := e11.mp h6
          rcases three (f 3) with h3|h3|h3
          ·
            exact False.elim ((by decide : (0 : Fin 3)≠1) (h2.symm.trans (e4.mpr h3)))
          ·
            exact False.elim ((by decide : (2 : Fin 3)≠0) (h8.symm.trans (e6.mp h3)))
          ·
            refine ⟨3,?_⟩
            funext v
            fin_cases v
            · change f 0=1; exact h0
            · change f 1=1; exact h1
            · change f 2=0; exact h2
            · change f 3=2; exact h3
            · change f 4=1; exact h4
            · change f 5=0; exact h5
            · change f 6=2; exact h6
            · change f 7=1; exact h7
            · change f 8=2; exact h8
      ·
        exact False.elim ((by decide : (0 : Fin 3)≠1) (h5.symm.trans (e9.mpr h7)))
    ·
      have h6 : f 6=0 := e3.mp h1
      rcases three (f 8) with h8|h8|h8
      ·
        have h3 : f 3=1 := e6.mpr h8
        rcases three (f 2) with h2|h2|h2
        ·
          exact False.elim ((by decide : (2 : Fin 3)≠1) (h1.symm.trans (e2.mpr h2)))
        ·
          exact False.elim ((by decide : (1 : Fin 3)≠0) (h3.symm.trans (e4.mp h2)))
        ·
          have h7 : f 7=0 := e5.mp h2
          rcases three (f 4) with h4|h4|h4
          ·
            exact False.elim ((by decide : (0 : Fin 3)≠1) (h6.symm.trans (e7.mp h4)))
          ·
            exact False.elim ((by decide : (0 : Fin 3)≠1) (h7.symm.trans (e8.mp h4)))
          ·
            refine ⟨4,?_⟩
            funext v
            fin_cases v
            · change f 0=1; exact h0
            · change f 1=2; exact h1
            · change f 2=2; exact h2
            · change f 3=1; exact h3
            · change f 4=2; exact h4
            · change f 5=0; exact h5
            · change f 6=0; exact h6
            · change f 7=0; exact h7
            · change f 8=0; exact h8
      ·
        exact False.elim ((by decide : (0 : Fin 3)≠2) (h5.symm.trans (e10.mpr h8)))
      ·
        exact False.elim ((by decide : (0 : Fin 3)≠2) (h6.symm.trans (e11.mpr h8)))
  ·
    rcases three (f 1) with h1|h1|h1
    ·
      exact False.elim ((by decide : (2 : Fin 3)≠0) (h0.symm.trans (e0.mpr h1)))
    ·
      have h2 : f 2=0 := e2.mp h1
      rcases three (f 3) with h3|h3|h3
      ·
        exact False.elim ((by decide : (0 : Fin 3)≠1) (h2.symm.trans (e4.mpr h3)))
      ·
        have h8 : f 8=0 := e6.mp h3
        rcases three (f 5) with h5|h5|h5
        ·
          exact False.elim ((by decide : (2 : Fin 3)≠1) (h0.symm.trans (e1.mpr h5)))
        ·
          have h7 : f 7=2 := e9.mp h5
          rcases three (f 6) with h6|h6|h6
          ·
            exact False.elim ((by decide : (1 : Fin 3)≠2) (h1.symm.trans (e3.mpr h6)))
          ·
            have h4 : f 4=0 := e7.mpr h6
            refine ⟨0,?_⟩
            funext v
            fin_cases v
            · change f 0=2; exact h0
            · change f 1=1; exact h1
            · change f 2=0; exact h2
            · change f 3=1; exact h3
            · change f 4=0; exact h4
            · change f 5=1; exact h5
            · change f 6=1; exact h6
            · change f 7=2; exact h7
            · change f 8=0; exact h8
          ·
            exact False.elim ((by decide : (0 : Fin 3)≠2) (h8.symm.trans (e11.mp h6)))
        ·
          exact False.elim ((by decide : (0 : Fin 3)≠1) (h8.symm.trans (e10.mp h5)))
      ·
        rcases three (f 5) with h5|h5|h5
        ·
          exact False.elim ((by decide : (2 : Fin 3)≠1) (h0.symm.trans (e1.mpr h5)))
        ·
          have h7 : f 7=2 := e9.mp h5
          rcases three (f 8) with h8|h8|h8
          ·
            exact False.elim ((by decide : (2 : Fin 3)≠1) (h3.symm.trans (e6.mpr h8)))
          ·
            exact False.elim ((by decide : (1 : Fin 3)≠2) (h5.symm.trans (e10.mpr h8)))
          ·
            have h6 : f 6=2 := e11.mpr h8
            rcases three (f 4) with h4|h4|h4
            ·
              exact False.elim ((by decide : (2 : Fin 3)≠1) (h6.symm.trans (e7.mp h4)))
            ·
              exact False.elim ((by decide : (2 : Fin 3)≠1) (h7.symm.trans (e8.mp h4)))
            ·
              refine ⟨7,?_⟩
              funext v
              fin_cases v
              · change f 0=2; exact h0
              · change f 1=1; exact h1
              · change f 2=0; exact h2
              · change f 3=2; exact h3
              · change f 4=2; exact h4
              · change f 5=1; exact h5
              · change f 6=2; exact h6
              · change f 7=2; exact h7
              · change f 8=2; exact h8
        ·
          have h8 : f 8=1 := e10.mp h5
          rcases three (f 6) with h6|h6|h6
          ·
            exact False.elim ((by decide : (1 : Fin 3)≠2) (h1.symm.trans (e3.mpr h6)))
          ·
            have h4 : f 4=0 := e7.mpr h6
            rcases three (f 7) with h7|h7|h7
            ·
              exact False.elim ((by decide : (0 : Fin 3)≠2) (h2.symm.trans (e5.mpr h7)))
            ·
              exact False.elim ((by decide : (0 : Fin 3)≠1) (h4.symm.trans (e8.mpr h7)))
            ·
              exact False.elim ((by decide : (2 : Fin 3)≠1) (h5.symm.trans (e9.mpr h7)))
          ·
            exact False.elim ((by decide : (1 : Fin 3)≠2) (h8.symm.trans (e11.mp h6)))
    ·
      have h6 : f 6=0 := e3.mp h1
      rcases three (f 2) with h2|h2|h2
      ·
        exact False.elim ((by decide : (2 : Fin 3)≠1) (h1.symm.trans (e2.mpr h2)))
      ·
        have h3 : f 3=0 := e4.mp h2
        rcases three (f 8) with h8|h8|h8
        ·
          exact False.elim ((by decide : (0 : Fin 3)≠1) (h3.symm.trans (e6.mpr h8)))
        ·
          have h5 : f 5=2 := e10.mpr h8
          rcases three (f 7) with h7|h7|h7
          ·
            exact False.elim ((by decide : (1 : Fin 3)≠2) (h2.symm.trans (e5.mpr h7)))
          ·
            have h4 : f 4=1 := e8.mpr h7
            refine ⟨1,?_⟩
            funext v
            fin_cases v
            · change f 0=2; exact h0
            · change f 1=2; exact h1
            · change f 2=1; exact h2
            · change f 3=0; exact h3
            · change f 4=1; exact h4
            · change f 5=2; exact h5
            · change f 6=0; exact h6
            · change f 7=1; exact h7
            · change f 8=1; exact h8
          ·
            exact False.elim ((by decide : (2 : Fin 3)≠1) (h5.symm.trans (e9.mpr h7)))
        ·
          exact False.elim ((by decide : (0 : Fin 3)≠2) (h6.symm.trans (e11.mpr h8)))
      ·
        have h7 : f 7=0 := e5.mp h2
        rcases three (f 4) with h4|h4|h4
        ·
          exact False.elim ((by decide : (0 : Fin 3)≠1) (h6.symm.trans (e7.mp h4)))
        ·
          exact False.elim ((by decide : (0 : Fin 3)≠1) (h7.symm.trans (e8.mp h4)))
        ·
          rcases three (f 5) with h5|h5|h5
          ·
            exact False.elim ((by decide : (2 : Fin 3)≠1) (h0.symm.trans (e1.mpr h5)))
          ·
            exact False.elim ((by decide : (0 : Fin 3)≠2) (h7.symm.trans (e9.mp h5)))
          ·
            have h8 : f 8=1 := e10.mp h5
            rcases three (f 3) with h3|h3|h3
            ·
              exact False.elim ((by decide : (2 : Fin 3)≠1) (h2.symm.trans (e4.mpr h3)))
            ·
              exact False.elim ((by decide : (1 : Fin 3)≠0) (h8.symm.trans (e6.mp h3)))
            ·
              refine ⟨6,?_⟩
              funext v
              fin_cases v
              · change f 0=2; exact h0
              · change f 1=2; exact h1
              · change f 2=2; exact h2
              · change f 3=2; exact h3
              · change f 4=2; exact h4
              · change f 5=2; exact h5
              · change f 6=0; exact h6
              · change f 7=0; exact h7
              · change f 8=1; exact h8

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def Good (p : Fin 9 → Fin 3 → ℕ) (v : Fin 9) : Prop :=
  p v 0+p v 1+p v 2=145 ∧ ∃ s : Fin 3, p v s=72 ∧ ∀ i : Fin 3, i ≠ s → p v i ≤ 71

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def paired_max (a b : ℕ) (ha : a ≤ 72) (hb : b ≤ 72) (he : a+b=71 ∨ a+b=144) :
    (a=72 ↔ b=72) := by omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def no_all_good (p : Fin 9 → Fin 3 → ℕ) (hg : ∀ v, Good p v)
    (he : ∀ e : Fin 12,
      p (localEdges e).1.1 (localEdges e).1.2+p (localEdges e).2.1 (localEdges e).2.2=71 ∨
      p (localEdges e).1.1 (localEdges e).1.2+p (localEdges e).2.1 (localEdges e).2.2=144) : False := by
  classical
  let f : Fin 9 → Fin 3 := fun v => Classical.choose (hg v).2
  have hmax : ∀ v, p v (f v)=72 := fun v => (Classical.choose_spec (hg v).2).1
  have hoff : ∀ v i, i ≠ f v → p v i ≤ 71 := fun v => (Classical.choose_spec (hg v).2).2
  have hb : ∀ v i, p v i ≤ 72 := by
    intro v i
    by_cases hi : i=f v
    · rw [hi,hmax] <;> omega
    · exact (hoff v i hi).trans (by omega)
  have hf : ∀ v i, (f v=i ↔ p v i=72) := by
    intro v i
    constructor
    · intro h; rw [← h]; exact hmax v
    · intro h
      by_contra hi
      have hh := hoff v i (Ne.symm hi)
      omega
  have hm : Matching f := by
    intro e
    rw [hf,hf]
    exact paired_max _ _ (hb _ _) (hb _ _) (he e)
  obtain ⟨k,hk⟩ := matching_patterns f hm
  have hmax' : ∀ v, p v (patterns k v)=72 := by intro v; rw [← hk]; exact hmax v
  have hoff' : ∀ v i, i ≠ patterns k v → p v i ≤ 71 := by
    intro v i hi
    apply hoff v i
    rw [hk]
    exact hi
  fin_cases k
  ·
    have hs6 : p 6 0+p 6 1+p 6 2=145 := (hg 6).1
    have hm6 : p 6 1=72 := hmax' 6
    have hs1 : p 1 0+p 1 1+p 1 2=145 := (hg 1).1
    have hm1 : p 1 1=72 := hmax' 1
    have hs0 : p 0 0+p 0 1+p 0 2=145 := (hg 0).1
    have hm0 : p 0 2=72 := hmax' 0
    have hs5 : p 5 0+p 5 1+p 5 2=145 := (hg 5).1
    have hm5 : p 5 1=72 := hmax' 5
    have hs8 : p 8 0+p 8 1+p 8 2=145 := (hg 8).1
    have hm8 : p 8 0=72 := hmax' 8
    have he0 : p 1 2+p 6 0=71 := by
      have hh : p 1 2+p 6 0=71 ∨ p 1 2+p 6 0=144 := he 3
      have ha : p 1 2 ≤ 71 := hoff' 1 2 (by decide)
      have hb : p 6 0 ≤ 71 := hoff' 6 0 (by decide)
      omega
    have he1 : p 0 0+p 1 0=71 := by
      have hh : p 0 0+p 1 0=71 ∨ p 0 0+p 1 0=144 := he 0
      have ha : p 0 0 ≤ 71 := hoff' 0 0 (by decide)
      have hb : p 1 0 ≤ 71 := hoff' 1 0 (by decide)
      omega
    have he2 : p 0 1+p 5 0=71 := by
      have hh : p 0 1+p 5 0=71 ∨ p 0 1+p 5 0=144 := he 1
      have ha : p 0 1 ≤ 71 := hoff' 0 1 (by decide)
      have hb : p 5 0 ≤ 71 := hoff' 5 0 (by decide)
      omega
    have he3 : p 5 2+p 8 1=71 := by
      have hh : p 5 2+p 8 1=71 ∨ p 5 2+p 8 1=144 := he 10
      have ha : p 5 2 ≤ 71 := hoff' 5 2 (by decide)
      have hb : p 8 1 ≤ 71 := hoff' 8 1 (by decide)
      omega
    have he4 : p 6 2+p 8 2=71 := by
      have hh : p 6 2+p 8 2=71 ∨ p 6 2+p 8 2=144 := he 11
      have ha : p 6 2 ≤ 71 := hoff' 6 2 (by decide)
      have hb : p 8 2 ≤ 71 := hoff' 8 2 (by decide)
      omega
    omega
  ·
    have hs2 : p 2 0+p 2 1+p 2 2=145 := (hg 2).1
    have hm2 : p 2 1=72 := hmax' 2
    have hs1 : p 1 0+p 1 1+p 1 2=145 := (hg 1).1
    have hm1 : p 1 2=72 := hmax' 1
    have hs0 : p 0 0+p 0 1+p 0 2=145 := (hg 0).1
    have hm0 : p 0 2=72 := hmax' 0
    have hs5 : p 5 0+p 5 1+p 5 2=145 := (hg 5).1
    have hm5 : p 5 2=72 := hmax' 5
    have hs7 : p 7 0+p 7 1+p 7 2=145 := (hg 7).1
    have hm7 : p 7 1=72 := hmax' 7
    have he0 : p 1 1+p 2 0=71 := by
      have hh : p 1 1+p 2 0=71 ∨ p 1 1+p 2 0=144 := he 2
      have ha : p 1 1 ≤ 71 := hoff' 1 1 (by decide)
      have hb : p 2 0 ≤ 71 := hoff' 2 0 (by decide)
      omega
    have he1 : p 0 0+p 1 0=71 := by
      have hh : p 0 0+p 1 0=71 ∨ p 0 0+p 1 0=144 := he 0
      have ha : p 0 0 ≤ 71 := hoff' 0 0 (by decide)
      have hb : p 1 0 ≤ 71 := hoff' 1 0 (by decide)
      omega
    have he2 : p 0 1+p 5 0=71 := by
      have hh : p 0 1+p 5 0=71 ∨ p 0 1+p 5 0=144 := he 1
      have ha : p 0 1 ≤ 71 := hoff' 0 1 (by decide)
      have hb : p 5 0 ≤ 71 := hoff' 5 0 (by decide)
      omega
    have he3 : p 5 1+p 7 2=71 := by
      have hh : p 5 1+p 7 2=71 ∨ p 5 1+p 7 2=144 := he 9
      have ha : p 5 1 ≤ 71 := hoff' 5 1 (by decide)
      have hb : p 7 2 ≤ 71 := hoff' 7 2 (by decide)
      omega
    have he4 : p 2 2+p 7 0=71 := by
      have hh : p 2 2+p 7 0=71 ∨ p 2 2+p 7 0=144 := he 5
      have ha : p 2 2 ≤ 71 := hoff' 2 2 (by decide)
      have hb : p 7 0 ≤ 71 := hoff' 7 0 (by decide)
      omega
    omega
  ·
    have hs3 : p 3 0+p 3 1+p 3 2=145 := (hg 3).1
    have hm3 : p 3 2=72 := hmax' 3
    have hs2 : p 2 0+p 2 1+p 2 2=145 := (hg 2).1
    have hm2 : p 2 2=72 := hmax' 2
    have hs1 : p 1 0+p 1 1+p 1 2=145 := (hg 1).1
    have hm1 : p 1 0=72 := hmax' 1
    have hs6 : p 6 0+p 6 1+p 6 2=145 := (hg 6).1
    have hm6 : p 6 1=72 := hmax' 6
    have hs8 : p 8 0+p 8 1+p 8 2=145 := (hg 8).1
    have hm8 : p 8 1=72 := hmax' 8
    have he0 : p 2 1+p 3 0=71 := by
      have hh : p 2 1+p 3 0=71 ∨ p 2 1+p 3 0=144 := he 4
      have ha : p 2 1 ≤ 71 := hoff' 2 1 (by decide)
      have hb : p 3 0 ≤ 71 := hoff' 3 0 (by decide)
      omega
    have he1 : p 1 1+p 2 0=71 := by
      have hh : p 1 1+p 2 0=71 ∨ p 1 1+p 2 0=144 := he 2
      have ha : p 1 1 ≤ 71 := hoff' 1 1 (by decide)
      have hb : p 2 0 ≤ 71 := hoff' 2 0 (by decide)
      omega
    have he2 : p 1 2+p 6 0=71 := by
      have hh : p 1 2+p 6 0=71 ∨ p 1 2+p 6 0=144 := he 3
      have ha : p 1 2 ≤ 71 := hoff' 1 2 (by decide)
      have hb : p 6 0 ≤ 71 := hoff' 6 0 (by decide)
      omega
    have he3 : p 6 2+p 8 2=71 := by
      have hh : p 6 2+p 8 2=71 ∨ p 6 2+p 8 2=144 := he 11
      have ha : p 6 2 ≤ 71 := hoff' 6 2 (by decide)
      have hb : p 8 2 ≤ 71 := hoff' 8 2 (by decide)
      omega
    have he4 : p 3 1+p 8 0=71 := by
      have hh : p 3 1+p 8 0=71 ∨ p 3 1+p 8 0=144 := he 6
      have ha : p 3 1 ≤ 71 := hoff' 3 1 (by decide)
      have hb : p 8 0 ≤ 71 := hoff' 8 0 (by decide)
      omega
    omega
  ·
    have hs8 : p 8 0+p 8 1+p 8 2=145 := (hg 8).1
    have hm8 : p 8 2=72 := hmax' 8
    have hs3 : p 3 0+p 3 1+p 3 2=145 := (hg 3).1
    have hm3 : p 3 2=72 := hmax' 3
    have hs2 : p 2 0+p 2 1+p 2 2=145 := (hg 2).1
    have hm2 : p 2 0=72 := hmax' 2
    have hs7 : p 7 0+p 7 1+p 7 2=145 := (hg 7).1
    have hm7 : p 7 1=72 := hmax' 7
    have hs5 : p 5 0+p 5 1+p 5 2=145 := (hg 5).1
    have hm5 : p 5 0=72 := hmax' 5
    have he0 : p 3 1+p 8 0=71 := by
      have hh : p 3 1+p 8 0=71 ∨ p 3 1+p 8 0=144 := he 6
      have ha : p 3 1 ≤ 71 := hoff' 3 1 (by decide)
      have hb : p 8 0 ≤ 71 := hoff' 8 0 (by decide)
      omega
    have he1 : p 2 1+p 3 0=71 := by
      have hh : p 2 1+p 3 0=71 ∨ p 2 1+p 3 0=144 := he 4
      have ha : p 2 1 ≤ 71 := hoff' 2 1 (by decide)
      have hb : p 3 0 ≤ 71 := hoff' 3 0 (by decide)
      omega
    have he2 : p 2 2+p 7 0=71 := by
      have hh : p 2 2+p 7 0=71 ∨ p 2 2+p 7 0=144 := he 5
      have ha : p 2 2 ≤ 71 := hoff' 2 2 (by decide)
      have hb : p 7 0 ≤ 71 := hoff' 7 0 (by decide)
      omega
    have he3 : p 5 1+p 7 2=71 := by
      have hh : p 5 1+p 7 2=71 ∨ p 5 1+p 7 2=144 := he 9
      have ha : p 5 1 ≤ 71 := hoff' 5 1 (by decide)
      have hb : p 7 2 ≤ 71 := hoff' 7 2 (by decide)
      omega
    have he4 : p 5 2+p 8 1=71 := by
      have hh : p 5 2+p 8 1=71 ∨ p 5 2+p 8 1=144 := he 10
      have ha : p 5 2 ≤ 71 := hoff' 5 2 (by decide)
      have hb : p 8 1 ≤ 71 := hoff' 8 1 (by decide)
      omega
    omega
  ·
    have hs8 : p 8 0+p 8 1+p 8 2=145 := (hg 8).1
    have hm8 : p 8 0=72 := hmax' 8
    have hs6 : p 6 0+p 6 1+p 6 2=145 := (hg 6).1
    have hm6 : p 6 0=72 := hmax' 6
    have hs4 : p 4 0+p 4 1+p 4 2=145 := (hg 4).1
    have hm4 : p 4 2=72 := hmax' 4
    have hs7 : p 7 0+p 7 1+p 7 2=145 := (hg 7).1
    have hm7 : p 7 0=72 := hmax' 7
    have hs5 : p 5 0+p 5 1+p 5 2=145 := (hg 5).1
    have hm5 : p 5 0=72 := hmax' 5
    have he0 : p 6 2+p 8 2=71 := by
      have hh : p 6 2+p 8 2=71 ∨ p 6 2+p 8 2=144 := he 11
      have ha : p 6 2 ≤ 71 := hoff' 6 2 (by decide)
      have hb : p 8 2 ≤ 71 := hoff' 8 2 (by decide)
      omega
    have he1 : p 4 0+p 6 1=71 := by
      have hh : p 4 0+p 6 1=71 ∨ p 4 0+p 6 1=144 := he 7
      have ha : p 4 0 ≤ 71 := hoff' 4 0 (by decide)
      have hb : p 6 1 ≤ 71 := hoff' 6 1 (by decide)
      omega
    have he2 : p 4 1+p 7 1=71 := by
      have hh : p 4 1+p 7 1=71 ∨ p 4 1+p 7 1=144 := he 8
      have ha : p 4 1 ≤ 71 := hoff' 4 1 (by decide)
      have hb : p 7 1 ≤ 71 := hoff' 7 1 (by decide)
      omega
    have he3 : p 5 1+p 7 2=71 := by
      have hh : p 5 1+p 7 2=71 ∨ p 5 1+p 7 2=144 := he 9
      have ha : p 5 1 ≤ 71 := hoff' 5 1 (by decide)
      have hb : p 7 2 ≤ 71 := hoff' 7 2 (by decide)
      omega
    have he4 : p 5 2+p 8 1=71 := by
      have hh : p 5 2+p 8 1=71 ∨ p 5 2+p 8 1=144 := he 10
      have ha : p 5 2 ≤ 71 := hoff' 5 2 (by decide)
      have hb : p 8 1 ≤ 71 := hoff' 8 1 (by decide)
      omega
    omega
  ·
    have hs7 : p 7 0+p 7 1+p 7 2=145 := (hg 7).1
    have hm7 : p 7 2=72 := hmax' 7
    have hs2 : p 2 0+p 2 1+p 2 2=145 := (hg 2).1
    have hm2 : p 2 1=72 := hmax' 2
    have hs1 : p 1 0+p 1 1+p 1 2=145 := (hg 1).1
    have hm1 : p 1 0=72 := hmax' 1
    have hs6 : p 6 0+p 6 1+p 6 2=145 := (hg 6).1
    have hm6 : p 6 2=72 := hmax' 6
    have hs4 : p 4 0+p 4 1+p 4 2=145 := (hg 4).1
    have hm4 : p 4 2=72 := hmax' 4
    have he0 : p 2 2+p 7 0=71 := by
      have hh : p 2 2+p 7 0=71 ∨ p 2 2+p 7 0=144 := he 5
      have ha : p 2 2 ≤ 71 := hoff' 2 2 (by decide)
      have hb : p 7 0 ≤ 71 := hoff' 7 0 (by decide)
      omega
    have he1 : p 1 1+p 2 0=71 := by
      have hh : p 1 1+p 2 0=71 ∨ p 1 1+p 2 0=144 := he 2
      have ha : p 1 1 ≤ 71 := hoff' 1 1 (by decide)
      have hb : p 2 0 ≤ 71 := hoff' 2 0 (by decide)
      omega
    have he2 : p 1 2+p 6 0=71 := by
      have hh : p 1 2+p 6 0=71 ∨ p 1 2+p 6 0=144 := he 3
      have ha : p 1 2 ≤ 71 := hoff' 1 2 (by decide)
      have hb : p 6 0 ≤ 71 := hoff' 6 0 (by decide)
      omega
    have he3 : p 4 0+p 6 1=71 := by
      have hh : p 4 0+p 6 1=71 ∨ p 4 0+p 6 1=144 := he 7
      have ha : p 4 0 ≤ 71 := hoff' 4 0 (by decide)
      have hb : p 6 1 ≤ 71 := hoff' 6 1 (by decide)
      omega
    have he4 : p 4 1+p 7 1=71 := by
      have hh : p 4 1+p 7 1=71 ∨ p 4 1+p 7 1=144 := he 8
      have ha : p 4 1 ≤ 71 := hoff' 4 1 (by decide)
      have hb : p 7 1 ≤ 71 := hoff' 7 1 (by decide)
      omega
    omega
  ·
    have hs8 : p 8 0+p 8 1+p 8 2=145 := (hg 8).1
    have hm8 : p 8 1=72 := hmax' 8
    have hs3 : p 3 0+p 3 1+p 3 2=145 := (hg 3).1
    have hm3 : p 3 2=72 := hmax' 3
    have hs2 : p 2 0+p 2 1+p 2 2=145 := (hg 2).1
    have hm2 : p 2 2=72 := hmax' 2
    have hs1 : p 1 0+p 1 1+p 1 2=145 := (hg 1).1
    have hm1 : p 1 2=72 := hmax' 1
    have hs0 : p 0 0+p 0 1+p 0 2=145 := (hg 0).1
    have hm0 : p 0 2=72 := hmax' 0
    have hs5 : p 5 0+p 5 1+p 5 2=145 := (hg 5).1
    have hm5 : p 5 2=72 := hmax' 5
    have hs7 : p 7 0+p 7 1+p 7 2=145 := (hg 7).1
    have hm7 : p 7 0=72 := hmax' 7
    have hs4 : p 4 0+p 4 1+p 4 2=145 := (hg 4).1
    have hm4 : p 4 2=72 := hmax' 4
    have hs6 : p 6 0+p 6 1+p 6 2=145 := (hg 6).1
    have hm6 : p 6 0=72 := hmax' 6
    have he0 : p 3 1+p 8 0=71 := by
      have hh : p 3 1+p 8 0=71 ∨ p 3 1+p 8 0=144 := he 6
      have ha : p 3 1 ≤ 71 := hoff' 3 1 (by decide)
      have hb : p 8 0 ≤ 71 := hoff' 8 0 (by decide)
      omega
    have he1 : p 2 1+p 3 0=71 := by
      have hh : p 2 1+p 3 0=71 ∨ p 2 1+p 3 0=144 := he 4
      have ha : p 2 1 ≤ 71 := hoff' 2 1 (by decide)
      have hb : p 3 0 ≤ 71 := hoff' 3 0 (by decide)
      omega
    have he2 : p 1 1+p 2 0=71 := by
      have hh : p 1 1+p 2 0=71 ∨ p 1 1+p 2 0=144 := he 2
      have ha : p 1 1 ≤ 71 := hoff' 1 1 (by decide)
      have hb : p 2 0 ≤ 71 := hoff' 2 0 (by decide)
      omega
    have he3 : p 0 0+p 1 0=71 := by
      have hh : p 0 0+p 1 0=71 ∨ p 0 0+p 1 0=144 := he 0
      have ha : p 0 0 ≤ 71 := hoff' 0 0 (by decide)
      have hb : p 1 0 ≤ 71 := hoff' 1 0 (by decide)
      omega
    have he4 : p 0 1+p 5 0=71 := by
      have hh : p 0 1+p 5 0=71 ∨ p 0 1+p 5 0=144 := he 1
      have ha : p 0 1 ≤ 71 := hoff' 0 1 (by decide)
      have hb : p 5 0 ≤ 71 := hoff' 5 0 (by decide)
      omega
    have he5 : p 5 1+p 7 2=71 := by
      have hh : p 5 1+p 7 2=71 ∨ p 5 1+p 7 2=144 := he 9
      have ha : p 5 1 ≤ 71 := hoff' 5 1 (by decide)
      have hb : p 7 2 ≤ 71 := hoff' 7 2 (by decide)
      omega
    have he6 : p 4 1+p 7 1=71 := by
      have hh : p 4 1+p 7 1=71 ∨ p 4 1+p 7 1=144 := he 8
      have ha : p 4 1 ≤ 71 := hoff' 4 1 (by decide)
      have hb : p 7 1 ≤ 71 := hoff' 7 1 (by decide)
      omega
    have he7 : p 4 0+p 6 1=71 := by
      have hh : p 4 0+p 6 1=71 ∨ p 4 0+p 6 1=144 := he 7
      have ha : p 4 0 ≤ 71 := hoff' 4 0 (by decide)
      have hb : p 6 1 ≤ 71 := hoff' 6 1 (by decide)
      omega
    have he8 : p 6 2+p 8 2=71 := by
      have hh : p 6 2+p 8 2=71 ∨ p 6 2+p 8 2=144 := he 11
      have ha : p 6 2 ≤ 71 := hoff' 6 2 (by decide)
      have hb : p 8 2 ≤ 71 := hoff' 8 2 (by decide)
      omega
    omega
  ·
    have hs7 : p 7 0+p 7 1+p 7 2=145 := (hg 7).1
    have hm7 : p 7 2=72 := hmax' 7
    have hs4 : p 4 0+p 4 1+p 4 2=145 := (hg 4).1
    have hm4 : p 4 2=72 := hmax' 4
    have hs6 : p 6 0+p 6 1+p 6 2=145 := (hg 6).1
    have hm6 : p 6 2=72 := hmax' 6
    have hs1 : p 1 0+p 1 1+p 1 2=145 := (hg 1).1
    have hm1 : p 1 1=72 := hmax' 1
    have hs0 : p 0 0+p 0 1+p 0 2=145 := (hg 0).1
    have hm0 : p 0 2=72 := hmax' 0
    have hs5 : p 5 0+p 5 1+p 5 2=145 := (hg 5).1
    have hm5 : p 5 1=72 := hmax' 5
    have hs8 : p 8 0+p 8 1+p 8 2=145 := (hg 8).1
    have hm8 : p 8 2=72 := hmax' 8
    have hs3 : p 3 0+p 3 1+p 3 2=145 := (hg 3).1
    have hm3 : p 3 2=72 := hmax' 3
    have hs2 : p 2 0+p 2 1+p 2 2=145 := (hg 2).1
    have hm2 : p 2 0=72 := hmax' 2
    have he0 : p 4 1+p 7 1=71 := by
      have hh : p 4 1+p 7 1=71 ∨ p 4 1+p 7 1=144 := he 8
      have ha : p 4 1 ≤ 71 := hoff' 4 1 (by decide)
      have hb : p 7 1 ≤ 71 := hoff' 7 1 (by decide)
      omega
    have he1 : p 4 0+p 6 1=71 := by
      have hh : p 4 0+p 6 1=71 ∨ p 4 0+p 6 1=144 := he 7
      have ha : p 4 0 ≤ 71 := hoff' 4 0 (by decide)
      have hb : p 6 1 ≤ 71 := hoff' 6 1 (by decide)
      omega
    have he2 : p 1 2+p 6 0=71 := by
      have hh : p 1 2+p 6 0=71 ∨ p 1 2+p 6 0=144 := he 3
      have ha : p 1 2 ≤ 71 := hoff' 1 2 (by decide)
      have hb : p 6 0 ≤ 71 := hoff' 6 0 (by decide)
      omega
    have he3 : p 0 0+p 1 0=71 := by
      have hh : p 0 0+p 1 0=71 ∨ p 0 0+p 1 0=144 := he 0
      have ha : p 0 0 ≤ 71 := hoff' 0 0 (by decide)
      have hb : p 1 0 ≤ 71 := hoff' 1 0 (by decide)
      omega
    have he4 : p 0 1+p 5 0=71 := by
      have hh : p 0 1+p 5 0=71 ∨ p 0 1+p 5 0=144 := he 1
      have ha : p 0 1 ≤ 71 := hoff' 0 1 (by decide)
      have hb : p 5 0 ≤ 71 := hoff' 5 0 (by decide)
      omega
    have he5 : p 5 2+p 8 1=71 := by
      have hh : p 5 2+p 8 1=71 ∨ p 5 2+p 8 1=144 := he 10
      have ha : p 5 2 ≤ 71 := hoff' 5 2 (by decide)
      have hb : p 8 1 ≤ 71 := hoff' 8 1 (by decide)
      omega
    have he6 : p 3 1+p 8 0=71 := by
      have hh : p 3 1+p 8 0=71 ∨ p 3 1+p 8 0=144 := he 6
      have ha : p 3 1 ≤ 71 := hoff' 3 1 (by decide)
      have hb : p 8 0 ≤ 71 := hoff' 8 0 (by decide)
      omega
    have he7 : p 2 1+p 3 0=71 := by
      have hh : p 2 1+p 3 0=71 ∨ p 2 1+p 3 0=144 := he 4
      have ha : p 2 1 ≤ 71 := hoff' 2 1 (by decide)
      have hb : p 3 0 ≤ 71 := hoff' 3 0 (by decide)
      omega
    have he8 : p 2 2+p 7 0=71 := by
      have hh : p 2 2+p 7 0=71 ∨ p 2 2+p 7 0=144 := he 5
      have ha : p 2 2 ≤ 71 := hoff' 2 2 (by decide)
      have hb : p 7 0 ≤ 71 := hoff' 7 0 (by decide)
      omega
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def sharp_bad_count (L0 L1 H0 H2 w : ℕ) (h0 : H0 ≤ w)
    (hc : L0+2*L1+H2+2*w=2+H0) : L0+L1+H0+H2 ≤ 2 := by omega

end CliquePoleCertificate


namespace CliquePoleLink
open CliqueCoreData CliqueCoreCharge CliquePortObstruction

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def localOrdEdge : Fin 3 → Fin 12 → Fin 53 :=
  ![![11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], ![23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], ![35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def local_edge_cert : ∀ q e,
    edgePorts (localOrdEdge q e).castSucc =
      ((otherPole q (CliquePoleCertificate.localEdges e).1.1,(CliquePoleCertificate.localEdges e).1.2),
       (otherPole q (CliquePoleCertificate.localEdges e).2.1,(CliquePoleCertificate.localEdges e).2.2)) := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def no_model (p : Fin 36 → Fin 3 → ℕ) (hp : Model p) : False := by
  apply no_model_of_poles p hp
  intro q hg
  apply CliquePoleCertificate.no_all_good (fun v i => p (otherPole q v) i)
  · intro v
    exact hg v
  · intro e
    have hh := hp.ordinary (localOrdEdge q e)
    unfold leftPort rightPort at hh
    rw [local_edge_cert] at hh
    exact hh

end CliquePoleLink


namespace CliqueActual
open CliqueSubdivision CliqueCoreData
open Finset

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def N (e : Fin 54) : ℕ := if e=Fin.last 53 then 216 else 217
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
abbrev V := Vertex (B := Fin 36) N

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def N_lower (e : Fin 54) : 216 ≤ N e := by unfold N; split <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
abbrev G : SimpleGraph V := CliqueSubdivision.graph N ends
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
abbrev H : SimpleGraph V := SimpleGraph.fromRel (fun x y => ∃ w : G.Walk x y, w.length ≤ 73)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def edge_ne (e : Fin 54) : ends e 0≠ends e 1 := (edges_adj e).ne

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def core_unique (e f : Fin 54) (a b : Fin 36) (hab : a≠b)
    (hea : Incident ends e a) (heb : Incident ends e b)
    (hfa : Incident ends f a) (hfb : Incident ends f b) : e=f := by
  obtain ⟨s,hs⟩ := hea
  obtain ⟨t,ht⟩ := heb
  obtain ⟨u,hu⟩ := hfa
  obtain ⟨v,hv⟩ := hfb
  exact ends_unique_cert e f s t u v (hs.trans hu.symm) (ht.trans hv.symm) (by rw [hs,ht]; exact hab)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def ends_injective (e : Fin 54) : Function.Injective (ends e) := by
  intro s t hh
  have hn := edge_ne e
  fin_cases s <;> fin_cases t
  all_goals first
    | rfl
    | exact False.elim (hn hh)
    | exact False.elim (hn hh.symm)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def close_of_adj (x y : V) (hxy : H.Adj x y) : potential N ends 147 x y ≤ 73 := by
  have hl : ∀ e, 147 ≤ N e+1 := by intro e; have hh := N_lower e; omega
  rcases hxy.2 with ⟨w,hw⟩|⟨w,hw⟩
  · exact (short_walk N ends 147 hl x y w).trans hw
  · exact (short_walk N ends 147 hl x y w.reverse).trans (by simpa using hw)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def armIndex (e : Fin 54) (s : Fin 2) (i : Fin 73) : Fin (N e) :=
  ⟨if s=0 then i.val else N e-1-i.val,by
    have hn := N_lower e
    have hi := i.isLt
    split <;> omega⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def arm (b : Fin 36) (s : Fin 3) (i : Fin 73) : V :=
  Sum.inr ⟨(portEdge b s).1,armIndex (portEdge b s).1 (portEdge b s).2 i⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def port_end (b : Fin 36) (s : Fin 3) :
    ends (portEdge b s).1 (portEdge b s).2=b := congrArg Prod.fst (inc_portEdge b s)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def arm_depth (e : Fin 54) (s : Fin 2) (i : Fin 73) :
    depth N e s (armIndex e s i)=i.val+1 := by
  have hn := N_lower e
  have hi := i.isLt
  by_cases hs : s=0 <;> simp [depth,armIndex,hs] <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def armIndex_injective (e : Fin 54) (s : Fin 2) : Function.Injective (armIndex e s) := by
  intro i j hh
  have heq := congrArg (depth N e s) hh
  rw [arm_depth,arm_depth] at heq
  apply Fin.ext
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def arm_injective (b : Fin 36) : Function.Injective (fun q : Fin 3 × Fin 73 => arm b q.1 q.2) := by
  rintro ⟨s,i⟩ ⟨t,j⟩ hh
  have hedge : (portEdge b s).1=(portEdge b t).1 := congrArg Sigma.fst (Sum.inr.inj hh)
  have hst := portEdge_edge_injective b s t hedge
  subst t
  have hi : armIndex (portEdge b s).1 (portEdge b s).2 i=
      armIndex (portEdge b s).1 (portEdge b s).2 j := by
    simpa only [arm,Sum.inr.injEq,Sigma.mk.inj_iff,heq_eq_eq,true_and] using hh
  have hij := armIndex_injective _ _ hi
  subst j
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def arm_ne_center (b c : Fin 36) (s : Fin 3) (i : Fin 73) : arm b s i≠Sum.inl c := by
  simp only [arm,ne_eq,reduceCtorEq,not_false_eq_true]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def arm_star (b : Fin 36) (s : Fin 3) (i : Fin 73) : arm b s i∈Star N ends 73 b := by
  exact Or.inr ⟨(portEdge b s).1,armIndex (portEdge b s).1 (portEdge b s).2 i,
    (portEdge b s).2,rfl,port_end b s,by rw [arm_depth]; exact Nat.succ_le_of_lt i.isLt⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def star_representation (b : Fin 36) (x : V) :
    x∈Star N ends 73 b ↔ x=Sum.inl b ∨ ∃ s i, x=arm b s i := by
  constructor
  · rintro (hx|⟨e,j,t,rfl,ht,hd⟩)
    · exact Or.inl hx
    · let s := (inc (e,t)).2
      have heq : portEdge b s=(e,t) := by
        have hfirst : (inc (e,t)).1=b := ht
        have hh := portEdge_inc (e,t)
        rw [hfirst] at hh
        exact hh
      have hpos := depth_pos N e t j
      let i : Fin 73 := ⟨depth N e t j-1,by omega⟩
      have hi : armIndex e t i=j := by
        apply Fin.ext
        have hj := j.isLt
        by_cases ht0 : t=0 <;> simp [armIndex,i,depth,ht0] <;> omega
      refine Or.inr ⟨s,i,?_⟩
      unfold arm
      rw [heq]
      exact congrArg (fun k : Fin (N e) => Sum.inr (⟨e,k⟩ : Σ e, Fin (N e))) hi.symm
  · rintro (rfl|⟨s,i,rfl⟩)
    · exact Or.inl rfl
    · exact arm_star b s i

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def armSet (b : Fin 36) (s : Fin 3) : Finset V := by
  classical
  exact univ.image (arm b s)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def mem_armSet (b : Fin 36) (s : Fin 3) (x : V) :
    x∈armSet b s ↔ ∃ i, x=arm b s i := by
  classical
  simp [armSet,eq_comm]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def armSet_card (b : Fin 36) (s : Fin 3) : (armSet b s).card=73 := by
  classical
  have hi : Function.Injective (arm b s) := by
    intro i j hh
    have hp : (s,i)=(s,j) := arm_injective b hh
    exact congrArg Prod.snd hp
  simp only [armSet,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def armSet_disjoint (b : Fin 36) (s t : Fin 3) (hst : s≠t) :
    Disjoint (armSet b s) (armSet b t) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,rfl⟩ := (mem_armSet b s x).mp hx
  obtain ⟨j,hj⟩ := (mem_armSet b t _).mp hy
  have hp : (s,i)=(t,j) := arm_injective b hj
  exact hst (congrArg Prod.fst hp)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def center_inner_adj (e : Fin 54) (s : Fin 2) (j : Fin (N e))
    (hd : depth N e s j ≤ 73) : H.Adj (Sum.inl (ends e s)) (Sum.inr ⟨e,j⟩) := by
  refine ⟨by simp,Or.inl ?_⟩
  fin_cases s
  · obtain ⟨w,hw⟩ := same_edge_walk N ends e (edge_ne e) 0 j.castSucc.succ
    let p := w.copy (point_zero N ends e) (point_inner N ends e j)
    refine ⟨p,?_⟩
    have hp : p.length=w.length := SimpleGraph.Walk.length_copy _ _ _
    have hj := j.isLt
    change j.val+1 ≤ 73 at hd
    simp only [Fin.val_zero,Fin.val_succ,Fin.val_castSucc,gap,Nat.zero_sub,
      Nat.zero_add,Nat.sub_zero] at hw
    exact hp.le.trans (hw.le.trans hd)
  · obtain ⟨w,hw⟩ := same_edge_walk N ends e (edge_ne e) (Fin.last (N e+1)) j.castSucc.succ
    let p := w.copy (point_last N ends e) (point_inner N ends e j)
    refine ⟨p,?_⟩
    have hp : p.length=w.length := SimpleGraph.Walk.length_copy _ _ _
    have hj := j.isLt
    change N e-j.val ≤ 73 at hd
    simp only [Fin.val_last,Fin.val_succ,Fin.val_castSucc,gap] at hw
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def center_star_adj (b : Fin 36) (x : V) (hx : x∈Star N ends 73 b)
    (hne : x≠Sum.inl b) : H.Adj (Sum.inl b) x := by
  rcases hx with hh|⟨e,j,t,rfl,ht,hd⟩
  · exact False.elim (hne hh)
  · rw [← ht]
    exact center_inner_adj e t j hd

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def armSet_clique (b : Fin 36) (s : Fin 3) : H.IsClique (armSet b s : Set V) := by
  classical
  intro x hx y hy hne
  obtain ⟨i,rfl⟩ := (mem_armSet b s x).mp hx
  obtain ⟨j,rfl⟩ := (mem_armSet b s y).mp hy
  let e := (portEdge b s).1
  let t := (portEdge b s).2
  obtain ⟨w,hw⟩ := same_edge_walk N ends e (edge_ne e)
    (armIndex e t i).castSucc.succ (armIndex e t j).castSucc.succ
  let p := w.copy (point_inner N ends e (armIndex e t i))
    (point_inner N ends e (armIndex e t j))
  have hp : p.length=w.length := SimpleGraph.Walk.length_copy _ _ _
  have hbound : gap ((armIndex e t i).val+1) ((armIndex e t j).val+1) ≤ 73 := by
    have hi := i.isLt
    have hj := j.isLt
    have hn := N_lower e
    by_cases ht : t=0
    · simp only [armIndex,if_pos ht,Fin.val_mk,gap]
      omega
    · simp only [armIndex,if_neg ht,Fin.val_mk,gap]
      omega
  refine ⟨hne,Or.inl ⟨p,?_⟩⟩
  simp only [Fin.val_succ,Fin.val_castSucc] at hw
  exact hp.le.trans (hw.le.trans hbound)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def different_arms_far (b : Fin 36) (s t : Fin 3) (hst : s≠t) (i j : Fin 73)
    (hfar : 73 < i.val+1+(j.val+1)) : ¬H.Adj (arm b s i) (arm b t j) := by
  intro ha
  let e := (portEdge b s).1
  let es := (portEdge b s).2
  let f := (portEdge b t).1
  let ft := (portEdge b t).2
  have hef : e≠f := by intro heq; exact hst (portEdge_edge_injective b s t heq)
  have hh := close_of_adj _ _ ha
  change potential N ends 147 (Sum.inr ⟨e,armIndex e es i⟩) (Sum.inr ⟨f,armIndex f ft j⟩) ≤ 73 at hh
  obtain ⟨u,v,huv,hd⟩ := (close_inners N ends 147 73 (by decide) e f _ _ hh).resolve_left
    (by rintro ⟨heq,_⟩; exact hef heq)
  have heb : Incident ends e b := ⟨es,port_end b s⟩
  have hfb : Incident ends f b := ⟨ft,port_end b t⟩
  have hvb : ends f v=b := common_unique ends core_unique e f hef (ends f v) b
    ⟨u,huv⟩ heb ⟨v,rfl⟩ hfb
  have hue : u=es := ends_injective e ((huv.trans hvb).trans (port_end b s).symm)
  have hvf : v=ft := ends_injective f (hvb.trans (port_end b t).symm)
  rw [hue,hvf,arm_depth,arm_depth] at hd
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def region (k : Fin 36 ⊕ Fin 54) : Finset V := by
  classical
  exact (match k with | .inl b => Star N ends 73 b | .inr e => EdgeInterior N e).toFinset

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def mem_region_star (b : Fin 36) (x : V) : x∈region (Sum.inl b) ↔ x∈Star N ends 73 b := by
  classical
  simp [region]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def mem_region_edge (e : Fin 54) (x : V) : x∈region (Sum.inr e) ↔ x∈EdgeInterior N e := by
  classical
  simp [region]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def center_forced (b : Fin 36) (k : Fin 36 ⊕ Fin 54)
    (hk : Sum.inl b∈region k) : k=Sum.inl b := by
  cases k with
  | inl c =>
    have hh := (star_representation c (Sum.inl b)).mp ((mem_region_star c _).mp hk)
    rcases hh with hh|⟨s,i,hh⟩
    · exact congrArg Sum.inl (Sum.inl.inj hh).symm
    · exact False.elim (arm_ne_center c b s i hh.symm)
  | inr e =>
    obtain ⟨i,hi⟩ := (mem_region_edge e _).mp hk
    cases hi

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def region_star_repr (b : Fin 36) (x : V) :
    x∈region (Sum.inl b) ↔
      x=Sum.inl b ∨ x∈armSet b 0 ∨ x∈armSet b 1 ∨ x∈armSet b 2 := by
  rw [mem_region_star,star_representation]
  constructor
  · rintro (h|⟨s,i,hh⟩)
    · exact Or.inl h
    · fin_cases s
      · exact Or.inr (Or.inl ((mem_armSet b 0 x).mpr ⟨i,hh⟩))
      · exact Or.inr (Or.inr (Or.inl ((mem_armSet b 1 x).mpr ⟨i,hh⟩)))
      · exact Or.inr (Or.inr (Or.inr ((mem_armSet b 2 x).mpr ⟨i,hh⟩)))
  · rintro (h|h|h|h)
    · exact Or.inl h
    · obtain ⟨i,hi⟩ := (mem_armSet b 0 x).mp h; exact Or.inr ⟨0,i,hi⟩
    · obtain ⟨i,hi⟩ := (mem_armSet b 1 x).mp h; exact Or.inr ⟨1,i,hi⟩
    · obtain ⟨i,hi⟩ := (mem_armSet b 2 x).mp h; exact Or.inr ⟨2,i,hi⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def armData (b : Fin 36) (s : Fin 3) : CliqueOwned.ArmData H 73 region b (portEdge b s).1 := by
  classical
  refine {
    center := Sum.inl b
    arm := armSet b s
    tip := arm b s (Fin.last 72)
    card_arm := armSet_card b s
    tip_mem := (mem_armSet b s _).mpr ⟨Fin.last 72,rfl⟩
    center_not_mem := ?_
    center_star := (mem_region_star b _).mpr (Or.inl rfl)
    arm_edge := ?_
    arm_clique := armSet_clique b s
    center_adj := ?_
    tip_local := ?_ }
  · intro hh
    obtain ⟨i,hi⟩ := (mem_armSet b s _).mp hh
    exact arm_ne_center b b s i hi.symm
  · intro x hx
    obtain ⟨i,rfl⟩ := (mem_armSet b s x).mp hx
    apply (mem_region_edge _ _).mpr
    exact ⟨armIndex (portEdge b s).1 (portEdge b s).2 i,rfl⟩
  · intro x hx hn
    exact center_star_adj b x ((mem_region_star b x).mp hx) hn
  · intro x hx htip
    rcases (star_representation b x).mp ((mem_region_star b x).mp hx) with hh|⟨t,j,rfl⟩
    · exact Or.inl hh
    · by_cases hst : s=t
      · subst t; exact Or.inr ((mem_armSet b s _).mpr ⟨j,rfl⟩)
      · exfalso
        rcases htip with hh|hh
        · have hp : (t,j)=(s,Fin.last 72) := arm_injective b hh
          exact hst (congrArg Prod.fst hp).symm
        · exact different_arms_far b s t hst (Fin.last 72) j (by simp only [Fin.val_last]; omega) hh

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def clique_region (S : Finset V) (hcard : S.card=73) (hS : H.IsClique (S : Set V)) :
    ∃ k : Fin 36 ⊕ Fin 54, ∀ x∈S, x∈region k := by
  classical
  have hne : (S : Set V).Nonempty := by
    have hh : S.Nonempty := Finset.card_pos.mp (by omega)
    exact hh
  have hclose : ∀ x∈(S : Set V), ∀ y∈(S : Set V), potential N ends 147 x y ≤ 73 := by
    intro x hx y hy
    by_cases hxy : x=y
    · subst y; rw [potential_self]; omega
    · exact close_of_adj x y (hS hx hy hxy)
  rcases clique_localization N ends 147 73 (by decide) K edges_adj triangle_free core_unique (S : Set V) hne hclose with
    ⟨b,hb⟩|⟨e,he⟩
  · exact ⟨Sum.inl b,fun x hx => (mem_region_star b x).mpr (hb hx)⟩
  · exact ⟨Sum.inr e,fun x hx => (mem_region_edge e x).mpr (he hx)⟩

end CliqueActual


namespace CliqueActual
open CliqueOwned Finset
variable {C : Type*} [Fintype C] [DecidableEq C]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def portCount (f : V → C) (k : C → Fin 36 ⊕ Fin 54) (b : Fin 36) (s : Fin 3) : ℕ := by
  classical
  exact (armSet b s∩ownerVertices f k b).card

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def port_bound (f : V → C) (k : C → Fin 36 ⊕ Fin 54) (hv : Valid H 73 region f k)
    (hmin : ∀ (f' : V → C) (k' : C → Fin 36 ⊕ Fin 54), Valid H 73 region f' k' →
      (owned k).card ≤ (owned k').card) (b : Fin 36) (s : Fin 3) : portCount f k b s ≤ 72 := by
  classical
  have hh := normalized_arm_bound H 73 region f k hv hmin b (CliqueCoreData.portEdge b s).1 (armData b s)
  have heq : ((armData b s).arm.filter (fun x => k (f x)=Sum.inl b))=
      armSet b s∩ownerVertices f k b := by
    ext x
    simp [armData,ownerVertices]
  rw [heq] at hh
  exact Nat.le_of_lt_succ hh

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def owned_ports_card (f : V → C) (k : C → Fin 36 ⊕ Fin 54) (hv : Valid H 73 region f k)
    (b : Fin 36) : (ownerVertices f k b).card=1+portCount f k b 0+portCount f k b 1+portCount f k b 2 := by
  apply owner_star_card H 73 region f k hv b (Sum.inl b) (armSet b)
  · exact center_forced b
  · exact region_star_repr b
  · intro s hs
    obtain ⟨i,hi⟩ := (mem_armSet b s _).mp hs
    exact arm_ne_center b b s i hi.symm
  · exact armSet_disjoint b

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def port_sums (f : V → C) (k : C → Fin 36 ⊕ Fin 54) (hv : Valid H 73 region f k)
    (hb : ∀ b s, portCount f k b s ≤ 72) (b : Fin 36) :
    portCount f k b 0+portCount f k b 1+portCount f k b 2=72 ∨
    portCount f k b 0+portCount f k b 1+portCount f k b 2=145 := by
  have hcard := owner_card H 73 region f k hv b
  rw [owned_ports_card f k hv b] at hcard
  have h0 := hb b 0
  have h1 := hb b 1
  have h2 := hb b 2
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def ownedArmIndices (f : V → C) (k : C → Fin 36 ⊕ Fin 54)
    (b : Fin 36) (s : Fin 3) : Finset (Fin 73) := by
  classical
  exact univ.filter (fun i => k (f (arm b s i))=Sum.inl b)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def ownedArmIndices_card (f : V → C) (k : C → Fin 36 ⊕ Fin 54) (b : Fin 36) (s : Fin 3) :
    (ownedArmIndices f k b s).card=portCount f k b s := by
  classical
  have heq : (ownedArmIndices f k b s).image (arm b s)=armSet b s∩ownerVertices f k b := by
    ext x
    simp only [ownedArmIndices,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_inter,ownerVertices]
    rw [mem_armSet]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,rfl⟩,hi⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩; exact ⟨i,hi,rfl⟩
  have hi : Function.Injective (arm b s) := by
    intro i j hh
    have hp : (s,i)=(s,j) := arm_injective b hh
    exact congrArg Prod.snd hp
  have hh := congrArg Finset.card heq
  rw [Finset.card_image_of_injective _ hi] at hh
  exact hh

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def high_port_max (f : V → C) (k : C → Fin 36 ⊕ Fin 54) (hv : Valid H 73 region f k)
    (hb : ∀ b s, portCount f k b s ≤ 72) (b : Fin 36)
    (hs : portCount f k b 0+portCount f k b 1+portCount f k b 2=145) :
    ∃ s : Fin 3, portCount f k b s=72 := by
  classical
  by_contra hn
  have hsmall : ∀ s, portCount f k b s ≤ 71 := by
    intro s
    have hh := hb b s
    have hne : portCount f k b s≠72 := by intro h; exact hn ⟨s,h⟩
    omega
  have h0 := hsmall 0
  have h1 := hsmall 1
  have h2 := hsmall 2
  have hpositive : ∀ s, 0 < portCount f k b s := by intro s; fin_cases s <;> dsimp only [Fin.reduceFinMk] at * <;> omega
  have hpairs : ∀ s t : Fin 3, s≠t → 73 < portCount f k b s+portCount f k b t := by
    intro s t hst
    fin_cases s <;> fin_cases t <;> dsimp only [Fin.reduceFinMk] at * <;> omega
  have hchoose : ∀ s : Fin 3, ∃ i∈ownedArmIndices f k b s, portCount f k b s ≤ i.val+1 := by
    intro s
    have hcard := ownedArmIndices_card f k b s
    have hne : (ownedArmIndices f k b s).Nonempty := Finset.card_pos.mp (by rw [hcard]; exact hpositive s)
    obtain ⟨i,hi,hlarge⟩ := large_depth (ownedArmIndices f k b s) hne
    exact ⟨i,hi,by rw [hcard] at hlarge; exact hlarge⟩
  choose idx hidx hdepth using hchoose
  have hlabel : ∀ s, f (arm b s (idx s))∈ownerLabels k b := by
    intro s
    have hh := hidx s
    simpa [ownedArmIndices,ownerLabels] using hh
  let labels : Fin 3 → {c // c∈ownerLabels k b} := fun s => ⟨f (arm b s (idx s)),hlabel s⟩
  have hinj : Function.Injective labels := by
    intro s t hst
    by_contra hne
    have hvertices : arm b s (idx s)≠arm b t (idx t) := by
      intro hh
      have hp : (s,idx s)=(t,idx t) := arm_injective b hh
      exact hne (congrArg Prod.fst hp)
    have ha : H.Adj (arm b s (idx s)) (arm b t (idx t)) :=
      hv.clique _ _ (congrArg Subtype.val hst) hvertices
    have hfar : 73 < (idx s).val+1+((idx t).val+1) := by
      have hp := hpairs s t hne
      have hs := hdepth s
      have ht := hdepth t
      omega
    exact different_arms_far b s t hne (idx s) (idx t) hfar ha
  have hcount := Fintype.card_le_of_injective labels hinj
  have hcard := owner_card H 73 region f k hv b
  rw [owned_ports_card f k hv b] at hcard
  simp only [Fintype.card_fin,Fintype.card_coe] at hcount
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def tagVertices (f : V → C) (k : C → Fin 36 ⊕ Fin 54)
    (q : Fin 36 ⊕ Fin 54) : Finset V := by
  classical
  exact univ.filter (fun x => k (f x)=q)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def tag_card (f : V → C) (k : C → Fin 36 ⊕ Fin 54) (hv : Valid H 73 region f k)
    (q : Fin 36 ⊕ Fin 54) :
    ∃ m : ℕ, (tagVertices f k q).card=73*m := by
  classical
  let labels := univ.filter (fun c => k c=q)
  have hh := Finset.sum_card_fiberwise_eq_card_filter (univ : Finset V) labels f
  change (∑ c∈labels, (fiber f c).card)=_ at hh
  simp_rw [hv.cards] at hh
  refine ⟨labels.card,?_⟩
  simpa [tagVertices,labels,Nat.mul_comm] using hh.symm

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def tags_disjoint (f : V → C) (k : C → Fin 36 ⊕ Fin 54)
    (q t : Fin 36 ⊕ Fin 54) (hne : q≠t) :
    Disjoint (tagVertices f k q) (tagVertices f k t) := by
  classical
  apply Finset.disjoint_left.mpr
  intro x hq ht
  have hq' := (Finset.mem_filter.mp hq).2
  have ht' := (Finset.mem_filter.mp ht).2
  exact hne (hq'.symm.trans ht')

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def edge_region_card (e : Fin 54) : (region (Sum.inr e)).card=N e := by
  classical
  let emb : Fin (N e) → V := fun i => Sum.inr ⟨e,i⟩
  have hi : Function.Injective emb := by
    intro i j hh
    exact eq_of_heq ((Sigma.mk.inj_iff.mp (Sum.inr.inj hh)).2)
  have heq : region (Sum.inr e)=univ.image emb := by
    ext x
    rw [mem_region_edge]
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨i,rfl⟩
  rw [heq,Finset.card_image_of_injective _ hi]
  simp

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def edgeArm_subset (e : Fin 54) (t : Fin 2) :
    armSet (CliqueCoreData.ends e t) (CliqueCoreData.inc (e,t)).2⊆region (Sum.inr e) := by
  classical
  intro x hx
  obtain ⟨i,rfl⟩ := (mem_armSet _ _ x).mp hx
  apply (mem_region_edge e _).mpr
  have hport : CliqueCoreData.portEdge (CliqueCoreData.ends e t)
      (CliqueCoreData.inc (e,t)).2=(e,t) := CliqueCoreData.portEdge_inc (e,t)
  refine ⟨armIndex e t i,?_⟩
  exact congrArg (fun q : Fin 54 × Fin 2 =>
    (Sum.inr ⟨q.1,armIndex q.1 q.2 i⟩ : V)) hport

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def edge_star_overlap (e : Fin 54) (b : Fin 36) (x : V)
    (he : x∈region (Sum.inr e)) (hb : x∈region (Sum.inl b)) :
    ∃ t : Fin 2, CliqueCoreData.ends e t=b ∧ x∈armSet b (CliqueCoreData.inc (e,t)).2 := by
  classical
  obtain ⟨j,rfl⟩ := (mem_region_edge e x).mp he
  rcases (star_representation b (Sum.inr ⟨e,j⟩)).mp ((mem_region_star b _).mp hb) with hh|⟨s,i,hx⟩
  · cases hh
  · have hedge : e=(CliqueCoreData.portEdge b s).1 := congrArg Sigma.fst (Sum.inr.inj hx)
    let t := (CliqueCoreData.portEdge b s).2
    have hinc : CliqueCoreData.inc (e,t)=(b,s) := by
      rw [hedge]
      exact CliqueCoreData.inc_portEdge b s
    have hend : CliqueCoreData.ends e t=b := congrArg Prod.fst hinc
    refine ⟨t,hend,?_⟩
    have hslot : (CliqueCoreData.inc (e,t)).2=s := congrArg Prod.snd hinc
    rw [hslot]
    exact (mem_armSet b s _).mpr ⟨i,hx⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def edge_ports_count (f : V → C) (k : C → Fin 36 ⊕ Fin 54) (hv : Valid H 73 region f k)
    (e : Fin 54) : ∃ m : ℕ,
    N e=portCount f k (CliqueCoreData.ends e 0) (CliqueCoreData.inc (e,0)).2+
      portCount f k (CliqueCoreData.ends e 1) (CliqueCoreData.inc (e,1)).2+73*m := by
  classical
  let b0 := CliqueCoreData.ends e 0
  let b1 := CliqueCoreData.ends e 1
  let s0 := (CliqueCoreData.inc (e,0)).2
  let s1 := (CliqueCoreData.inc (e,1)).2
  let U0 := armSet b0 s0∩ownerVertices f k b0
  let U1 := armSet b1 s1∩ownerVertices f k b1
  let W := tagVertices f k (Sum.inr e)
  have hrepr : region (Sum.inr e)=(U0∪U1)∪W := by
    ext x
    constructor
    · intro hx
      cases hkx : k (f x) with
      | inl b =>
        have hstar : x∈region (Sum.inl b) := hkx ▸ hv.region_mem x
        obtain ⟨t,ht,harm⟩ := edge_star_overlap e b x hx hstar
        have howner : x∈ownerVertices f k b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkx⟩
        fin_cases t
        · apply Finset.mem_union.mpr; left
          apply Finset.mem_union.mpr; left
          have h00 : b0=b := ht
          have harm0 : x∈armSet b s0 := harm
          exact Finset.mem_inter.mpr ⟨h00.symm ▸ harm0,h00.symm ▸ howner⟩
        · apply Finset.mem_union.mpr; left
          apply Finset.mem_union.mpr; right
          have h11 : b1=b := ht
          have harm1 : x∈armSet b s1 := harm
          exact Finset.mem_inter.mpr ⟨h11.symm ▸ harm1,h11.symm ▸ howner⟩
      | inr a =>
        have ha : x∈region (Sum.inr a) := hkx ▸ hv.region_mem x
        obtain ⟨i,rfl⟩ := (mem_region_edge e x).mp hx
        obtain ⟨j,hj⟩ := (mem_region_edge a _).mp ha
        have hea : e=a := congrArg Sigma.fst (Sum.inr.inj hj)
        subst a
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hkx⟩))
    · intro hx
      rcases Finset.mem_union.mp hx with hx|hx
      · rcases Finset.mem_union.mp hx with hx|hx
        · exact edgeArm_subset e 0 (Finset.mem_inter.mp hx).1
        · exact edgeArm_subset e 1 (Finset.mem_inter.mp hx).1
      · have hkx := (Finset.mem_filter.mp hx).2
        exact hkx ▸ hv.region_mem x
  have h01 : Disjoint U0 U1 := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
    have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
    exact edge_ne e (Sum.inl.inj (h0.symm.trans h1))
  have h0w : Disjoint U0 W := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
    have h1 := (Finset.mem_filter.mp hy).2
    have hh := h0.symm.trans h1
    cases hh
  have h1w : Disjoint U1 W := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
    have h1 := (Finset.mem_filter.mp hy).2
    have hh := h0.symm.trans h1
    cases hh
  obtain ⟨m,hm⟩ := tag_card f k hv (Sum.inr e)
  have hc := congrArg Finset.card hrepr
  rw [edge_region_card,Finset.card_union_of_disjoint (disjoint_union_left.mpr ⟨h0w,h1w⟩),
    Finset.card_union_of_disjoint h01] at hc
  exact ⟨m,by change _=_+_+_ at hc; rw [hm] at hc; exact hc⟩

end CliqueActual


namespace CliqueActual
open CliqueOwned CliquePortObstruction
variable {C : Type*} [Fintype C] [DecidableEq C]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def model_of_valid (f : V → C) (k : C → Fin 36 ⊕ Fin 54) (hv : Valid H 73 region f k)
    (hmin : ∀ (f' : V → C) (k' : C → Fin 36 ⊕ Fin 54), Valid H 73 region f' k' →
      (owned k).card ≤ (owned k').card) : Model (portCount f k) := by
  classical
  have hb := port_bound f k hv hmin
  refine ⟨hb,port_sums f k hv hb,high_port_max f k hv hb,?_,?_⟩
  · intro e
    obtain ⟨m,hm⟩ := edge_ports_count f k hv e.castSucc
    change N e.castSucc=leftPort (portCount f k) e.castSucc+rightPort (portCount f k) e.castSucc+73*m at hm
    have hne : e.castSucc≠Fin.last 53 := by
      intro hh
      have hv := congrArg Fin.val hh
      have he := e.isLt
      simp only [Fin.val_castSucc,Fin.val_last] at hv
      omega
    rw [N,if_neg hne] at hm
    have hleft : leftPort (portCount f k) e.castSucc ≤ 72 := hb _ _
    have hright : rightPort (portCount f k) e.castSucc ≤ 72 := hb _ _
    have hmcase : m=1 ∨ m=2 := by omega
    rcases hmcase with hmcase|hmcase <;> omega
  · obtain ⟨m,hm⟩ := edge_ports_count f k hv (Fin.last 53)
    change N (Fin.last 53)=leftPort (portCount f k) (Fin.last 53)+rightPort (portCount f k) (Fin.last 53)+73*m at hm
    rw [N,if_pos rfl] at hm
    have hleft : leftPort (portCount f k) (Fin.last 53) ≤ 72 := hb _ _
    have hright : rightPort (portCount f k) (Fin.last 53) ≤ 72 := hb _ _
    have hmcase : m=1 ∨ m=2 := by omega
    rcases hmcase with hmcase|hmcase <;> omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def no_valid (f : V → C) (k : C → Fin 36 ⊕ Fin 54) (hv : Valid H 73 region f k) : False := by
  classical
  obtain ⟨f',k',hv',hmin⟩ := exists_minimal H 73 region f k hv
  exact CliquePoleLink.no_model (portCount f' k') (model_of_valid f' k' hv' hmin)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def no_coloring (f : V → C) (hcard : ∀ c, (fiber f c).card=73)
    (hclique : ∀ x y, f x=f y → x≠y → H.Adj x y) : False := by
  classical
  have hregions : ∀ c : C, ∃ q : Fin 36 ⊕ Fin 54, ∀ x∈fiber f c, x∈region q := by
    intro c
    apply clique_region (fiber f c) (hcard c)
    intro x hx y hy hne
    exact hclique x y ((mem_fiber.mp hx).trans (mem_fiber.mp hy).symm) hne
  choose k hk using hregions
  exact no_valid f k ⟨hcard,hclique,fun x => hk (f x) x (mem_fiber.mpr rfl)⟩

end CliqueActual


namespace CliqueCoreRanks
open CliqueCoreData

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def allowed (m : Fin 91) (v : Fin 36) : Prop :=
  ¬(1 ≤ m.val ∧ m.val ≤ 36 ∧ v.val+1=m.val)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def goodEdge (m : Fin 91) (e : Fin 54) : Prop := ¬(37 ≤ m.val ∧ e.val+37=m.val)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def root (m : Fin 91) : Fin 36 := if m.val=1 then 1 else 0
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def graph (m : Fin 91) : SimpleGraph (Fin 36) :=
  SimpleGraph.fromRel (fun a c => ∃ e : Fin 54, goodEdge m e ∧ ends e 0=a ∧ ends e 1=c)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
instance (m : Fin 91) (v : Fin 36) : Decidable (allowed m v) := by unfold allowed; infer_instance
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
instance (m : Fin 91) (e : Fin 54) : Decidable (goodEdge m e) := by unfold goodEdge; infer_instance
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
instance (m : Fin 91) : DecidableRel (graph m).Adj := by unfold graph; infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def rank : Fin 91 → Fin 36 → ℕ :=
  ![![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 0, 1, 2, 2, 3, 1, 2, 2, 10, 9, 8, 7, 7, 9, 8, 8, 8, 3, 4, 5, 6, 6, 4, 5, 5, 5, 3, 4, 5, 6, 6, 4, 5, 5, 5], ![0, 0, 3, 3, 3, 1, 3, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 0, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 0, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 8, 7, 6, 5, 8, 7, 7, 7, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 0, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 8, 7, 6, 5, 8, 7, 7, 7, 6], ![0, 1, 2, 3, 3, 0, 2, 3, 3, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 0, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 0, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 0, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 0, 10, 9, 8, 8, 10, 9, 9, 9, 4, 5, 6, 7, 7, 5, 6, 6, 6, 4, 5, 6, 7, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 0, 4, 4, 4, 2, 4, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 0, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 0, 4, 2, 3, 3, 3, 4, 5, 6, 7, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 0, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 7, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 0, 3, 4, 4, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 0, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 0, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 0, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 0, 7, 6, 5, 8, 7, 7, 7, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 0, 6, 5, 7, 5, 7, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 0, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 0, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 0, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 0, 6, 7, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 0, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 0, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 0, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 0, 7, 6, 5, 8, 7, 7, 7, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 0, 6, 5, 7, 5, 7, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 0, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 0, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 0, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 0, 6, 7, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 0, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 0, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 0], ![0, 1, 2, 3, 3, 4, 2, 3, 3, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 3, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 3, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 3, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 3, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 5, 4, 4, 4, 2, 4, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 5, 3, 4, 4, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 4, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 4, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 4, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 4, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 7, 6, 5, 7, 5, 7, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 7, 6, 7, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 7, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 7, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 7, 6, 5, 7, 5, 7, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 7, 6, 7, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 7, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 7, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 11, 10, 9, 8, 8, 10, 9, 9, 9, 4, 5, 6, 7, 7, 5, 6, 6, 6, 4, 5, 6, 7, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 8, 7, 6, 5, 8, 7, 7, 7, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 8, 7, 6, 5, 8, 7, 7, 7, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 7, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 7, 7, 5, 6, 6, 6], ![0, 1, 2, 3, 3, 1, 2, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6], ![0, 4, 3, 3, 3, 1, 3, 2, 2, 1, 2, 3, 4, 4, 2, 3, 3, 3, 4, 5, 6, 5, 7, 5, 6, 6, 6, 4, 5, 6, 5, 7, 5, 6, 6, 6]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def parent : Fin 91 → Fin 36 → Fin 36 :=
  ![![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![1, 1, 1, 2, 6, 7, 1, 2, 6, 10, 11, 12, 21, 30, 17, 13, 13, 12, 3, 18, 19, 20, 24, 18, 19, 23, 23, 4, 27, 28, 29, 33, 27, 28, 32, 32], ![0, 0, 7, 8, 7, 0, 8, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 0, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 0, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 19, 20, 21, 12, 31, 26, 26, 20, 21, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 0, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 28, 29, 30, 13, 22, 35, 35, 29, 30], ![0, 0, 1, 2, 6, 0, 1, 2, 6, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 21, 12, 24, 18, 19, 23, 21, 4, 27, 30, 13, 33, 27, 28, 32, 30], ![0, 0, 1, 8, 7, 0, 0, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 6, 0, 1, 0, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 30, 13, 33, 27, 28, 32, 30], ![0, 0, 1, 2, 7, 0, 1, 5, 0, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 21, 12, 24, 18, 19, 23, 21, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 15, 12, 21, 30, 16, 13, 13, 12, 3, 18, 19, 20, 24, 18, 19, 23, 23, 4, 27, 28, 29, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 0, 16, 17, 16, 9, 17, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 0, 17, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 0, 15, 9, 10, 14, 14, 3, 18, 19, 20, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 0, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 29, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 0, 10, 11, 15, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 16, 9, 0, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 0, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 0, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 0, 20, 21, 12, 31, 26, 26, 20, 21, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 0, 21, 12, 25, 18, 26, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 0, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 0, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 0, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 0, 19, 20, 21, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 25, 18, 0, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 0, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 0, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 0, 29, 30, 13, 22, 35, 35, 29, 30], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 0, 30, 13, 34, 27, 35, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 0, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 0, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 0, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 0, 28, 29, 30], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 34, 27, 0, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 0, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 0], ![0, 0, 1, 2, 6, 7, 1, 2, 6, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 21, 12, 24, 18, 19, 23, 21, 4, 27, 30, 13, 33, 27, 28, 32, 30], ![0, 0, 7, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 8, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 2, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 21, 12, 24, 18, 19, 23, 21, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 6, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 30, 13, 33, 27, 28, 32, 30], ![0, 0, 1, 8, 6, 0, 1, 2, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 30, 13, 33, 27, 28, 32, 30], ![0, 0, 1, 2, 7, 0, 1, 5, 6, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 21, 12, 24, 18, 19, 23, 21, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 11, 16, 17, 16, 9, 17, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 16, 10, 11, 15, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 16, 17, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 16, 9, 17, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 17, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 16, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 11, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 15, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 20, 21, 12, 25, 18, 26, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 26, 19, 20, 21, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 21, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 25, 18, 26, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 25, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 20, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 21, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 29, 30, 13, 34, 27, 35, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 35, 28, 29, 30], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 30, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 34, 27, 35, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 34, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 29, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 30], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 10, 15, 12, 21, 30, 16, 13, 13, 12, 3, 18, 19, 20, 24, 18, 19, 23, 23, 4, 27, 28, 29, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 19, 20, 21, 12, 31, 26, 26, 20, 21, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 28, 29, 30, 13, 22, 35, 35, 29, 30], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 20, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 29, 33, 27, 28, 32, 32], ![0, 0, 1, 8, 7, 0, 1, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32], ![0, 2, 7, 8, 7, 0, 8, 5, 5, 0, 9, 10, 11, 15, 9, 10, 14, 14, 3, 18, 19, 12, 24, 18, 19, 23, 23, 4, 27, 28, 13, 33, 27, 28, 32, 32]]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def root_allowed : ∀ m, allowed m (root m) := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def parentEdge (m : Fin 91) (v : Fin 36) : Fin 54 :=
  if v < parent m v then edgeIndex v (parent m v) else edgeIndex (parent m v) v

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_0 : ∀ v, allowed 0 v → v≠root 0 → allowed 0 (parent 0 v) ∧ goodEdge 0 (parentEdge 0 v) ∧ ((ends (parentEdge 0 v) 0=v ∧ ends (parentEdge 0 v) 1=parent 0 v) ∨ (ends (parentEdge 0 v) 0=parent 0 v ∧ ends (parentEdge 0 v) 1=v)) ∧ rank 0 (parent 0 v) < rank 0 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_1 : ∀ v, allowed 1 v → v≠root 1 → allowed 1 (parent 1 v) ∧ goodEdge 1 (parentEdge 1 v) ∧ ((ends (parentEdge 1 v) 0=v ∧ ends (parentEdge 1 v) 1=parent 1 v) ∨ (ends (parentEdge 1 v) 0=parent 1 v ∧ ends (parentEdge 1 v) 1=v)) ∧ rank 1 (parent 1 v) < rank 1 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_2 : ∀ v, allowed 2 v → v≠root 2 → allowed 2 (parent 2 v) ∧ goodEdge 2 (parentEdge 2 v) ∧ ((ends (parentEdge 2 v) 0=v ∧ ends (parentEdge 2 v) 1=parent 2 v) ∨ (ends (parentEdge 2 v) 0=parent 2 v ∧ ends (parentEdge 2 v) 1=v)) ∧ rank 2 (parent 2 v) < rank 2 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_3 : ∀ v, allowed 3 v → v≠root 3 → allowed 3 (parent 3 v) ∧ goodEdge 3 (parentEdge 3 v) ∧ ((ends (parentEdge 3 v) 0=v ∧ ends (parentEdge 3 v) 1=parent 3 v) ∨ (ends (parentEdge 3 v) 0=parent 3 v ∧ ends (parentEdge 3 v) 1=v)) ∧ rank 3 (parent 3 v) < rank 3 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_4 : ∀ v, allowed 4 v → v≠root 4 → allowed 4 (parent 4 v) ∧ goodEdge 4 (parentEdge 4 v) ∧ ((ends (parentEdge 4 v) 0=v ∧ ends (parentEdge 4 v) 1=parent 4 v) ∨ (ends (parentEdge 4 v) 0=parent 4 v ∧ ends (parentEdge 4 v) 1=v)) ∧ rank 4 (parent 4 v) < rank 4 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_5 : ∀ v, allowed 5 v → v≠root 5 → allowed 5 (parent 5 v) ∧ goodEdge 5 (parentEdge 5 v) ∧ ((ends (parentEdge 5 v) 0=v ∧ ends (parentEdge 5 v) 1=parent 5 v) ∨ (ends (parentEdge 5 v) 0=parent 5 v ∧ ends (parentEdge 5 v) 1=v)) ∧ rank 5 (parent 5 v) < rank 5 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_6 : ∀ v, allowed 6 v → v≠root 6 → allowed 6 (parent 6 v) ∧ goodEdge 6 (parentEdge 6 v) ∧ ((ends (parentEdge 6 v) 0=v ∧ ends (parentEdge 6 v) 1=parent 6 v) ∨ (ends (parentEdge 6 v) 0=parent 6 v ∧ ends (parentEdge 6 v) 1=v)) ∧ rank 6 (parent 6 v) < rank 6 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_7 : ∀ v, allowed 7 v → v≠root 7 → allowed 7 (parent 7 v) ∧ goodEdge 7 (parentEdge 7 v) ∧ ((ends (parentEdge 7 v) 0=v ∧ ends (parentEdge 7 v) 1=parent 7 v) ∨ (ends (parentEdge 7 v) 0=parent 7 v ∧ ends (parentEdge 7 v) 1=v)) ∧ rank 7 (parent 7 v) < rank 7 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_8 : ∀ v, allowed 8 v → v≠root 8 → allowed 8 (parent 8 v) ∧ goodEdge 8 (parentEdge 8 v) ∧ ((ends (parentEdge 8 v) 0=v ∧ ends (parentEdge 8 v) 1=parent 8 v) ∨ (ends (parentEdge 8 v) 0=parent 8 v ∧ ends (parentEdge 8 v) 1=v)) ∧ rank 8 (parent 8 v) < rank 8 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_9 : ∀ v, allowed 9 v → v≠root 9 → allowed 9 (parent 9 v) ∧ goodEdge 9 (parentEdge 9 v) ∧ ((ends (parentEdge 9 v) 0=v ∧ ends (parentEdge 9 v) 1=parent 9 v) ∨ (ends (parentEdge 9 v) 0=parent 9 v ∧ ends (parentEdge 9 v) 1=v)) ∧ rank 9 (parent 9 v) < rank 9 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_10 : ∀ v, allowed 10 v → v≠root 10 → allowed 10 (parent 10 v) ∧ goodEdge 10 (parentEdge 10 v) ∧ ((ends (parentEdge 10 v) 0=v ∧ ends (parentEdge 10 v) 1=parent 10 v) ∨ (ends (parentEdge 10 v) 0=parent 10 v ∧ ends (parentEdge 10 v) 1=v)) ∧ rank 10 (parent 10 v) < rank 10 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_11 : ∀ v, allowed 11 v → v≠root 11 → allowed 11 (parent 11 v) ∧ goodEdge 11 (parentEdge 11 v) ∧ ((ends (parentEdge 11 v) 0=v ∧ ends (parentEdge 11 v) 1=parent 11 v) ∨ (ends (parentEdge 11 v) 0=parent 11 v ∧ ends (parentEdge 11 v) 1=v)) ∧ rank 11 (parent 11 v) < rank 11 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_12 : ∀ v, allowed 12 v → v≠root 12 → allowed 12 (parent 12 v) ∧ goodEdge 12 (parentEdge 12 v) ∧ ((ends (parentEdge 12 v) 0=v ∧ ends (parentEdge 12 v) 1=parent 12 v) ∨ (ends (parentEdge 12 v) 0=parent 12 v ∧ ends (parentEdge 12 v) 1=v)) ∧ rank 12 (parent 12 v) < rank 12 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_13 : ∀ v, allowed 13 v → v≠root 13 → allowed 13 (parent 13 v) ∧ goodEdge 13 (parentEdge 13 v) ∧ ((ends (parentEdge 13 v) 0=v ∧ ends (parentEdge 13 v) 1=parent 13 v) ∨ (ends (parentEdge 13 v) 0=parent 13 v ∧ ends (parentEdge 13 v) 1=v)) ∧ rank 13 (parent 13 v) < rank 13 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_14 : ∀ v, allowed 14 v → v≠root 14 → allowed 14 (parent 14 v) ∧ goodEdge 14 (parentEdge 14 v) ∧ ((ends (parentEdge 14 v) 0=v ∧ ends (parentEdge 14 v) 1=parent 14 v) ∨ (ends (parentEdge 14 v) 0=parent 14 v ∧ ends (parentEdge 14 v) 1=v)) ∧ rank 14 (parent 14 v) < rank 14 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_15 : ∀ v, allowed 15 v → v≠root 15 → allowed 15 (parent 15 v) ∧ goodEdge 15 (parentEdge 15 v) ∧ ((ends (parentEdge 15 v) 0=v ∧ ends (parentEdge 15 v) 1=parent 15 v) ∨ (ends (parentEdge 15 v) 0=parent 15 v ∧ ends (parentEdge 15 v) 1=v)) ∧ rank 15 (parent 15 v) < rank 15 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_16 : ∀ v, allowed 16 v → v≠root 16 → allowed 16 (parent 16 v) ∧ goodEdge 16 (parentEdge 16 v) ∧ ((ends (parentEdge 16 v) 0=v ∧ ends (parentEdge 16 v) 1=parent 16 v) ∨ (ends (parentEdge 16 v) 0=parent 16 v ∧ ends (parentEdge 16 v) 1=v)) ∧ rank 16 (parent 16 v) < rank 16 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_17 : ∀ v, allowed 17 v → v≠root 17 → allowed 17 (parent 17 v) ∧ goodEdge 17 (parentEdge 17 v) ∧ ((ends (parentEdge 17 v) 0=v ∧ ends (parentEdge 17 v) 1=parent 17 v) ∨ (ends (parentEdge 17 v) 0=parent 17 v ∧ ends (parentEdge 17 v) 1=v)) ∧ rank 17 (parent 17 v) < rank 17 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_18 : ∀ v, allowed 18 v → v≠root 18 → allowed 18 (parent 18 v) ∧ goodEdge 18 (parentEdge 18 v) ∧ ((ends (parentEdge 18 v) 0=v ∧ ends (parentEdge 18 v) 1=parent 18 v) ∨ (ends (parentEdge 18 v) 0=parent 18 v ∧ ends (parentEdge 18 v) 1=v)) ∧ rank 18 (parent 18 v) < rank 18 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_19 : ∀ v, allowed 19 v → v≠root 19 → allowed 19 (parent 19 v) ∧ goodEdge 19 (parentEdge 19 v) ∧ ((ends (parentEdge 19 v) 0=v ∧ ends (parentEdge 19 v) 1=parent 19 v) ∨ (ends (parentEdge 19 v) 0=parent 19 v ∧ ends (parentEdge 19 v) 1=v)) ∧ rank 19 (parent 19 v) < rank 19 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_20 : ∀ v, allowed 20 v → v≠root 20 → allowed 20 (parent 20 v) ∧ goodEdge 20 (parentEdge 20 v) ∧ ((ends (parentEdge 20 v) 0=v ∧ ends (parentEdge 20 v) 1=parent 20 v) ∨ (ends (parentEdge 20 v) 0=parent 20 v ∧ ends (parentEdge 20 v) 1=v)) ∧ rank 20 (parent 20 v) < rank 20 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_21 : ∀ v, allowed 21 v → v≠root 21 → allowed 21 (parent 21 v) ∧ goodEdge 21 (parentEdge 21 v) ∧ ((ends (parentEdge 21 v) 0=v ∧ ends (parentEdge 21 v) 1=parent 21 v) ∨ (ends (parentEdge 21 v) 0=parent 21 v ∧ ends (parentEdge 21 v) 1=v)) ∧ rank 21 (parent 21 v) < rank 21 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_22 : ∀ v, allowed 22 v → v≠root 22 → allowed 22 (parent 22 v) ∧ goodEdge 22 (parentEdge 22 v) ∧ ((ends (parentEdge 22 v) 0=v ∧ ends (parentEdge 22 v) 1=parent 22 v) ∨ (ends (parentEdge 22 v) 0=parent 22 v ∧ ends (parentEdge 22 v) 1=v)) ∧ rank 22 (parent 22 v) < rank 22 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_23 : ∀ v, allowed 23 v → v≠root 23 → allowed 23 (parent 23 v) ∧ goodEdge 23 (parentEdge 23 v) ∧ ((ends (parentEdge 23 v) 0=v ∧ ends (parentEdge 23 v) 1=parent 23 v) ∨ (ends (parentEdge 23 v) 0=parent 23 v ∧ ends (parentEdge 23 v) 1=v)) ∧ rank 23 (parent 23 v) < rank 23 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_24 : ∀ v, allowed 24 v → v≠root 24 → allowed 24 (parent 24 v) ∧ goodEdge 24 (parentEdge 24 v) ∧ ((ends (parentEdge 24 v) 0=v ∧ ends (parentEdge 24 v) 1=parent 24 v) ∨ (ends (parentEdge 24 v) 0=parent 24 v ∧ ends (parentEdge 24 v) 1=v)) ∧ rank 24 (parent 24 v) < rank 24 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_25 : ∀ v, allowed 25 v → v≠root 25 → allowed 25 (parent 25 v) ∧ goodEdge 25 (parentEdge 25 v) ∧ ((ends (parentEdge 25 v) 0=v ∧ ends (parentEdge 25 v) 1=parent 25 v) ∨ (ends (parentEdge 25 v) 0=parent 25 v ∧ ends (parentEdge 25 v) 1=v)) ∧ rank 25 (parent 25 v) < rank 25 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_26 : ∀ v, allowed 26 v → v≠root 26 → allowed 26 (parent 26 v) ∧ goodEdge 26 (parentEdge 26 v) ∧ ((ends (parentEdge 26 v) 0=v ∧ ends (parentEdge 26 v) 1=parent 26 v) ∨ (ends (parentEdge 26 v) 0=parent 26 v ∧ ends (parentEdge 26 v) 1=v)) ∧ rank 26 (parent 26 v) < rank 26 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_27 : ∀ v, allowed 27 v → v≠root 27 → allowed 27 (parent 27 v) ∧ goodEdge 27 (parentEdge 27 v) ∧ ((ends (parentEdge 27 v) 0=v ∧ ends (parentEdge 27 v) 1=parent 27 v) ∨ (ends (parentEdge 27 v) 0=parent 27 v ∧ ends (parentEdge 27 v) 1=v)) ∧ rank 27 (parent 27 v) < rank 27 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_28 : ∀ v, allowed 28 v → v≠root 28 → allowed 28 (parent 28 v) ∧ goodEdge 28 (parentEdge 28 v) ∧ ((ends (parentEdge 28 v) 0=v ∧ ends (parentEdge 28 v) 1=parent 28 v) ∨ (ends (parentEdge 28 v) 0=parent 28 v ∧ ends (parentEdge 28 v) 1=v)) ∧ rank 28 (parent 28 v) < rank 28 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_29 : ∀ v, allowed 29 v → v≠root 29 → allowed 29 (parent 29 v) ∧ goodEdge 29 (parentEdge 29 v) ∧ ((ends (parentEdge 29 v) 0=v ∧ ends (parentEdge 29 v) 1=parent 29 v) ∨ (ends (parentEdge 29 v) 0=parent 29 v ∧ ends (parentEdge 29 v) 1=v)) ∧ rank 29 (parent 29 v) < rank 29 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_30 : ∀ v, allowed 30 v → v≠root 30 → allowed 30 (parent 30 v) ∧ goodEdge 30 (parentEdge 30 v) ∧ ((ends (parentEdge 30 v) 0=v ∧ ends (parentEdge 30 v) 1=parent 30 v) ∨ (ends (parentEdge 30 v) 0=parent 30 v ∧ ends (parentEdge 30 v) 1=v)) ∧ rank 30 (parent 30 v) < rank 30 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_31 : ∀ v, allowed 31 v → v≠root 31 → allowed 31 (parent 31 v) ∧ goodEdge 31 (parentEdge 31 v) ∧ ((ends (parentEdge 31 v) 0=v ∧ ends (parentEdge 31 v) 1=parent 31 v) ∨ (ends (parentEdge 31 v) 0=parent 31 v ∧ ends (parentEdge 31 v) 1=v)) ∧ rank 31 (parent 31 v) < rank 31 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_32 : ∀ v, allowed 32 v → v≠root 32 → allowed 32 (parent 32 v) ∧ goodEdge 32 (parentEdge 32 v) ∧ ((ends (parentEdge 32 v) 0=v ∧ ends (parentEdge 32 v) 1=parent 32 v) ∨ (ends (parentEdge 32 v) 0=parent 32 v ∧ ends (parentEdge 32 v) 1=v)) ∧ rank 32 (parent 32 v) < rank 32 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_33 : ∀ v, allowed 33 v → v≠root 33 → allowed 33 (parent 33 v) ∧ goodEdge 33 (parentEdge 33 v) ∧ ((ends (parentEdge 33 v) 0=v ∧ ends (parentEdge 33 v) 1=parent 33 v) ∨ (ends (parentEdge 33 v) 0=parent 33 v ∧ ends (parentEdge 33 v) 1=v)) ∧ rank 33 (parent 33 v) < rank 33 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_34 : ∀ v, allowed 34 v → v≠root 34 → allowed 34 (parent 34 v) ∧ goodEdge 34 (parentEdge 34 v) ∧ ((ends (parentEdge 34 v) 0=v ∧ ends (parentEdge 34 v) 1=parent 34 v) ∨ (ends (parentEdge 34 v) 0=parent 34 v ∧ ends (parentEdge 34 v) 1=v)) ∧ rank 34 (parent 34 v) < rank 34 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_35 : ∀ v, allowed 35 v → v≠root 35 → allowed 35 (parent 35 v) ∧ goodEdge 35 (parentEdge 35 v) ∧ ((ends (parentEdge 35 v) 0=v ∧ ends (parentEdge 35 v) 1=parent 35 v) ∨ (ends (parentEdge 35 v) 0=parent 35 v ∧ ends (parentEdge 35 v) 1=v)) ∧ rank 35 (parent 35 v) < rank 35 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_36 : ∀ v, allowed 36 v → v≠root 36 → allowed 36 (parent 36 v) ∧ goodEdge 36 (parentEdge 36 v) ∧ ((ends (parentEdge 36 v) 0=v ∧ ends (parentEdge 36 v) 1=parent 36 v) ∨ (ends (parentEdge 36 v) 0=parent 36 v ∧ ends (parentEdge 36 v) 1=v)) ∧ rank 36 (parent 36 v) < rank 36 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_37 : ∀ v, allowed 37 v → v≠root 37 → allowed 37 (parent 37 v) ∧ goodEdge 37 (parentEdge 37 v) ∧ ((ends (parentEdge 37 v) 0=v ∧ ends (parentEdge 37 v) 1=parent 37 v) ∨ (ends (parentEdge 37 v) 0=parent 37 v ∧ ends (parentEdge 37 v) 1=v)) ∧ rank 37 (parent 37 v) < rank 37 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_38 : ∀ v, allowed 38 v → v≠root 38 → allowed 38 (parent 38 v) ∧ goodEdge 38 (parentEdge 38 v) ∧ ((ends (parentEdge 38 v) 0=v ∧ ends (parentEdge 38 v) 1=parent 38 v) ∨ (ends (parentEdge 38 v) 0=parent 38 v ∧ ends (parentEdge 38 v) 1=v)) ∧ rank 38 (parent 38 v) < rank 38 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_39 : ∀ v, allowed 39 v → v≠root 39 → allowed 39 (parent 39 v) ∧ goodEdge 39 (parentEdge 39 v) ∧ ((ends (parentEdge 39 v) 0=v ∧ ends (parentEdge 39 v) 1=parent 39 v) ∨ (ends (parentEdge 39 v) 0=parent 39 v ∧ ends (parentEdge 39 v) 1=v)) ∧ rank 39 (parent 39 v) < rank 39 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_40 : ∀ v, allowed 40 v → v≠root 40 → allowed 40 (parent 40 v) ∧ goodEdge 40 (parentEdge 40 v) ∧ ((ends (parentEdge 40 v) 0=v ∧ ends (parentEdge 40 v) 1=parent 40 v) ∨ (ends (parentEdge 40 v) 0=parent 40 v ∧ ends (parentEdge 40 v) 1=v)) ∧ rank 40 (parent 40 v) < rank 40 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_41 : ∀ v, allowed 41 v → v≠root 41 → allowed 41 (parent 41 v) ∧ goodEdge 41 (parentEdge 41 v) ∧ ((ends (parentEdge 41 v) 0=v ∧ ends (parentEdge 41 v) 1=parent 41 v) ∨ (ends (parentEdge 41 v) 0=parent 41 v ∧ ends (parentEdge 41 v) 1=v)) ∧ rank 41 (parent 41 v) < rank 41 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_42 : ∀ v, allowed 42 v → v≠root 42 → allowed 42 (parent 42 v) ∧ goodEdge 42 (parentEdge 42 v) ∧ ((ends (parentEdge 42 v) 0=v ∧ ends (parentEdge 42 v) 1=parent 42 v) ∨ (ends (parentEdge 42 v) 0=parent 42 v ∧ ends (parentEdge 42 v) 1=v)) ∧ rank 42 (parent 42 v) < rank 42 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_43 : ∀ v, allowed 43 v → v≠root 43 → allowed 43 (parent 43 v) ∧ goodEdge 43 (parentEdge 43 v) ∧ ((ends (parentEdge 43 v) 0=v ∧ ends (parentEdge 43 v) 1=parent 43 v) ∨ (ends (parentEdge 43 v) 0=parent 43 v ∧ ends (parentEdge 43 v) 1=v)) ∧ rank 43 (parent 43 v) < rank 43 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_44 : ∀ v, allowed 44 v → v≠root 44 → allowed 44 (parent 44 v) ∧ goodEdge 44 (parentEdge 44 v) ∧ ((ends (parentEdge 44 v) 0=v ∧ ends (parentEdge 44 v) 1=parent 44 v) ∨ (ends (parentEdge 44 v) 0=parent 44 v ∧ ends (parentEdge 44 v) 1=v)) ∧ rank 44 (parent 44 v) < rank 44 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_45 : ∀ v, allowed 45 v → v≠root 45 → allowed 45 (parent 45 v) ∧ goodEdge 45 (parentEdge 45 v) ∧ ((ends (parentEdge 45 v) 0=v ∧ ends (parentEdge 45 v) 1=parent 45 v) ∨ (ends (parentEdge 45 v) 0=parent 45 v ∧ ends (parentEdge 45 v) 1=v)) ∧ rank 45 (parent 45 v) < rank 45 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_46 : ∀ v, allowed 46 v → v≠root 46 → allowed 46 (parent 46 v) ∧ goodEdge 46 (parentEdge 46 v) ∧ ((ends (parentEdge 46 v) 0=v ∧ ends (parentEdge 46 v) 1=parent 46 v) ∨ (ends (parentEdge 46 v) 0=parent 46 v ∧ ends (parentEdge 46 v) 1=v)) ∧ rank 46 (parent 46 v) < rank 46 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_47 : ∀ v, allowed 47 v → v≠root 47 → allowed 47 (parent 47 v) ∧ goodEdge 47 (parentEdge 47 v) ∧ ((ends (parentEdge 47 v) 0=v ∧ ends (parentEdge 47 v) 1=parent 47 v) ∨ (ends (parentEdge 47 v) 0=parent 47 v ∧ ends (parentEdge 47 v) 1=v)) ∧ rank 47 (parent 47 v) < rank 47 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_48 : ∀ v, allowed 48 v → v≠root 48 → allowed 48 (parent 48 v) ∧ goodEdge 48 (parentEdge 48 v) ∧ ((ends (parentEdge 48 v) 0=v ∧ ends (parentEdge 48 v) 1=parent 48 v) ∨ (ends (parentEdge 48 v) 0=parent 48 v ∧ ends (parentEdge 48 v) 1=v)) ∧ rank 48 (parent 48 v) < rank 48 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_49 : ∀ v, allowed 49 v → v≠root 49 → allowed 49 (parent 49 v) ∧ goodEdge 49 (parentEdge 49 v) ∧ ((ends (parentEdge 49 v) 0=v ∧ ends (parentEdge 49 v) 1=parent 49 v) ∨ (ends (parentEdge 49 v) 0=parent 49 v ∧ ends (parentEdge 49 v) 1=v)) ∧ rank 49 (parent 49 v) < rank 49 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_50 : ∀ v, allowed 50 v → v≠root 50 → allowed 50 (parent 50 v) ∧ goodEdge 50 (parentEdge 50 v) ∧ ((ends (parentEdge 50 v) 0=v ∧ ends (parentEdge 50 v) 1=parent 50 v) ∨ (ends (parentEdge 50 v) 0=parent 50 v ∧ ends (parentEdge 50 v) 1=v)) ∧ rank 50 (parent 50 v) < rank 50 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_51 : ∀ v, allowed 51 v → v≠root 51 → allowed 51 (parent 51 v) ∧ goodEdge 51 (parentEdge 51 v) ∧ ((ends (parentEdge 51 v) 0=v ∧ ends (parentEdge 51 v) 1=parent 51 v) ∨ (ends (parentEdge 51 v) 0=parent 51 v ∧ ends (parentEdge 51 v) 1=v)) ∧ rank 51 (parent 51 v) < rank 51 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_52 : ∀ v, allowed 52 v → v≠root 52 → allowed 52 (parent 52 v) ∧ goodEdge 52 (parentEdge 52 v) ∧ ((ends (parentEdge 52 v) 0=v ∧ ends (parentEdge 52 v) 1=parent 52 v) ∨ (ends (parentEdge 52 v) 0=parent 52 v ∧ ends (parentEdge 52 v) 1=v)) ∧ rank 52 (parent 52 v) < rank 52 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_53 : ∀ v, allowed 53 v → v≠root 53 → allowed 53 (parent 53 v) ∧ goodEdge 53 (parentEdge 53 v) ∧ ((ends (parentEdge 53 v) 0=v ∧ ends (parentEdge 53 v) 1=parent 53 v) ∨ (ends (parentEdge 53 v) 0=parent 53 v ∧ ends (parentEdge 53 v) 1=v)) ∧ rank 53 (parent 53 v) < rank 53 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_54 : ∀ v, allowed 54 v → v≠root 54 → allowed 54 (parent 54 v) ∧ goodEdge 54 (parentEdge 54 v) ∧ ((ends (parentEdge 54 v) 0=v ∧ ends (parentEdge 54 v) 1=parent 54 v) ∨ (ends (parentEdge 54 v) 0=parent 54 v ∧ ends (parentEdge 54 v) 1=v)) ∧ rank 54 (parent 54 v) < rank 54 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_55 : ∀ v, allowed 55 v → v≠root 55 → allowed 55 (parent 55 v) ∧ goodEdge 55 (parentEdge 55 v) ∧ ((ends (parentEdge 55 v) 0=v ∧ ends (parentEdge 55 v) 1=parent 55 v) ∨ (ends (parentEdge 55 v) 0=parent 55 v ∧ ends (parentEdge 55 v) 1=v)) ∧ rank 55 (parent 55 v) < rank 55 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_56 : ∀ v, allowed 56 v → v≠root 56 → allowed 56 (parent 56 v) ∧ goodEdge 56 (parentEdge 56 v) ∧ ((ends (parentEdge 56 v) 0=v ∧ ends (parentEdge 56 v) 1=parent 56 v) ∨ (ends (parentEdge 56 v) 0=parent 56 v ∧ ends (parentEdge 56 v) 1=v)) ∧ rank 56 (parent 56 v) < rank 56 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_57 : ∀ v, allowed 57 v → v≠root 57 → allowed 57 (parent 57 v) ∧ goodEdge 57 (parentEdge 57 v) ∧ ((ends (parentEdge 57 v) 0=v ∧ ends (parentEdge 57 v) 1=parent 57 v) ∨ (ends (parentEdge 57 v) 0=parent 57 v ∧ ends (parentEdge 57 v) 1=v)) ∧ rank 57 (parent 57 v) < rank 57 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_58 : ∀ v, allowed 58 v → v≠root 58 → allowed 58 (parent 58 v) ∧ goodEdge 58 (parentEdge 58 v) ∧ ((ends (parentEdge 58 v) 0=v ∧ ends (parentEdge 58 v) 1=parent 58 v) ∨ (ends (parentEdge 58 v) 0=parent 58 v ∧ ends (parentEdge 58 v) 1=v)) ∧ rank 58 (parent 58 v) < rank 58 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_59 : ∀ v, allowed 59 v → v≠root 59 → allowed 59 (parent 59 v) ∧ goodEdge 59 (parentEdge 59 v) ∧ ((ends (parentEdge 59 v) 0=v ∧ ends (parentEdge 59 v) 1=parent 59 v) ∨ (ends (parentEdge 59 v) 0=parent 59 v ∧ ends (parentEdge 59 v) 1=v)) ∧ rank 59 (parent 59 v) < rank 59 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_60 : ∀ v, allowed 60 v → v≠root 60 → allowed 60 (parent 60 v) ∧ goodEdge 60 (parentEdge 60 v) ∧ ((ends (parentEdge 60 v) 0=v ∧ ends (parentEdge 60 v) 1=parent 60 v) ∨ (ends (parentEdge 60 v) 0=parent 60 v ∧ ends (parentEdge 60 v) 1=v)) ∧ rank 60 (parent 60 v) < rank 60 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_61 : ∀ v, allowed 61 v → v≠root 61 → allowed 61 (parent 61 v) ∧ goodEdge 61 (parentEdge 61 v) ∧ ((ends (parentEdge 61 v) 0=v ∧ ends (parentEdge 61 v) 1=parent 61 v) ∨ (ends (parentEdge 61 v) 0=parent 61 v ∧ ends (parentEdge 61 v) 1=v)) ∧ rank 61 (parent 61 v) < rank 61 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_62 : ∀ v, allowed 62 v → v≠root 62 → allowed 62 (parent 62 v) ∧ goodEdge 62 (parentEdge 62 v) ∧ ((ends (parentEdge 62 v) 0=v ∧ ends (parentEdge 62 v) 1=parent 62 v) ∨ (ends (parentEdge 62 v) 0=parent 62 v ∧ ends (parentEdge 62 v) 1=v)) ∧ rank 62 (parent 62 v) < rank 62 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_63 : ∀ v, allowed 63 v → v≠root 63 → allowed 63 (parent 63 v) ∧ goodEdge 63 (parentEdge 63 v) ∧ ((ends (parentEdge 63 v) 0=v ∧ ends (parentEdge 63 v) 1=parent 63 v) ∨ (ends (parentEdge 63 v) 0=parent 63 v ∧ ends (parentEdge 63 v) 1=v)) ∧ rank 63 (parent 63 v) < rank 63 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_64 : ∀ v, allowed 64 v → v≠root 64 → allowed 64 (parent 64 v) ∧ goodEdge 64 (parentEdge 64 v) ∧ ((ends (parentEdge 64 v) 0=v ∧ ends (parentEdge 64 v) 1=parent 64 v) ∨ (ends (parentEdge 64 v) 0=parent 64 v ∧ ends (parentEdge 64 v) 1=v)) ∧ rank 64 (parent 64 v) < rank 64 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_65 : ∀ v, allowed 65 v → v≠root 65 → allowed 65 (parent 65 v) ∧ goodEdge 65 (parentEdge 65 v) ∧ ((ends (parentEdge 65 v) 0=v ∧ ends (parentEdge 65 v) 1=parent 65 v) ∨ (ends (parentEdge 65 v) 0=parent 65 v ∧ ends (parentEdge 65 v) 1=v)) ∧ rank 65 (parent 65 v) < rank 65 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_66 : ∀ v, allowed 66 v → v≠root 66 → allowed 66 (parent 66 v) ∧ goodEdge 66 (parentEdge 66 v) ∧ ((ends (parentEdge 66 v) 0=v ∧ ends (parentEdge 66 v) 1=parent 66 v) ∨ (ends (parentEdge 66 v) 0=parent 66 v ∧ ends (parentEdge 66 v) 1=v)) ∧ rank 66 (parent 66 v) < rank 66 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_67 : ∀ v, allowed 67 v → v≠root 67 → allowed 67 (parent 67 v) ∧ goodEdge 67 (parentEdge 67 v) ∧ ((ends (parentEdge 67 v) 0=v ∧ ends (parentEdge 67 v) 1=parent 67 v) ∨ (ends (parentEdge 67 v) 0=parent 67 v ∧ ends (parentEdge 67 v) 1=v)) ∧ rank 67 (parent 67 v) < rank 67 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_68 : ∀ v, allowed 68 v → v≠root 68 → allowed 68 (parent 68 v) ∧ goodEdge 68 (parentEdge 68 v) ∧ ((ends (parentEdge 68 v) 0=v ∧ ends (parentEdge 68 v) 1=parent 68 v) ∨ (ends (parentEdge 68 v) 0=parent 68 v ∧ ends (parentEdge 68 v) 1=v)) ∧ rank 68 (parent 68 v) < rank 68 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_69 : ∀ v, allowed 69 v → v≠root 69 → allowed 69 (parent 69 v) ∧ goodEdge 69 (parentEdge 69 v) ∧ ((ends (parentEdge 69 v) 0=v ∧ ends (parentEdge 69 v) 1=parent 69 v) ∨ (ends (parentEdge 69 v) 0=parent 69 v ∧ ends (parentEdge 69 v) 1=v)) ∧ rank 69 (parent 69 v) < rank 69 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_70 : ∀ v, allowed 70 v → v≠root 70 → allowed 70 (parent 70 v) ∧ goodEdge 70 (parentEdge 70 v) ∧ ((ends (parentEdge 70 v) 0=v ∧ ends (parentEdge 70 v) 1=parent 70 v) ∨ (ends (parentEdge 70 v) 0=parent 70 v ∧ ends (parentEdge 70 v) 1=v)) ∧ rank 70 (parent 70 v) < rank 70 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_71 : ∀ v, allowed 71 v → v≠root 71 → allowed 71 (parent 71 v) ∧ goodEdge 71 (parentEdge 71 v) ∧ ((ends (parentEdge 71 v) 0=v ∧ ends (parentEdge 71 v) 1=parent 71 v) ∨ (ends (parentEdge 71 v) 0=parent 71 v ∧ ends (parentEdge 71 v) 1=v)) ∧ rank 71 (parent 71 v) < rank 71 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_72 : ∀ v, allowed 72 v → v≠root 72 → allowed 72 (parent 72 v) ∧ goodEdge 72 (parentEdge 72 v) ∧ ((ends (parentEdge 72 v) 0=v ∧ ends (parentEdge 72 v) 1=parent 72 v) ∨ (ends (parentEdge 72 v) 0=parent 72 v ∧ ends (parentEdge 72 v) 1=v)) ∧ rank 72 (parent 72 v) < rank 72 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_73 : ∀ v, allowed 73 v → v≠root 73 → allowed 73 (parent 73 v) ∧ goodEdge 73 (parentEdge 73 v) ∧ ((ends (parentEdge 73 v) 0=v ∧ ends (parentEdge 73 v) 1=parent 73 v) ∨ (ends (parentEdge 73 v) 0=parent 73 v ∧ ends (parentEdge 73 v) 1=v)) ∧ rank 73 (parent 73 v) < rank 73 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_74 : ∀ v, allowed 74 v → v≠root 74 → allowed 74 (parent 74 v) ∧ goodEdge 74 (parentEdge 74 v) ∧ ((ends (parentEdge 74 v) 0=v ∧ ends (parentEdge 74 v) 1=parent 74 v) ∨ (ends (parentEdge 74 v) 0=parent 74 v ∧ ends (parentEdge 74 v) 1=v)) ∧ rank 74 (parent 74 v) < rank 74 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_75 : ∀ v, allowed 75 v → v≠root 75 → allowed 75 (parent 75 v) ∧ goodEdge 75 (parentEdge 75 v) ∧ ((ends (parentEdge 75 v) 0=v ∧ ends (parentEdge 75 v) 1=parent 75 v) ∨ (ends (parentEdge 75 v) 0=parent 75 v ∧ ends (parentEdge 75 v) 1=v)) ∧ rank 75 (parent 75 v) < rank 75 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_76 : ∀ v, allowed 76 v → v≠root 76 → allowed 76 (parent 76 v) ∧ goodEdge 76 (parentEdge 76 v) ∧ ((ends (parentEdge 76 v) 0=v ∧ ends (parentEdge 76 v) 1=parent 76 v) ∨ (ends (parentEdge 76 v) 0=parent 76 v ∧ ends (parentEdge 76 v) 1=v)) ∧ rank 76 (parent 76 v) < rank 76 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_77 : ∀ v, allowed 77 v → v≠root 77 → allowed 77 (parent 77 v) ∧ goodEdge 77 (parentEdge 77 v) ∧ ((ends (parentEdge 77 v) 0=v ∧ ends (parentEdge 77 v) 1=parent 77 v) ∨ (ends (parentEdge 77 v) 0=parent 77 v ∧ ends (parentEdge 77 v) 1=v)) ∧ rank 77 (parent 77 v) < rank 77 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_78 : ∀ v, allowed 78 v → v≠root 78 → allowed 78 (parent 78 v) ∧ goodEdge 78 (parentEdge 78 v) ∧ ((ends (parentEdge 78 v) 0=v ∧ ends (parentEdge 78 v) 1=parent 78 v) ∨ (ends (parentEdge 78 v) 0=parent 78 v ∧ ends (parentEdge 78 v) 1=v)) ∧ rank 78 (parent 78 v) < rank 78 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_79 : ∀ v, allowed 79 v → v≠root 79 → allowed 79 (parent 79 v) ∧ goodEdge 79 (parentEdge 79 v) ∧ ((ends (parentEdge 79 v) 0=v ∧ ends (parentEdge 79 v) 1=parent 79 v) ∨ (ends (parentEdge 79 v) 0=parent 79 v ∧ ends (parentEdge 79 v) 1=v)) ∧ rank 79 (parent 79 v) < rank 79 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_80 : ∀ v, allowed 80 v → v≠root 80 → allowed 80 (parent 80 v) ∧ goodEdge 80 (parentEdge 80 v) ∧ ((ends (parentEdge 80 v) 0=v ∧ ends (parentEdge 80 v) 1=parent 80 v) ∨ (ends (parentEdge 80 v) 0=parent 80 v ∧ ends (parentEdge 80 v) 1=v)) ∧ rank 80 (parent 80 v) < rank 80 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_81 : ∀ v, allowed 81 v → v≠root 81 → allowed 81 (parent 81 v) ∧ goodEdge 81 (parentEdge 81 v) ∧ ((ends (parentEdge 81 v) 0=v ∧ ends (parentEdge 81 v) 1=parent 81 v) ∨ (ends (parentEdge 81 v) 0=parent 81 v ∧ ends (parentEdge 81 v) 1=v)) ∧ rank 81 (parent 81 v) < rank 81 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_82 : ∀ v, allowed 82 v → v≠root 82 → allowed 82 (parent 82 v) ∧ goodEdge 82 (parentEdge 82 v) ∧ ((ends (parentEdge 82 v) 0=v ∧ ends (parentEdge 82 v) 1=parent 82 v) ∨ (ends (parentEdge 82 v) 0=parent 82 v ∧ ends (parentEdge 82 v) 1=v)) ∧ rank 82 (parent 82 v) < rank 82 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_83 : ∀ v, allowed 83 v → v≠root 83 → allowed 83 (parent 83 v) ∧ goodEdge 83 (parentEdge 83 v) ∧ ((ends (parentEdge 83 v) 0=v ∧ ends (parentEdge 83 v) 1=parent 83 v) ∨ (ends (parentEdge 83 v) 0=parent 83 v ∧ ends (parentEdge 83 v) 1=v)) ∧ rank 83 (parent 83 v) < rank 83 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_84 : ∀ v, allowed 84 v → v≠root 84 → allowed 84 (parent 84 v) ∧ goodEdge 84 (parentEdge 84 v) ∧ ((ends (parentEdge 84 v) 0=v ∧ ends (parentEdge 84 v) 1=parent 84 v) ∨ (ends (parentEdge 84 v) 0=parent 84 v ∧ ends (parentEdge 84 v) 1=v)) ∧ rank 84 (parent 84 v) < rank 84 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_85 : ∀ v, allowed 85 v → v≠root 85 → allowed 85 (parent 85 v) ∧ goodEdge 85 (parentEdge 85 v) ∧ ((ends (parentEdge 85 v) 0=v ∧ ends (parentEdge 85 v) 1=parent 85 v) ∨ (ends (parentEdge 85 v) 0=parent 85 v ∧ ends (parentEdge 85 v) 1=v)) ∧ rank 85 (parent 85 v) < rank 85 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_86 : ∀ v, allowed 86 v → v≠root 86 → allowed 86 (parent 86 v) ∧ goodEdge 86 (parentEdge 86 v) ∧ ((ends (parentEdge 86 v) 0=v ∧ ends (parentEdge 86 v) 1=parent 86 v) ∨ (ends (parentEdge 86 v) 0=parent 86 v ∧ ends (parentEdge 86 v) 1=v)) ∧ rank 86 (parent 86 v) < rank 86 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_87 : ∀ v, allowed 87 v → v≠root 87 → allowed 87 (parent 87 v) ∧ goodEdge 87 (parentEdge 87 v) ∧ ((ends (parentEdge 87 v) 0=v ∧ ends (parentEdge 87 v) 1=parent 87 v) ∨ (ends (parentEdge 87 v) 0=parent 87 v ∧ ends (parentEdge 87 v) 1=v)) ∧ rank 87 (parent 87 v) < rank 87 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_88 : ∀ v, allowed 88 v → v≠root 88 → allowed 88 (parent 88 v) ∧ goodEdge 88 (parentEdge 88 v) ∧ ((ends (parentEdge 88 v) 0=v ∧ ends (parentEdge 88 v) 1=parent 88 v) ∨ (ends (parentEdge 88 v) 0=parent 88 v ∧ ends (parentEdge 88 v) 1=v)) ∧ rank 88 (parent 88 v) < rank 88 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_89 : ∀ v, allowed 89 v → v≠root 89 → allowed 89 (parent 89 v) ∧ goodEdge 89 (parentEdge 89 v) ∧ ((ends (parentEdge 89 v) 0=v ∧ ends (parentEdge 89 v) 1=parent 89 v) ∨ (ends (parentEdge 89 v) 0=parent 89 v ∧ ends (parentEdge 89 v) 1=v)) ∧ rank 89 (parent 89 v) < rank 89 v := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def row_cert_90 : ∀ v, allowed 90 v → v≠root 90 → allowed 90 (parent 90 v) ∧ goodEdge 90 (parentEdge 90 v) ∧ ((ends (parentEdge 90 v) 0=v ∧ ends (parentEdge 90 v) 1=parent 90 v) ∨ (ends (parentEdge 90 v) 0=parent 90 v ∧ ends (parentEdge 90 v) 1=v)) ∧ rank 90 (parent 90 v) < rank 90 v := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def row_cert (m : Fin 91) (v : Fin 36) (ha : allowed m v) (hne : v≠root m) :
    allowed m (parent m v) ∧ goodEdge m (parentEdge m v) ∧
    ((ends (parentEdge m v) 0=v ∧ ends (parentEdge m v) 1=parent m v) ∨
     (ends (parentEdge m v) 0=parent m v ∧ ends (parentEdge m v) 1=v)) ∧
    rank m (parent m v) < rank m v := by
  fin_cases m
  · exact row_cert_0 v ha hne
  · exact row_cert_1 v ha hne
  · exact row_cert_2 v ha hne
  · exact row_cert_3 v ha hne
  · exact row_cert_4 v ha hne
  · exact row_cert_5 v ha hne
  · exact row_cert_6 v ha hne
  · exact row_cert_7 v ha hne
  · exact row_cert_8 v ha hne
  · exact row_cert_9 v ha hne
  · exact row_cert_10 v ha hne
  · exact row_cert_11 v ha hne
  · exact row_cert_12 v ha hne
  · exact row_cert_13 v ha hne
  · exact row_cert_14 v ha hne
  · exact row_cert_15 v ha hne
  · exact row_cert_16 v ha hne
  · exact row_cert_17 v ha hne
  · exact row_cert_18 v ha hne
  · exact row_cert_19 v ha hne
  · exact row_cert_20 v ha hne
  · exact row_cert_21 v ha hne
  · exact row_cert_22 v ha hne
  · exact row_cert_23 v ha hne
  · exact row_cert_24 v ha hne
  · exact row_cert_25 v ha hne
  · exact row_cert_26 v ha hne
  · exact row_cert_27 v ha hne
  · exact row_cert_28 v ha hne
  · exact row_cert_29 v ha hne
  · exact row_cert_30 v ha hne
  · exact row_cert_31 v ha hne
  · exact row_cert_32 v ha hne
  · exact row_cert_33 v ha hne
  · exact row_cert_34 v ha hne
  · exact row_cert_35 v ha hne
  · exact row_cert_36 v ha hne
  · exact row_cert_37 v ha hne
  · exact row_cert_38 v ha hne
  · exact row_cert_39 v ha hne
  · exact row_cert_40 v ha hne
  · exact row_cert_41 v ha hne
  · exact row_cert_42 v ha hne
  · exact row_cert_43 v ha hne
  · exact row_cert_44 v ha hne
  · exact row_cert_45 v ha hne
  · exact row_cert_46 v ha hne
  · exact row_cert_47 v ha hne
  · exact row_cert_48 v ha hne
  · exact row_cert_49 v ha hne
  · exact row_cert_50 v ha hne
  · exact row_cert_51 v ha hne
  · exact row_cert_52 v ha hne
  · exact row_cert_53 v ha hne
  · exact row_cert_54 v ha hne
  · exact row_cert_55 v ha hne
  · exact row_cert_56 v ha hne
  · exact row_cert_57 v ha hne
  · exact row_cert_58 v ha hne
  · exact row_cert_59 v ha hne
  · exact row_cert_60 v ha hne
  · exact row_cert_61 v ha hne
  · exact row_cert_62 v ha hne
  · exact row_cert_63 v ha hne
  · exact row_cert_64 v ha hne
  · exact row_cert_65 v ha hne
  · exact row_cert_66 v ha hne
  · exact row_cert_67 v ha hne
  · exact row_cert_68 v ha hne
  · exact row_cert_69 v ha hne
  · exact row_cert_70 v ha hne
  · exact row_cert_71 v ha hne
  · exact row_cert_72 v ha hne
  · exact row_cert_73 v ha hne
  · exact row_cert_74 v ha hne
  · exact row_cert_75 v ha hne
  · exact row_cert_76 v ha hne
  · exact row_cert_77 v ha hne
  · exact row_cert_78 v ha hne
  · exact row_cert_79 v ha hne
  · exact row_cert_80 v ha hne
  · exact row_cert_81 v ha hne
  · exact row_cert_82 v ha hne
  · exact row_cert_83 v ha hne
  · exact row_cert_84 v ha hne
  · exact row_cert_85 v ha hne
  · exact row_cert_86 v ha hne
  · exact row_cert_87 v ha hne
  · exact row_cert_88 v ha hne
  · exact row_cert_89 v ha hne
  · exact row_cert_90 v ha hne

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def parent_cert (m : Fin 91) (v : Fin 36) (ha : allowed m v) (hne : v≠root m) :
    allowed m (parent m v) ∧ (graph m).Adj v (parent m v) ∧ rank m (parent m v) < rank m v := by
  obtain ⟨hp,he,hends,hr⟩ := row_cert m v ha hne
  have hneq : v≠parent m v := by
    intro hh
    rw [← hh] at hr
    exact Nat.lt_irrefl _ hr
  refine ⟨hp,⟨hneq,?_⟩,hr⟩
  rcases hends with ⟨h0,h1⟩|⟨h0,h1⟩
  · exact Or.inl ⟨parentEdge m v,he,h0,h1⟩
  · exact Or.inr ⟨parentEdge m v,he,h0,h1⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
 noncomputable def connected (m : Fin 91) : ((graph m).induce {v | allowed m v}).Connected :=
  CliquePathTools.connected_of_rank (graph m) (allowed m) (root m) (root_allowed m)
    (rank m) (parent m) (parent_cert m)

end CliqueCoreRanks


namespace CliqueSubdivision
variable {B E : Type*} [DecidableEq B] [DecidableEq E]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def point_center_cases (N : E → ℕ) (ends : E → Fin 2 → B) (e : E)
    (b : B) (i : Fin (N e+2)) (hh : point N ends e i=Sum.inl b) :
    (i=0 ∧ ends e 0=b) ∨ (i=Fin.last (N e+1) ∧ ends e 1=b) := by
  revert hh
  refine Fin.cases ?_ (fun j => ?_) i
  · intro hz
    exact Or.inl ⟨rfl,Sum.inl.inj (by simpa only [point_zero] using hz)⟩
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · intro hz
      rw [point,Fin.cons_succ,Fin.snoc_last] at hz
      exact Or.inr ⟨Fin.ext rfl,Sum.inl.inj hz⟩
    · intro hz
      rw [point_inner] at hz
      cases hz

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def segment_avoiding (N : E → ℕ) (ends : E → Fin 2 → B) (e : E)
    (hne : ends e 0≠ends e 1) (z : Vertex (B := B) N)
    (a b : Fin (N e+2)) (hab : a.val ≤ b.val)
    (havoid : ∀ i : Fin (N e+2), a.val ≤ i.val → i.val ≤ b.val → point N ends e i≠z) :
    (CliqueSubdivision.graph N ends |>.induce {x | x≠z}).Reachable
      ⟨point N ends e a,havoid a (by omega) (by omega)⟩
      ⟨point N ends e b,havoid b (by omega) (by omega)⟩ := by
  let coord (i : Fin (b.val-a.val+1)) : Fin (N e+2) := ⟨a.val+i.val,by
    have hi := i.isLt
    have hb := b.isLt
    omega⟩
  let p (i : Fin (b.val-a.val+1)) : {x : Vertex (B := B) N // x≠z} :=
    ⟨point N ends e (coord i),havoid (coord i) (by dsimp [coord]; omega) (by
      have hi := i.isLt; dsimp [coord]; omega)⟩
  have hstep : ∀ i : Fin (b.val-a.val),
      (CliqueSubdivision.graph N ends |>.induce {x | x≠z}).Adj (p i.castSucc) (p i.succ) := by
    intro i
    let j : Fin (N e+1) := ⟨a.val+i.val,by have hi := i.isLt; have hb := b.isLt; omega⟩
    have hleft : coord i.castSucc=j.castSucc := Fin.ext rfl
    have hright : coord i.succ=j.succ := Fin.ext (by dsimp [coord,j]; omega)
    change (CliqueSubdivision.graph N ends).Adj (point N ends e (coord i.castSucc)) (point N ends e (coord i.succ))
    rw [hleft,hright]
    exact point_adj N ends e hne j
  obtain ⟨w,_⟩ := CliquePathTools.interval_walk _ p hstep 0 (Fin.last _) (by simp)
  have h0 : coord 0=a := Fin.ext (by simp [coord])
  have hlast : coord (Fin.last (b.val-a.val))=b := Fin.ext (by simp only [coord,Fin.val_mk,Fin.val_last]; omega)
  have hpa : p 0=⟨point N ends e a,havoid a (by omega) (by omega)⟩ := by
    apply Subtype.ext; exact congrArg (point N ends e) h0
  have hpb : p (Fin.last _)=⟨point N ends e b,havoid b (by omega) (by omega)⟩ := by
    apply Subtype.ext; exact congrArg (point N ends e) hlast
  have hr := w.reachable
  rw [hpa,hpb] at hr
  exact hr

end CliqueSubdivision

namespace CliqueActual
open CliqueSubdivision CliqueCoreData CliqueCoreRanks

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def mode (z : V) : Fin 91 := match z with
  | .inl b => ⟨b.val+1,by have hb := b.isLt; omega⟩
  | .inr ⟨e,_⟩ => ⟨e.val+37,by have he := e.isLt; omega⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def allowed_center (z : V) (b : Fin 36) (hb : allowed (mode z) b) : Sum.inl b≠z := by
  cases z with
  | inl c =>
    intro heq
    have hh := congrArg Fin.val (Sum.inl.inj heq)
    have hc := c.isLt
    dsimp [allowed,mode] at hb
    omega
  | inr a => simp

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def allowed_of_center_ne (z : V) (b : Fin 36) (hb : (Sum.inl b : V)≠z) : allowed (mode z) b := by
  cases z with
  | inl c =>
    dsimp [allowed,mode]
    rintro ⟨h1,h2,hh⟩
    have hbc : b=c := Fin.ext (by omega)
    exact hb (congrArg Sum.inl hbc)
  | inr a =>
    obtain ⟨e,j⟩ := a
    dsimp [allowed,mode]
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def full_edge_avoids (z : V) (e : Fin 54) (he : goodEdge (mode z) e)
    (h0 : allowed (mode z) (ends e 0)) (h1 : allowed (mode z) (ends e 1)) :
    ∀ i, point N ends e i≠z := by
  cases z with
  | inl b =>
    have hb := b.isLt
    apply point_ne_center N ends e b
    · intro hh
      have hv := congrArg Fin.val hh
      dsimp [allowed,mode] at h0
      omega
    · intro hh
      have hv := congrArg Fin.val hh
      dsimp [allowed,mode] at h1
      omega
  | inr a =>
    obtain ⟨f,j⟩ := a
    have hef : e≠f := by
      intro hh
      subst f
      dsimp [goodEdge,mode] at he
      omega
    exact point_ne_other_inner N ends e f hef j

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def core_edge_lift (z : V)
    (a b : {v : Fin 36 // allowed (mode z) v})
    (hab : ((CliqueCoreRanks.graph (mode z)).induce {v | allowed (mode z) v}).Adj a b) :
    (G.induce {x | x≠z}).Reachable
      ⟨Sum.inl a.val,allowed_center z a.val a.property⟩
      ⟨Sum.inl b.val,allowed_center z b.val b.property⟩ := by
  change (CliqueCoreRanks.graph (mode z)).Adj a.val b.val at hab
  rcases hab.2 with ⟨e,he,h0,h1⟩|⟨e,he,h0,h1⟩
  · have ha : allowed (mode z) (ends e 0) := h0.symm ▸ a.property
    have hb : allowed (mode z) (ends e 1) := h1.symm ▸ b.property
    have hv := full_edge_avoids z e he ha hb
    have hh := segment_avoiding N ends e (edge_ne e) z 0 (Fin.last _) (by simp)
      (fun i _ _ => hv i)
    have hp0 : (⟨point N ends e 0,hv 0⟩ : {x : V // x≠z})=
        ⟨Sum.inl a.val,allowed_center z a.val a.property⟩ := Subtype.ext ((point_zero N ends e).trans (congrArg Sum.inl h0))
    have hp1 : (⟨point N ends e (Fin.last _),hv (Fin.last _)⟩ : {x : V // x≠z})=
        ⟨Sum.inl b.val,allowed_center z b.val b.property⟩ := Subtype.ext ((point_last N ends e).trans (congrArg Sum.inl h1))
    rw [hp0,hp1] at hh
    exact hh
  · have ha : allowed (mode z) (ends e 0) := h0.symm ▸ b.property
    have hb : allowed (mode z) (ends e 1) := h1.symm ▸ a.property
    have hv := full_edge_avoids z e he ha hb
    have hh := segment_avoiding N ends e (edge_ne e) z 0 (Fin.last _) (by simp)
      (fun i _ _ => hv i)
    have hp0 : (⟨point N ends e 0,hv 0⟩ : {x : V // x≠z})=
        ⟨Sum.inl b.val,allowed_center z b.val b.property⟩ := Subtype.ext ((point_zero N ends e).trans (congrArg Sum.inl h0))
    have hp1 : (⟨point N ends e (Fin.last _),hv (Fin.last _)⟩ : {x : V // x≠z})=
        ⟨Sum.inl a.val,allowed_center z a.val a.property⟩ := Subtype.ext ((point_last N ends e).trans (congrArg Sum.inl h1))
    rw [hp0,hp1] at hh
    exact hh.symm

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def access_left (z : V) (e : Fin 54) (j : Fin (N e))
    (hx : (Sum.inr ⟨e,j⟩ : V)≠z) (ha : allowed (mode z) (ends e 0))
    (havoid : ∀ i : Fin (N e+2), i.val ≤ j.val+1 → point N ends e i≠z) :
    (G.induce {x | x≠z}).Reachable ⟨Sum.inr ⟨e,j⟩,hx⟩
      ⟨Sum.inl (ends e 0),allowed_center z _ ha⟩ := by
  have hh := segment_avoiding N ends e (edge_ne e) z 0 j.castSucc.succ (by simp)
    (fun i _ hi => havoid i hi)
  have h0 : (⟨point N ends e 0,havoid 0 (by simp)⟩ : {x : V // x≠z})=
      ⟨Sum.inl (ends e 0),allowed_center z _ ha⟩ := Subtype.ext (point_zero N ends e)
  have h1 : (⟨point N ends e j.castSucc.succ,havoid _ (by simp)⟩ : {x : V // x≠z})=
      ⟨Sum.inr ⟨e,j⟩,hx⟩ := Subtype.ext (point_inner N ends e j)
  rw [h0,h1] at hh
  exact hh.symm

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def access_right (z : V) (e : Fin 54) (j : Fin (N e))
    (hx : (Sum.inr ⟨e,j⟩ : V)≠z) (ha : allowed (mode z) (ends e 1))
    (havoid : ∀ i : Fin (N e+2), j.val+1 ≤ i.val → point N ends e i≠z) :
    (G.induce {x | x≠z}).Reachable ⟨Sum.inr ⟨e,j⟩,hx⟩
      ⟨Sum.inl (ends e 1),allowed_center z _ ha⟩ := by
  have hh := segment_avoiding N ends e (edge_ne e) z j.castSucc.succ (Fin.last _)
    (by have hj := j.isLt; simp only [Fin.val_succ,Fin.val_castSucc,Fin.val_last]; omega)
    (fun i hi _ => havoid i hi)
  have h0 : (⟨point N ends e j.castSucc.succ,havoid _ (by simp)⟩ : {x : V // x≠z})=
      ⟨Sum.inr ⟨e,j⟩,hx⟩ := Subtype.ext (point_inner N ends e j)
  have h1 : (⟨point N ends e (Fin.last _),havoid _ (by have hj := j.isLt; simp <;> omega)⟩ : {x : V // x≠z})=
      ⟨Sum.inl (ends e 1),allowed_center z _ ha⟩ := Subtype.ext (point_last N ends e)
  rw [h0,h1] at hh
  exact hh

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def access_core (z : V) (x : {x : V // x≠z}) :
    ∃ b : {v : Fin 36 // allowed (mode z) v},
      (G.induce {x | x≠z}).Reachable x ⟨Sum.inl b.val,allowed_center z _ b.property⟩ := by
  obtain ⟨x,hx⟩ := x
  cases x with
  | inl b => exact ⟨⟨b,allowed_of_center_ne z b hx⟩,.refl _⟩
  | inr a =>
    obtain ⟨e,j⟩ := a
    cases z with
    | inl c =>
      by_cases h0 : ends e 0=c
      · have h1 : ends e 1≠c := by intro hh; exact edge_ne e (h0.trans hh.symm)
        have ha : allowed (mode (Sum.inl c)) (ends e 1) :=
          allowed_of_center_ne _ _ (by intro hh; exact h1 (Sum.inl.inj hh))
        refine ⟨⟨ends e 1,ha⟩,access_right _ e j hx ha ?_⟩
        intro i hi heq
        rcases point_center_cases N ends e c i heq with ⟨hzero,_⟩|⟨_,hend⟩
        · have hv := congrArg Fin.val hzero
          simp only [Fin.val_zero] at hv
          omega
        · exact h1 hend
      · have ha : allowed (mode (Sum.inl c)) (ends e 0) :=
          allowed_of_center_ne _ _ (by intro hh; exact h0 (Sum.inl.inj hh))
        refine ⟨⟨ends e 0,ha⟩,access_left _ e j hx ha ?_⟩
        intro i hi heq
        rcases point_center_cases N ends e c i heq with ⟨_,hend⟩|⟨hlast,_⟩
        · exact h0 hend
        · have hv := congrArg Fin.val hlast
          have hj := j.isLt
          simp only [Fin.val_last] at hv
          omega
    | inr a =>
      obtain ⟨f,k⟩ := a
      have ha0 : allowed (mode (Sum.inr ⟨f,k⟩)) (ends e 0) := allowed_of_center_ne _ _ (by simp)
      have ha1 : allowed (mode (Sum.inr ⟨f,k⟩)) (ends e 1) := allowed_of_center_ne _ _ (by simp)
      by_cases hef : e=f
      · subst f
        have hjk : j≠k := by intro hh; subst k; exact hx rfl
        by_cases hjlt : j.val < k.val
        · refine ⟨⟨ends e 0,ha0⟩,access_left _ e j hx ha0 ?_⟩
          intro i hi heq
          have hp : point N ends e i=point N ends e k.castSucc.succ := by rw [point_inner]; exact heq
          have hv := congrArg Fin.val (point_injective N ends e (edge_ne e) hp)
          simp only [Fin.val_succ,Fin.val_castSucc] at hv
          omega
        · have hjgt : k.val < j.val := by
            have hv : j.val≠k.val := by intro hh; exact hjk (Fin.ext hh)
            omega
          refine ⟨⟨ends e 1,ha1⟩,access_right _ e j hx ha1 ?_⟩
          intro i hi heq
          have hp : point N ends e i=point N ends e k.castSucc.succ := by rw [point_inner]; exact heq
          have hv := congrArg Fin.val (point_injective N ends e (edge_ne e) hp)
          simp only [Fin.val_succ,Fin.val_castSucc] at hv
          omega
      · refine ⟨⟨ends e 0,ha0⟩,access_left _ e j hx ha0 ?_⟩
        intro i _
        exact point_ne_other_inner N ends e f hef k i

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def deleted_connected (z : V) : (G.induce {x | x≠z}).Connected :=
  CliquePathTools.connected_via_core
    ((CliqueCoreRanks.graph (mode z)).induce {v | allowed (mode z) v})
    (G.induce {x | x≠z})
    (fun b => ⟨Sum.inl b.val,allowed_center z _ b.property⟩)
    (CliqueCoreRanks.connected (mode z)) (core_edge_lift z) (access_core z)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def connected : G.Connected := by
  classical
  haveI : Nonempty V := ⟨Sum.inl 0⟩
  refine ⟨fun x y => ?_⟩
  let centers : Finset V := {Sum.inl 0,Sum.inl 1,Sum.inl 2}
  have hc : centers.card=3 := by simp [centers]
  have hxy : ({x,y} : Finset V).card ≤ 2 := Finset.card_le_two
  have hlt : ({x,y} : Finset V).card < centers.card := by omega
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hxz : x≠z := by intro hh; subst z; exact hz (by simp)
  have hyz : y≠z := by intro hh; subst z; exact hz (by simp)
  obtain ⟨w⟩ := deleted_connected z ⟨x,hxz⟩ ⟨y,hyz⟩
  let forget : (G.induce {x | x≠z}) →g G := ⟨Subtype.val,fun {a b} h => h⟩
  exact ⟨w.map forget⟩

end CliqueActual


namespace CliqueActual
open CliqueOwned Finset

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def card_V : Fintype.card V=11753 := by
  change Fintype.card (Fin 36 ⊕ (Σ e : Fin 54, Fin (N e)))=11753
  rw [Fintype.card_sum,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hn : ∀ e : Fin 53, N e.castSucc=217 := by
    intro e
    have hne : e.castSucc≠Fin.last 53 := by
      intro hh
      have hv := congrArg Fin.val hh
      have he := e.isLt
      simp only [Fin.val_castSucc,Fin.val_last] at hv
      omega
    simp only [N,if_neg hne]
  rw [Fin.sum_univ_castSucc]
  simp only [hn,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,N,if_pos rfl]
  norm_num

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def no_mapped_factor {n : ℕ} (e : V ≃ Fin n)
    (hfactor : OMA.S_arxiv_2210_17489.HasCliqueFactor
      (OMA.S_arxiv_2210_17489.graphPower (G.map e) 73) 73) : False := by
  classical
  obtain ⟨P,hP⟩ := hfactor
  let C := ↥P.parts
  letI : Fintype C := Finset.fintypeCoeSort P.parts
  let f : V → C := fun x => ⟨P.part (e x),P.part_mem.mpr (Finset.mem_univ _)⟩
  have hfc : ∀ x c, f x=c ↔ e x∈c.val := by
    intro x c
    constructor
    · intro hh
      have heq := congrArg Subtype.val hh
      exact (P.part_eq_iff_mem c.property).mp heq
    · intro hh
      apply Subtype.ext
      exact (P.part_eq_iff_mem c.property).mpr hh
  have hcard : ∀ c : C, (fiber f c).card=73 := by
    intro c
    have heq : (fiber f c).map e.toEmbedding=c.val := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,hx,hxy⟩ := Finset.mem_map.mp hy
        have hh := (hfc x c).mp (mem_fiber.mp hx)
        change e x=y at hxy
        exact hxy ▸ hh
      · intro hy
        apply Finset.mem_map.mpr
        refine ⟨e.symm y,mem_fiber.mpr ((hfc _ c).mpr ?_),by simp⟩
        simpa only [Equiv.apply_symm_apply] using hy
    have hc := congrArg Finset.card heq
    rw [Finset.card_map] at hc
    exact hc.trans (hP c.val c.property).1
  let iso : G ≃g G.map e := SimpleGraph.Iso.map e G
  have back : ∀ x y : V,
      (∃ w : (G.map e).Walk (e x) (e y), w.length ≤ 73) →
      ∃ w : G.Walk x y, w.length ≤ 73 := by
    intro x y hw
    obtain ⟨w,hw⟩ := hw
    let q := w.map iso.symm.toHom
    have hleft : iso.symm.toHom (e x)=x := e.symm_apply_apply x
    have hright : iso.symm.toHom (e y)=y := e.symm_apply_apply y
    refine ⟨q.copy hleft hright,?_⟩
    have hlen : (q.copy hleft hright).length=w.length :=
      (SimpleGraph.Walk.length_copy q hleft hright).trans
        (SimpleGraph.Walk.length_map iso.symm.toHom w)
    exact hlen.le.trans hw
  apply no_coloring f hcard
  intro x y hxy hne
  let c := f x
  have hx : e x∈c.val := (hfc x c).mp rfl
  have hy : e y∈c.val := (hfc y c).mp hxy.symm
  have hne' : e x≠e y := fun hh => hne (e.injective hh)
  have ha := (hP c.val c.property).2 hx hy hne'
  rcases ha.2 with hwalk|hwalk
  · exact ⟨hne,Or.inl (back x y hwalk)⟩
  · exact ⟨hne,Or.inr (back y x hwalk)⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
noncomputable def mapped_two_connected {n : ℕ} (e : V ≃ Fin n) (hsize : 3 ≤ n) :
    OMA.S_arxiv_2210_17489.IsTwoConnected (G.map e) := by
  classical
  let iso : G ≃g G.map e := SimpleGraph.Iso.map e G
  refine ⟨hsize,connected.map iso.toHom e.surjective,?_⟩
  intro v
  let z := e.symm v
  let f : {x : V // x≠z} → {y : Fin n // y≠v} := fun x =>
    ⟨e x.val,by
      intro hh
      have hx : x.val=z := by apply e.injective; simpa only [z,Equiv.apply_symm_apply] using hh
      exact x.property hx⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y,hy⟩
    have hz : e.symm y≠z := by
      intro hh
      have heq := congrArg e hh
      simp only [z,Equiv.apply_symm_apply] at heq
      exact hy heq
    refine ⟨⟨e.symm y,hz⟩,?_⟩
    apply Subtype.ext
    exact e.apply_symm_apply y
  let hom : (G.induce {x | x≠z}) →g ((G.map e).induce {y | y≠v}) :=
    ⟨f,fun {a b} h => iso.map_rel_iff.mpr h⟩
  exact (deleted_connected z).map hom hsurj

end CliqueActual

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_17489.main) := by
  intro hmain
  classical
  let e : CliqueActual.V ≃ Fin 11753 := Fintype.equivFinOfCardEq CliqueActual.card_V
  have hdiv : 73∣11753 := by decide +kernel
  exact CliqueActual.no_mapped_factor e
    (hmain 11753 73 (CliqueActual.G.map e) (CliqueActual.mapped_two_connected e (by decide)) hdiv)
