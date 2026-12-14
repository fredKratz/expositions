import OMAStatements.S_arxiv_2611_13676
import Mathlib.Data.List.Palindrome
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Finset.Range
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.TypeStar
import Mathlib.Tactic.Basic


open scoped BigOperators


namespace D6.RichMarkedCode
open List
variable {α β : Type*} [DecidableEq β]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def code (sep : β) (r : α → List β) (v : List α) : List β :=
  (v.flatMap (fun a => sep::r a))++[sep]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_tail (sep : β) (r : α → List β) (v : List α) :
    code sep r v = sep :: v.flatMap (fun a => r a++[sep]) := by
  induction v with
  | nil => simp [code]
  | cons a v ih =>
    simp only [code,List.flatMap_cons,List.cons_append,List.append_assoc] at ih ⊢
    rw [ih]
    simp
private theorem d6sync1 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem split_tail (sep : β) (r : α → List β)
    (hzero : ∀ a, sep ∉ r a) (v : List α) (s : List β) :
    ((v.flatMap (fun a => r a++[sep]))++s).splitOnP (fun b => b == sep) =
      v.map r ++ s.splitOnP (fun b => b == sep) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    simp only [List.flatMap_cons,List.append_assoc,List.cons_append]
    rw [List.splitOnP_append_cons_of_forall_mem]
    · simpa using ih
    · intro b hb
      exact beq_eq_false_iff_ne.mpr (fun he => hzero a (he ▸ hb))
    · simp
private theorem d6sync2 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem split_code (sep : β) (r : α → List β)
    (hzero : ∀ a, sep ∉ r a) (v : List α) :
    (code sep r v).splitOnP (fun b => b == sep) = [] :: (v.map r++[[]]) := by
  rw [code_tail]
  simp only [List.splitOnP_cons_eq_if_modifyHead,beq_self_eq_true,ite_true]
  simpa using congrArg (List.cons ([] : List β)) (split_tail sep r hzero v [])
private theorem d6sync3 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_injective (sep : β) (r : α → List β)
    (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r) :
    Function.Injective (code sep r) := by
  intro u v huv
  have h := congrArg (fun s : List β => s.splitOnP (fun b => b == sep)) huv
  rw [split_code sep r hzero u,split_code sep r hzero v] at h
  have hm : u.map r = v.map r := by simpa using h
  exact (List.map_injective_iff.mpr hinj) hm
private theorem d6sync4 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_reverse (sep : β) (r : α → List β)
    (hpal : ∀ a, (r a).reverse = r a) (v : List α) :
    code sep r v.reverse = (code sep r v).reverse := by
  rw [code_tail,code,List.reverse_append,List.reverse_singleton,List.reverse_flatMap]
  congr 1
  apply List.flatMap_congr
  intro a ha
  simp [Function.comp_def,hpal]
private theorem d6sync5 : True := True.intro
end

end D6.RichMarkedCode

namespace D6.RichCandidateData
open D6.RichMarkedCode
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def tails : Fin 10 → List ℕ := ![[1], [1, 1], [], [2], [2, 2], [2, 2, 3, 2, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem no_zero (i : Fin 10) : 0 ∉ tails i := by fin_cases i <;> decide +kernel
private theorem d6sync6 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem tails_pal (i : Fin 10) : (tails i).reverse = tails i := by fin_cases i <;> decide +kernel
private theorem d6sync7 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem tails_inj : Function.Injective tails := by
  change ∀ i j : Fin 10, tails i = tails j → i = j
  decide +kernel
private theorem d6sync8 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem letters_small (i : Fin 10) : ∀ a ∈ tails i, a < 5 := by
  fin_cases i <;> decide +kernel
private theorem d6sync9 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def lcpWord (a b : List ℕ) : List ℕ :=
  match a,b with
  | x::xs,y::ys => if x=y then x::lcpWord xs ys else []
  | _,_ => []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def ell : Fin 9 → ℕ := ![0,0,0,1,2,4,9,18,38]
end D6.RichCandidateData

namespace D6.RichParsing
open List D6.RichMarkedCode
variable {α β : Type*} [DecidableEq β]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_cons (sep : β) (r : α → List β) (a : α) (z : List α) :
    code sep r (a::z) = sep::(r a++code sep r z) := by
  simp [code,List.append_assoc]
private theorem d6sync10 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem skip_nonmarker (sep : β) (r u v : List β) (hr : sep ∉ r) :
    sep::u <:+: r++v ↔ sep::u <:+: v := by
  induction r with
  | nil => simp
  | cons a r ih =>
    have hne : sep ≠ a := by intro h; exact hr (by simp [h])
    have hz : sep ∉ r := fun h => hr (by simp [h])
    simpa only [List.cons_append,List.infix_cons_iff,List.cons_prefix_cons,
      hne,false_and,false_or] using ih hz
private theorem d6sync11 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem gap_prefix (sep : β) (r s t u : List β)
    (hr : sep ∉ r) (hs : sep ∉ s) :
    r++sep::t <+: s++sep::u ↔ r=s ∧ t <+: u := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => simp
    | cons b s =>
      have hb : sep ≠ b := by intro h; exact hs (by simp [h])
      simp [List.cons_prefix_cons,hb]
  | cons a r ih =>
    have ha : a ≠ sep := by intro h; exact hr (by simp [h])
    have hr' : sep ∉ r := fun h => hr (by simp [h])
    cases s with
    | nil => simp [List.cons_prefix_cons,ha]
    | cons b s =>
      have hs' : sep ∉ s := fun h => hs (by simp [h])
      simp only [List.cons_append,List.cons_prefix_cons,List.cons.injEq]
      rw [ih s hr' hs']
      tauto
private theorem d6sync12 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_prefix_iff (sep : β) (r : α → List β)
    (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (z x : List α) : code sep r z <+: code sep r x ↔ z <+: x := by
  induction z generalizing x with
  | nil => simp [code_tail]
  | cons a z ih =>
    cases x with
    | nil =>
      constructor
      · intro h
        have hh := h.length_le
        simp [code] at hh
      · simp
    | cons b x =>
      have hg : r a++code sep r z <+: r b++code sep r x ↔
          r a=r b ∧ code sep r z <+: code sep r x := by
        rw [code_tail sep r z,code_tail sep r x]
        simpa only [List.cons_prefix_cons,true_and] using
          gap_prefix sep (r a) (r b)
            (z.flatMap (fun a => r a++[sep])) (x.flatMap (fun a => r a++[sep]))
            (hzero a) (hzero b)
      rw [code_cons sep r a z,code_cons sep r b x]
      simp only [List.cons_prefix_cons,true_and]
      rw [hg,ih]
      exact and_congr hinj.eq_iff Iff.rfl
private theorem d6sync13 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_infix_iff (sep : β) (r : α → List β)
    (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (z x : List α) : code sep r z <:+: code sep r x ↔ z <:+: x := by
  induction x with
  | nil =>
    constructor
    · intro h
      have hh := h.length_le
      have hz : z=[] := by
        cases z with
        | nil => rfl
        | cons a z => simp [code] at hh
      simp [hz]
    · intro h
      have hz : z=[] := List.eq_nil_of_infix_nil h
      simp [hz,code]
  | cons b x ih =>
    cases z with
    | nil => simp [code_tail,List.singleton_infix_iff]
    | cons a z =>
      rw [code_cons sep r b x]
      rw [List.infix_cons_iff,List.infix_cons_iff]
      apply or_congr
      · simpa only [code_cons] using code_prefix_iff sep r hzero hinj (a::z) (b::x)
      · have hh : code sep r (a::z) <:+: r b++code sep r x ↔
            code sep r (a::z) <:+: code sep r x := by
          simpa only [code,List.flatMap_cons,List.cons_append,List.append_assoc] using
            skip_nonmarker sep (r b) (r a++code sep r z) (code sep r x) (hzero b)
        exact hh.trans ih
private theorem d6sync14 : True := True.intro
end

end D6.RichParsing


namespace D6.RichImageEdges
open List D6.RichMarkedCode D6.RichParsing
variable {α β : Type*} [DecidableEq β]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def sigma (sep : β) (r : α → List β) (u : List α) : List β :=
  u.flatMap (fun a => r a++[sep])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem sigma_cons (sep : β) (r : α → List β) (c : α) (u : List α) :
    sigma sep r (c::u) = r c++sep::sigma sep r u := by
  simp [sigma,List.append_assoc]
private theorem d6sync15 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem sigma_append (sep : β) (r : α → List β) (u v : List α) :
    sigma sep r (u++v) = sigma sep r u++sigma sep r v := by simp [sigma]
private theorem d6sync16 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem sigma_concat (sep : β) (r : α → List β) (u : List α) (c : α) :
    sigma sep r (u++[c]) = sigma sep r u++r c++[sep] := by
  simp [sigma,List.append_assoc]
private theorem d6sync17 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem split_first_marker {sep : β} {X S A R : List β} (hX : sep ∉ X)
    (h : X++sep::S = A++sep::R) :
    (A=X ∧ R=S) ∨ ∃ A', A=X++sep::A' ∧ S=A'++sep::R := by
  rcases List.append_eq_append_iff.mp h with ⟨a',hA,hS⟩ | ⟨c',hX',hR⟩
  · cases a' with
    | nil => left; simp at hA hS; exact ⟨hA,hS.symm⟩
    | cons y a'' =>
      right; simp at hS; obtain ⟨rfl,hS⟩ := hS; exact ⟨a'',hA,hS⟩
  · cases c' with
    | nil => left; simp at hX' hR; exact ⟨hX'.symm,hR⟩
    | cons y c'' =>
      simp at hR; obtain ⟨rfl,-⟩ := hR
      exact absurd (by rw [hX']; simp) hX
private theorem d6sync18 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem sigma_split (sep : β) (r : α → List β) (hzero : ∀ a, sep ∉ r a) :
    ∀ (u : List α) (A R : List β), sigma sep r u = A++sep::R →
      ∃ u₁ u₂, u=u₁++u₂ ∧ sigma sep r u₁=A++[sep] ∧ sigma sep r u₂=R
  | [],A,R,h => by simp [sigma] at h
  | c::u,A,R,h => by
    rw [D6.RichImageEdges.sigma_cons] at h
    rcases split_first_marker (hzero c) h with ⟨rfl,rfl⟩ | ⟨A',rfl,hS⟩
    · exact ⟨[c],u,rfl,by simp [D6.RichImageEdges.sigma_cons,sigma],rfl⟩
    · obtain ⟨v₁,v₂,rfl,h₁,h₂⟩ := sigma_split sep r hzero u A' R hS
      exact ⟨c::v₁,v₂,rfl,by rw [D6.RichImageEdges.sigma_cons,h₁]; simp,h₂⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem sigma_prefix (sep : β) (r : α → List β) (hzero : ∀ a, sep ∉ r a)
    (hinj : Function.Injective r) (v u : List α) (R : List β)
    (h : sigma sep r u = sigma sep r v++R) :
    ∃ u', u=v++u' ∧ sigma sep r u'=R := by
  have hp : code sep r v <+: code sep r u := by
    rw [code_tail,code_tail]
    change sep::sigma sep r v <+: sep::sigma sep r u
    rw [h]
    exact ⟨R,by simp⟩
  obtain ⟨u',hu⟩ := (code_prefix_iff sep r hzero hinj v u).mp hp
  refine ⟨u',hu.symm,?_⟩
  have ht := congrArg (sigma sep r) hu
  rw [sigma_append,h] at ht
  exact (List.append_right_inj (sigma sep r v)).mp ht
private theorem d6sync19 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem exists_concat {u : List α} (hu : u ≠ []) : ∃ u' c, u=u'++[c] := by
  obtain ⟨u',c,h⟩ := (List.eq_nil_or_concat u).resolve_left hu
  exact ⟨u',c,by simpa using h⟩
private theorem d6sync20 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem sigma_last (sep : β) (r : α → List β) {u : List α} (hu : u ≠ []) :
    ∃ S, sigma sep r u = S++[sep] := by
  obtain ⟨u',c,rfl⟩ := exists_concat hu
  exact ⟨sigma sep r u'++r c,by rw [sigma_concat]⟩
private theorem d6sync21 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem prefix_block_of {sep : β} {Bd S B Q : List β} {z : β} (hB : sep ∉ B)
    (h : Bd++sep::S = B++z::Q) : B++[z] <+: Bd++[sep] := by
  rcases List.append_eq_append_iff.mp h with ⟨a',hA,hS⟩ | ⟨c',hX',hR⟩
  · cases a' with
    | nil => simp at hA hS; rw [hA,hS.1]
    | cons y a'' =>
      simp at hS; obtain ⟨rfl,-⟩ := hS
      exact absurd (by rw [hA]; simp) hB
  · cases c' with
    | nil => simp at hX' hR; rw [hX',←hR.1]
    | cons y c'' =>
      simp at hR; obtain ⟨rfl,-⟩ := hR
      rw [hX']
      exact ⟨c''++[sep],by simp⟩
private theorem d6sync22 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem suffix_pad_of {sep : β} {P S Bd x : List β} {y : β} (hx : sep ∉ x)
    (hS : S=[] ∨ ∃ S', S=S'++[sep]) (h : P++y::x = S++Bd) :
    y::x <:+ sep::Bd := by
  have h₁ : y::x <:+ S++Bd := ⟨P,h⟩
  have h₂ : Bd <:+ S++Bd := List.suffix_append S Bd
  rcases le_or_gt (y::x).length Bd.length with hl | hl
  · exact (List.suffix_of_suffix_length_le h₁ h₂ hl).trans (List.suffix_cons sep Bd)
  · rcases hS with rfl | ⟨S',rfl⟩
    · have := h₁.length_le; simp at this hl; omega
    · have h₃ : sep::Bd <:+ S'++[sep]++Bd := ⟨S',by simp⟩
      have h₄ := List.suffix_of_suffix_length_le h₃ h₁ (by simp at hl ⊢; omega)
      rcases le_or_gt (y::x).length (sep::Bd).length with hl' | hl'
      · rw [List.IsSuffix.eq_of_length_le h₄ hl']
      · have h₅ : sep::Bd <:+ x := by
          obtain ⟨t,ht⟩ := h₄
          cases t with
          | nil => exfalso; simp at ht; obtain ⟨-,rfl⟩ := ht; simp at hl'
          | cons a t => simp at ht; exact ⟨t,ht.2⟩
        exact absurd (h₅.subset (by simp)) hx
private theorem d6sync23 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def ImageLanguage (L : Set (List α)) (sep : β) (r : α → List β) : Set (List β) :=
  {w | ∃ u ∈ L, w <:+: sigma sep r u}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Edge {γ : Type*} (L : Set (List γ)) (w : List γ) (a b : γ) : Prop :=
  a::(w++[b]) ∈ L


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem image_edge_iff (L : Set (List α))
    (hfac : ∀ u ∈ L, ∀ v, v <:+: u → v ∈ L)
    (hext : ∀ u ∈ L, ∃ e, e::u ∈ L)
    (sep : β) (r : α → List β) (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (x B : List β) (v : List α) (hx : sep ∉ x) (hB : sep ∉ B) (y z : β) :
    Edge (ImageLanguage L sep r) (x++sep::(sigma sep r v++B)) y z ↔
      ∃ c d, c::(v++[d]) ∈ L ∧ y::x <:+ sep::r c ∧ B++[z] <+: r d++[sep] := by
  constructor
  · rintro ⟨u,hu,P,Q,h⟩
    have h' : sigma sep r u = (P++y::x)++sep::(sigma sep r v++(B++z::Q)) := by
      rw [←h]; simp [List.append_assoc]
    obtain ⟨u₁,u₂,rfl,h₁,h₂⟩ := sigma_split sep r hzero u _ _ h'
    obtain ⟨u₃,rfl,h₃⟩ := sigma_prefix sep r hzero hinj v u₂ _ h₂
    cases u₃ with
    | nil => simp [sigma] at h₃
    | cons d u₄ =>
      rw [D6.RichImageEdges.sigma_cons] at h₃
      have hd := prefix_block_of hB h₃
      have hu₁ : u₁ ≠ [] := by rintro rfl; simp [sigma] at h₁
      obtain ⟨u₅,c,rfl⟩ := exists_concat hu₁
      rw [sigma_concat] at h₁
      have h₁' : P++y::x = sigma sep r u₅++r c := by
        have h₂' : (P++y::x)++[sep] = (sigma sep r u₅++r c)++[sep] := by
          simpa [List.append_assoc] using h₁.symm
        exact (List.append_left_inj [sep]).mp h₂'
      have hS : sigma sep r u₅=[] ∨ ∃ S', sigma sep r u₅=S'++[sep] := by
        rcases eq_or_ne u₅ [] with rfl | hne
        · left; rfl
        · right; exact sigma_last sep r hne
      exact ⟨c,d,hfac _ hu _ ⟨u₅,u₄,by simp⟩,suffix_pad_of hx hS h₁',hd⟩
  · rintro ⟨c,d,hcd,⟨p,hp⟩,⟨q,hq⟩⟩
    obtain ⟨e,he⟩ := hext _ hcd
    refine ⟨e::c::(v++[d]),he,r e++p,q,?_⟩
    have hh : sigma sep r (e::c::(v++[d])) =
        r e++(sep::r c)++[sep]++sigma sep r v++(r d++[sep]) := by
      simp [sigma,List.append_assoc]
    rw [hh,←hp,←hq]
    simp [List.append_assoc]
private theorem d6sync24 : True := True.intro
end

end D6.RichImageEdges

namespace D6.RichLanguage
open List D6.RichImageEdges D6.RichMarkedCode
variable {α : Type*} [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def iter (sep : α) (r : α → List α) : ℕ → List α → List α
  | 0,u => u
  | n+1,u => sigma sep r (iter sep r n u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def lang (sep : α) (r : α → List α) : Set (List α) :=
  {w | ∃ n a, w <:+: iter sep r n [a]}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem iter_append (sep : α) (r : α → List α) (n : ℕ) (u v : List α) :
    iter sep r n (u++v) = iter sep r n u++iter sep r n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iter,ih,sigma_append]
private theorem d6sync25 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem iter_comp (sep : α) (r : α → List α) (n m : ℕ) (u : List α) :
    iter sep r (n+m) u = iter sep r n (iter sep r m u) := by
  induction n with
  | zero => simp [iter]
  | succ n ih => simp only [Nat.succ_add,iter,ih]
private theorem d6sync26 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem iter_infix (sep : α) (r : α → List α) (n : ℕ) {u v : List α}
    (h : u <:+: v) : iter sep r n u <:+: iter sep r n v := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.flatMap (fun a => r a++[sep])
private theorem d6sync27 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem sigma_eq_nil (sep : α) (r : α → List α) {u : List α}
    (h : sigma sep r u = []) : u=[] := by
  cases u with
  | nil => rfl
  | cons a u => simp [D6.RichImageEdges.sigma] at h
private theorem d6sync28 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem iter_ne_nil (sep : α) (r : α → List α) (n : ℕ) {u : List α} (hu : u ≠ []) :
    iter sep r n u ≠ [] := by
  induction n with
  | zero => exact hu
  | succ n ih => exact fun h => ih (sigma_eq_nil sep r h)
private theorem d6sync29 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem singleton_mem (sep : α) (r : α → List α) (a : α) : [a] ∈ lang sep r :=
  ⟨0,a,List.infix_rfl⟩
private theorem d6sync30 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem iter_mem (sep : α) (r : α → List α) (n : ℕ) (a : α) :
    iter sep r n [a] ∈ lang sep r := ⟨n,a,List.infix_rfl⟩
private theorem d6sync31 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem lang_factorial (sep : α) (r : α → List α) :
    ∀ u ∈ lang sep r, ∀ v, v <:+: u → v ∈ lang sep r := by
  rintro u ⟨n,a,hu⟩ v hv
  exact ⟨n,a,hv.trans hu⟩
private theorem d6sync32 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem sigma_closed (sep : α) (r : α → List α) {u : List α} (hu : u ∈ lang sep r) :
    sigma sep r u ∈ lang sep r := by
  rcases hu with ⟨n,a,h⟩
  exact ⟨n+1,a,h.flatMap (fun a => r a++[sep])⟩
private theorem d6sync33 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem lang_image (sep : α) (r : α → List α)
    (hcover : ∀ a : α, ∃ b, a ∈ r b++[sep]) :
    lang sep r = ImageLanguage (lang sep r) sep r := by
  ext w
  constructor
  · rintro ⟨n,a,h⟩
    cases n with
    | zero =>
      obtain ⟨b,hb⟩ := hcover a
      refine ⟨[b],singleton_mem sep r b,h.trans ?_⟩
      apply (List.singleton_infix_iff _ _).mpr
      simpa [sigma] using hb
    | succ n => exact ⟨iter sep r n [a],iter_mem sep r n a,h⟩
  · rintro ⟨u,hu,hw⟩
    exact lang_factorial sep r _ (sigma_closed sep r hu) _ hw
private theorem d6sync34 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem left_context {A B w : List α} (hA : A ≠ []) (h : w <:+: B) :
    ∃ c : α, c::w <:+: A++B := by
  rcases h with ⟨l,u,he⟩
  have hAl : A++l ≠ [] := by simp [hA]
  obtain ⟨P,c,hP⟩ := D6.RichImageEdges.exists_concat hAl
  refine ⟨c,P,u,?_⟩
  calc
    P++(c::w)++u = (P++[c])++w++u := by simp [List.append_assoc]
    _ = (A++l)++w++u := by rw [←hP]
    _ = A++B := by rw [←he]; simp [List.append_assoc]
private theorem d6sync35 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem lang_left_extendible (sep : α) (r : α → List α)
    (hpred : ∀ a : α, ∃ b, [b,a] ∈ lang sep r) :
    ∀ v ∈ lang sep r, ∃ c : α, c::v ∈ lang sep r := by
  rintro v ⟨n,a,hv⟩
  obtain ⟨b,k,c,hbc⟩ := hpred a
  have hh : iter sep r n [b]++iter sep r n [a] <:+: iter sep r (n+k) [c] := by
    rw [iter_comp]
    simpa only [show [b,a]=[b]++[a] by rfl,iter_append] using iter_infix sep r n hbc
  obtain ⟨d,hd⟩ := left_context (iter_ne_nil sep r n (by simp : [b] ≠ [])) hv
  exact ⟨d,n+k,c,hd.trans hh⟩
private theorem d6sync36 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_closed (sep : α) (r : α → List α)
    (hext : ∀ v ∈ lang sep r, ∃ a : α, a::v ∈ lang sep r)
    {v : List α} (hv : v ∈ lang sep r) : code sep r v ∈ lang sep r := by
  obtain ⟨a,ha⟩ := hext v hv
  apply lang_factorial sep r _ (sigma_closed sep r ha)
  refine ⟨r a,[],?_⟩
  simp [D6.RichImageEdges.sigma_cons,code_tail,sigma]
private theorem d6sync37 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem palindromic_hull (sep : α) (r : α → List α)
    (hext : ∀ v ∈ lang sep r, ∃ a : α, a::v ∈ lang sep r)
    (hpal : ∀ a, (r a).reverse = r a) (n : ℕ) (a : α) :
    ∃ P : List α, P ∈ lang sep r ∧ P.reverse=P ∧ iter sep r n [a] <:+: P := by
  induction n with
  | zero => exact ⟨[a],singleton_mem sep r a,rfl,List.infix_rfl⟩
  | succ n ih =>
    obtain ⟨P,hP,hpalP,hsub⟩ := ih
    refine ⟨code sep r P,code_closed sep r hext hP,?_,?_⟩
    · rw [←code_reverse sep r hpal P,hpalP]
    · apply (hsub.flatMap (fun a => r a++[sep])).trans
      rw [code_tail]
      exact (List.suffix_cons sep (sigma sep r P)).isInfix
private theorem d6sync38 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem lang_reversal (sep : α) (r : α → List α)
    (hext : ∀ v ∈ lang sep r, ∃ a : α, a::v ∈ lang sep r)
    (hpal : ∀ a, (r a).reverse = r a) :
    ∀ w ∈ lang sep r, w.reverse ∈ lang sep r := by
  rintro w ⟨n,a,hw⟩
  obtain ⟨P,hP,hpalP,hsub⟩ := palindromic_hull sep r hext hpal n a
  apply lang_factorial sep r P hP
  simpa only [hpalP] using (hw.trans hsub).reverse
private theorem d6sync39 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem lang_biextendible (sep : α) (r : α → List α)
    (hext : ∀ v ∈ lang sep r, ∃ a : α, a::v ∈ lang sep r)
    (hpal : ∀ a, (r a).reverse = r a) :
    ∀ v ∈ lang sep r, ∃ a b : α, a::(v++[b]) ∈ lang sep r := by
  intro v hv
  obtain ⟨b,hb⟩ := hext v.reverse (lang_reversal sep r hext hpal v hv)
  have hbr : v++[b] ∈ lang sep r := by
    simpa only [List.reverse_cons,List.reverse_reverse] using lang_reversal sep r hext hpal _ hb
  obtain ⟨a,ha⟩ := hext _ hbr
  exact ⟨a,b,ha⟩
private theorem d6sync40 : True := True.intro
end

end D6.RichLanguage

namespace D6.RichSourceData
open D6.RichLanguage

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def r10 : Fin 10 → List (Fin 10) := ![[1],[2],[3],[4],[5],[6],[7],[8],[9],[9,9]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def r9 : Fin 9 → List (Fin 9) := ![[1],[2],[3],[4],[5],[6],[7],[8],[8,8]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem r10_nozero : ∀ a : Fin 10, (0 : Fin 10) ∉ r10 a := by decide +kernel
private theorem d6sync41 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem r9_nozero : ∀ a : Fin 9, (0 : Fin 9) ∉ r9 a := by decide +kernel
private theorem d6sync42 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem r10_pal : ∀ a : Fin 10, (r10 a).reverse=r10 a := by decide +kernel
private theorem d6sync43 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem r9_pal : ∀ a : Fin 9, (r9 a).reverse=r9 a := by decide +kernel
private theorem d6sync44 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem r10_inj : Function.Injective r10 := by
  change ∀ a b : Fin 10, r10 a=r10 b → a=b
  decide +kernel
private theorem d6sync45 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem r9_inj : Function.Injective r9 := by
  change ∀ a b : Fin 9, r9 a=r9 b → a=b
  decide +kernel
private theorem d6sync46 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem r10_cover : ∀ a : Fin 10, ∃ b, a ∈ r10 b++[0] := by decide +kernel
private theorem d6sync47 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem r9_cover : ∀ a : Fin 9, ∃ b, a ∈ r9 b++[0] := by decide +kernel
private theorem d6sync48 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem r10_pred (a : Fin 10) : ∃ b, [b,a] ∈ lang 0 r10 := by
  fin_cases a
  · exact ⟨1,1,0,by decide +kernel⟩
  · exact ⟨0,2,0,by decide +kernel⟩
  · exact ⟨0,3,0,by decide +kernel⟩
  · exact ⟨0,4,0,by decide +kernel⟩
  · exact ⟨0,5,0,by decide +kernel⟩
  · exact ⟨0,6,0,by decide +kernel⟩
  · exact ⟨0,7,0,by decide +kernel⟩
  · exact ⟨0,8,0,by decide +kernel⟩
  · exact ⟨0,9,0,by decide +kernel⟩
  · exact ⟨9,10,0,by decide +kernel⟩
private theorem d6sync49 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem r9_pred (a : Fin 9) : ∃ b, [b,a] ∈ lang 0 r9 := by
  fin_cases a
  · exact ⟨1,1,0,by decide +kernel⟩
  · exact ⟨0,2,0,by decide +kernel⟩
  · exact ⟨0,3,0,by decide +kernel⟩
  · exact ⟨0,4,0,by decide +kernel⟩
  · exact ⟨0,5,0,by decide +kernel⟩
  · exact ⟨0,6,0,by decide +kernel⟩
  · exact ⟨0,7,0,by decide +kernel⟩
  · exact ⟨0,8,0,by decide +kernel⟩
  · exact ⟨8,9,0,by decide +kernel⟩
private theorem d6sync50 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source10_left : ∀ v ∈ lang 0 r10, ∃ a, a::v ∈ lang 0 r10 :=
  lang_left_extendible 0 r10 r10_pred
private theorem d6sync51 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source9_left : ∀ v ∈ lang 0 r9, ∃ a, a::v ∈ lang 0 r9 :=
  lang_left_extendible 0 r9 r9_pred
private theorem d6sync52 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source10_biextendible : ∀ v ∈ lang 0 r10, ∃ a b, a::(v++[b]) ∈ lang 0 r10 :=
  lang_biextendible 0 r10 source10_left r10_pal
private theorem d6sync53 : True := True.intro
end

end D6.RichSourceData

namespace D6.RichImageEdges
open List
variable {α β : Type*} [DecidableEq β]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem infix_marker_split {sep : β} {T X Y : List β} (hT : sep ∉ T)
    (h : T <:+: X++sep::Y) : T <:+: X ∨ T <:+: Y := by
  obtain ⟨P,Q,h⟩ := h
  rw [List.append_assoc] at h
  rcases List.append_eq_append_iff.mp h with ⟨a',hA,hS⟩ | ⟨c',hX',hR⟩
  · rcases List.append_eq_append_iff.mp hS with ⟨e,he₁,he₂⟩ | ⟨f,hf₁,hf₂⟩
    · left; exact ⟨P,e,by rw [hA,he₁]; simp⟩
    · cases f with
      | nil => left; simp at hf₁; exact ⟨P,[],by rw [hA,hf₁]; simp⟩
      | cons b f =>
        simp at hf₂; obtain ⟨rfl,-⟩ := hf₂
        exact absurd (by rw [hf₁]; simp) hT
  · cases c' with
    | nil =>
      simp at hR
      cases T with
      | nil => left; exact ⟨[],X,by simp⟩
      | cons t T => simp at hR; obtain ⟨rfl,-⟩ := hR; simp at hT
    | cons b c'' =>
      simp at hR; obtain ⟨rfl,hR⟩ := hR
      right; exact ⟨c'',Q,by rw [hR]; simp⟩
private theorem d6sync54 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma infix_body_of_free (sep : β) (r : α → List β) {T : List β} (hT : sep ∉ T) :
    ∀ u : List α, T <:+: sigma sep r u → T=[] ∨ ∃ c ∈ u, T <:+: r c
  | [],h => by left; simpa [sigma] using h
  | c::u,h => by
    rw [D6.RichImageEdges.sigma_cons] at h
    rcases infix_marker_split hT h with h | h
    · right; exact ⟨c,by simp,h⟩
    · rcases infix_body_of_free sep r hT u h with h | ⟨e,he,h⟩
      · left; exact h
      · right; exact ⟨e,by simp [he],h⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem image_edge_free_iff (L : Set (List α))
    (hext : ∀ u ∈ L, ∃ e, e::u ∈ L) (hall : ∀ c : α, [c] ∈ L)
    (sep : β) (r : α → List β) (hzero : ∀ a, sep ∉ r a)
    (w : List β) (hw : sep ∉ w) (y z : β) :
    Edge (ImageLanguage L sep r) w y z ↔
      ∃ c : α, [y]++w++[z] <:+: sep::(r c++[sep]) := by
  constructor
  · rintro ⟨u,hu,P,Q,h⟩
    by_cases hy : y=sep
    · subst y
      have h' : sigma sep r u = P++sep::(w++z::Q) := by rw [←h]; simp
      obtain ⟨u₁,u₂,rfl,-,h₂⟩ := sigma_split sep r hzero u _ _ h'
      cases u₂ with
      | nil => simp [sigma] at h₂
      | cons d u₄ =>
        rw [D6.RichImageEdges.sigma_cons] at h₂
        obtain ⟨t,ht⟩ := prefix_block_of hw h₂
        exact ⟨d,[],t,by simp [←ht]⟩
    · by_cases hz : z=sep
      · subst z
        have h' : sigma sep r u = (P++y::w)++sep::Q := by rw [←h]; simp
        obtain ⟨u₁,u₂,rfl,h₁,-⟩ := sigma_split sep r hzero u _ _ h'
        have hu₁ : u₁ ≠ [] := by rintro rfl; simp [sigma] at h₁
        obtain ⟨u₅,c,rfl⟩ := exists_concat hu₁
        rw [sigma_concat] at h₁
        have h₁' : P++y::w = sigma sep r u₅++r c := by
          have h₂' : (P++y::w)++[sep] = (sigma sep r u₅++r c)++[sep] := by
            simpa [List.append_assoc] using h₁.symm
          exact (List.append_left_inj [sep]).mp h₂'
        have hS : sigma sep r u₅=[] ∨ ∃ S',sigma sep r u₅=S'++[sep] := by
          rcases eq_or_ne u₅ [] with rfl | hne
          · left; rfl
          · right; exact sigma_last sep r hne
        obtain ⟨t,ht⟩ := suffix_pad_of hw hS h₁'
        refine ⟨c,t,[],?_⟩
        rw [show sep::(r c++[sep]) = (sep::r c)++[sep] by simp,←ht]
        simp
      · have hT : sep ∉ [y]++w++[z] := by simp [hw,Ne.symm hy,Ne.symm hz]
        rcases infix_body_of_free sep r hT u ⟨P,Q,h⟩ with h₀ | ⟨c,-,hc⟩
        · simp at h₀
        · exact ⟨c,hc.trans ⟨[sep],[sep],by simp⟩⟩
  · rintro ⟨c,hc⟩
    obtain ⟨e,he⟩ := hext _ (hall c)
    refine ⟨[e,c],he,hc.trans ?_⟩
    exact ⟨r e,[],by simp [sigma,List.append_assoc]⟩
private theorem d6sync55 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma first_marker_split (sep : β) : ∀ w : List β, sep ∈ w →
    ∃ x R, w=x++sep::R ∧ sep ∉ x
  | [],h => by simp at h
  | a::w,h => by
    by_cases ha : a=sep
    · exact ⟨[],w,by simp [ha],by simp⟩
    · have hw : sep ∈ w := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm ha
        · exact h
      obtain ⟨x,R,rfl,hx⟩ := first_marker_split sep w hw
      exact ⟨a::x,R,rfl,by simp [hx,Ne.symm ha]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma last_marker_split (sep : β) : ∀ R : List β,
    ∃ M B, R=M++B ∧ sep ∉ B ∧ (M=[] ∨ ∃ M',M=M'++[sep])
  | [] => ⟨[],[],rfl,by simp,Or.inl rfl⟩
  | a::R => by
    obtain ⟨M,B,rfl,hB,hM⟩ := last_marker_split sep R
    rcases hM with rfl | ⟨M',rfl⟩
    · by_cases ha : a=sep
      · exact ⟨[sep],B,by simp [ha],hB,Or.inr ⟨[],rfl⟩⟩
      · exact ⟨[],a::B,rfl,by simp [hB,Ne.symm ha],Or.inl rfl⟩
    · exact ⟨a::M'++[sep],B,by simp,hB,Or.inr ⟨a::M',rfl⟩⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem image_parse (L : Set (List α)) (sep : β) (r : α → List β)
    (hzero : ∀ a, sep ∉ r a) (w : List β) (hw : w ∈ ImageLanguage L sep r)
    (hsep : sep ∈ w) :
    ∃ x v B, sep ∉ x ∧ sep ∉ B ∧ w=x++sep::(sigma sep r v++B) := by
  obtain ⟨x,R,rfl,hx⟩ := first_marker_split sep w hsep
  obtain ⟨M,B,rfl,hB,hM⟩ := last_marker_split sep R
  obtain ⟨u,-,P,Q,h⟩ := hw
  have h' : sigma sep r u = (P++x)++sep::(M++(B++Q)) := by rw [←h]; simp
  obtain ⟨u₁,u₂,rfl,-,h₂⟩ := sigma_split sep r hzero u _ _ h'
  rcases hM with rfl | ⟨M',rfl⟩
  · exact ⟨x,[],B,hx,hB,by simp [sigma]⟩
  · have h₂' : sigma sep r u₂ = M'++sep::(B++Q) := by rw [h₂]; simp
    obtain ⟨v,u₃,rfl,hv,-⟩ := sigma_split sep r hzero u₂ _ _ h₂'
    exact ⟨x,v,B,hx,hB,by rw [hv]⟩
private theorem d6sync56 : True := True.intro
end

end D6.RichImageEdges

namespace D6.RichGraphs
open List D6.RichImageEdges D6.RichLanguage D6.RichSourceData
variable {α β : Type*}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Bispecial (L : Set (List α)) (w : List α) : Prop :=
  (∃ a a' b b', a ≠ a' ∧ Edge L w a b ∧ Edge L w a' b') ∧
  (∃ a a' b b', b ≠ b' ∧ Edge L w a b ∧ Edge L w a' b')


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem suffix_same_len {s P : List α} {y y' : α}
    (h₁ : y::s <:+ P) (h₂ : y'::s <:+ P) : y=y' := by
  have hh := (List.suffix_of_suffix_length_le h₁ h₂ (by simp)).eq_of_length_le (by simp)
  simpa using hh
private theorem d6sync57 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem prefix_same_len {s P : List α} {y y' : α}
    (h₁ : s++[y] <+: P) (h₂ : s++[y'] <+: P) : y=y' := by
  have hh := (List.prefix_of_prefix_length_le h₁ h₂ (by simp)).eq_of_length_le (by simp)
  simpa using hh
private theorem d6sync58 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem common_suffix {P Q s t : List α} {y y' z z' : α} (hy : y ≠ y') (hz : z ≠ z')
    (h₁ : y::s <:+ P) (h₂ : y'::s <:+ Q) (h₃ : z::t <:+ P) (h₄ : z'::t <:+ Q) :
    s=t := by
  have key : ∀ {s t : List α} {y y' z z' : α}, y ≠ y' → y::s <:+ P → y'::s <:+ Q →
      z::t <:+ P → z'::t <:+ Q → s.length < t.length → False := by
    intro s t y y' z z' hy h₁ h₂ h₃ h₄ hl
    have ht : t <:+ P := (List.suffix_cons z t).trans h₃
    have ht' : t <:+ Q := (List.suffix_cons z' t).trans h₄
    have a₁ := List.suffix_of_suffix_length_le h₁ ht (by simp; omega)
    have a₂ := List.suffix_of_suffix_length_le h₂ ht' (by simp; omega)
    exact hy (suffix_same_len a₁ a₂)
  rcases lt_trichotomy s.length t.length with hl | hl | hl
  · exact (key hy h₁ h₂ h₃ h₄ hl).elim
  · have hs : s <:+ P := (List.suffix_cons y s).trans h₁
    have ht : t <:+ P := (List.suffix_cons z t).trans h₃
    exact (List.suffix_of_suffix_length_le hs ht hl.le).eq_of_length_le hl.ge
  · exact (key hz h₃ h₄ h₁ h₂ hl).elim
private theorem d6sync59 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem image_bispecial_parent [DecidableEq β] (L : Set (List α))
    (hfac : ∀ u ∈ L, ∀ v, v <:+: u → v ∈ L) (hext : ∀ u ∈ L, ∃ e, e::u ∈ L)
    (sep : β) (r : α → List β) (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (x B : List β) (v : List α) (hx : sep ∉ x) (hB : sep ∉ B)
    (hbs : Bispecial (ImageLanguage L sep r) (x++sep::(sigma sep r v++B))) :
    Bispecial L v := by
  constructor
  · obtain ⟨y,y',z,z',hne,h₁,h₂⟩ := hbs.1
    obtain ⟨c,d,hcd,hc,hd⟩ := (image_edge_iff L hfac hext sep r hzero hinj x B v hx hB y z).mp h₁
    obtain ⟨c',d',hc'd',hc',hd'⟩ := (image_edge_iff L hfac hext sep r hzero hinj x B v hx hB y' z').mp h₂
    refine ⟨c,c',d,d',?_,hcd,hc'd'⟩
    intro he
    subst c'
    exact hne (suffix_same_len hc hc')
  · obtain ⟨y,y',z,z',hne,h₁,h₂⟩ := hbs.2
    obtain ⟨c,d,hcd,hc,hd⟩ := (image_edge_iff L hfac hext sep r hzero hinj x B v hx hB y z).mp h₁
    obtain ⟨c',d',hc'd',hc',hd'⟩ := (image_edge_iff L hfac hext sep r hzero hinj x B v hx hB y' z').mp h₂
    refine ⟨c,c',d,d',?_,hcd,hc'd'⟩
    intro he
    subst d'
    exact hne (prefix_same_len hd hd')
private theorem d6sync60 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev L10 := lang (0 : Fin 10) r10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def G0 (a b : Fin 10) : Prop :=
  (a=0 ∧ b≠0) ∨ (a≠0 ∧ b=0) ∨ (a=9 ∧ b=9)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def GLast (a b : Fin 10) : Prop :=
  (a=0 ∧ b=0) ∨ (a=0 ∧ b=9) ∨ (a=9 ∧ b=0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem graph0_data : ∀ a b : Fin 10,
    (∃ c : Fin 10, [a]++([] : List (Fin 10))++[b] <:+: 0::(r10 c++[0])) ↔ G0 a b := by
  unfold G0
  decide +kernel
private theorem d6sync61 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem graphL_data : ∀ a b : Fin 10,
    (∃ c : Fin 10, [a]++[9]++[b] <:+: 0::(r10 c++[0])) ↔ GLast a b := by
  unfold GLast
  decide +kernel
private theorem d6sync62 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem singleton_data : ∀ j a b : Fin 10, j ≠ 9 →
    (∃ c : Fin 10, [a]++[j]++[b] <:+: 0::(r10 c++[0])) → a=0 ∧ b=0 := by
  decide +kernel
private theorem d6sync63 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem free_edge10 (w : List (Fin 10)) (hw : (0 : Fin 10) ∉ w) (a b : Fin 10) :
    Edge L10 w a b ↔ ∃ c : Fin 10, [a]++w++[b] <:+: 0::(r10 c++[0]) := by
  have he : Edge L10 w a b ↔ Edge (ImageLanguage L10 0 r10) w a b := by
    rw [←lang_image 0 r10 r10_cover]
  exact he.trans (image_edge_free_iff L10 source10_left (singleton_mem 0 r10) 0 r10 r10_nozero w hw a b)
private theorem d6sync64 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem graph_empty10 (a b : Fin 10) : Edge L10 [] a b ↔ G0 a b :=
  (free_edge10 [] (by simp) a b).trans (graph0_data a b)
private theorem d6sync65 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem graph_last10 (a b : Fin 10) : Edge L10 [9] a b ↔ GLast a b :=
  (free_edge10 [9] (by decide) a b).trans (graphL_data a b)
private theorem d6sync66 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem length_two_edge (w : List (Fin 10)) (hlen : w.length=2) (hw : (0 : Fin 10) ∉ w)
    (a b : Fin 10) (he : Edge L10 w a b) : a=0 ∧ b=0 := by
  obtain ⟨c,hc⟩ := (free_edge10 w hw a b).mp he
  have hl := hc.length_le
  fin_cases c <;> norm_num [r10,hlen] at hl
  have hc' : [a]++w++[b] <:+: ([0,9,9,0] : List (Fin 10)) := by simpa [r10] using hc
  have hh : [a]++w++[b] = ([0,9,9,0] : List (Fin 10)) := hc'.eq_of_length (by simp [hlen])
  change a::(w++[b]) = 0::([9,9]++[0]) at hh
  exact ⟨(List.cons.inj hh).1,(List.append_singleton_inj.mp (List.cons.inj hh).2).2⟩
private theorem d6sync67 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem zero_free_bispecial10 (w : List (Fin 10)) (hw : (0 : Fin 10) ∉ w)
    (hbs : Bispecial L10 w) : w=[] ∨ w=[9] := by
  obtain ⟨a,a',b,b',hne,h₁,h₂⟩ := hbs.1
  obtain ⟨c,hc⟩ := (free_edge10 w hw a b).mp h₁
  have hlen := hc.length_le
  have hmax : (0::(r10 c++[0])).length ≤ 4 := by fin_cases c <;> decide
  have hwlen : w.length ≤ 2 := by simp only [List.length_append,List.length_singleton] at hlen; omega
  rcases Nat.eq_zero_or_pos w.length with h0 | h0
  · exact Or.inl (List.length_eq_zero_iff.mp h0)
  by_cases h1 : w.length=1
  · obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp h1
    by_cases hj : j=9
    · exact Or.inr (by rw [hj])
    · have ha := (singleton_data j a b hj ((free_edge10 [j] hw a b).mp h₁)).1
      have ha' := (singleton_data j a' b' hj ((free_edge10 [j] hw a' b').mp h₂)).1
      exact False.elim (hne (ha.trans ha'.symm))
  · have ht : w.length=2 := by omega
    have ha := (length_two_edge w ht hw a b h₁).1
    have ha' := (length_two_edge w ht hw a' b' h₂).1
    exact False.elim (hne (ha.trans ha'.symm))
private theorem d6sync68 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def canon (c d : Fin 10) : List (Fin 10) :=
  if (c=8 ∧ d=9) ∨ (c=9 ∧ d=8) then [9] else []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem canon_shape (c d : Fin 10) : canon c d=[] ∨ canon c d=[9] := by
  unfold canon; split_ifs <;> simp
private theorem d6sync69 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem canon_witness : ∀ c d : Fin 10, c ≠ d → ∃ y y' : Fin 10,
    y ≠ y' ∧ y::canon c d <:+ 0::r10 c ∧ y'::canon c d <:+ 0::r10 d := by
  decide +kernel
private theorem d6sync70 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source_suffix_branch (x : List (Fin 10)) (c d y y' : Fin 10)
    (hne : y ≠ y') (hc : y::x <:+ 0::r10 c) (hd : y'::x <:+ 0::r10 d) :
    x=[] ∨ x=[9] := by
  have hcd : c ≠ d := by intro h; subst d; exact hne (suffix_same_len hc hd)
  obtain ⟨z,z',hnz,hz,hz'⟩ := canon_witness c d hcd
  have he : x=canon c d := common_suffix hne hnz hc hd hz hz'
  rw [he]
  exact canon_shape c d
private theorem d6sync71 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source_prefix_branch (B : List (Fin 10)) (c d y y' : Fin 10)
    (hne : y ≠ y') (hc : B++[y] <+: r10 c++[0]) (hd : B++[y'] <+: r10 d++[0]) :
    B=[] ∨ B=[9] := by
  have hc' : y::B.reverse <:+ 0::r10 c := by
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,r10_pal] using hc.reverse
  have hd' : y'::B.reverse <:+ 0::r10 d := by
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,r10_pal] using hd.reverse
  rcases source_suffix_branch B.reverse c d y y' hne hc' hd' with h | h
  · left; simpa only [List.reverse_reverse,List.reverse_nil] using congrArg List.reverse h
  · right; simpa only [List.reverse_reverse,List.reverse_singleton] using congrArg List.reverse h
private theorem d6sync72 : True := True.intro
end

end D6.RichGraphs

namespace D6.RichGraphs
open List D6.RichImageEdges D6.RichLanguage D6.RichSourceData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def affix (b : Bool) : List (Fin 10) := if b then [9] else []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def child (v : List (Fin 10)) (l r : Bool) : List (Fin 10) :=
  affix l++0::(sigma 0 r10 v++affix r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def endpoint (flag : Bool) (c : Fin 10) : Option (Fin 10) :=
  if flag then if c=8 then some 0 else if c=9 then some 9 else none
  else some (if c=9 then 9 else c+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem left_local : ∀ (l : Bool) (c y : Fin 10),
    (y::affix l <:+ 0::r10 c) ↔ endpoint l c=some y := by decide +kernel
private theorem d6sync73 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem right_local : ∀ (r : Bool) (c y : Fin 10),
    (affix r++[y] <+: r10 c++[0]) ↔ endpoint r c=some y := by decide +kernel
private theorem d6sync74 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem child_edge (v : List (Fin 10)) (l r : Bool) (y z : Fin 10) :
    Edge L10 (child v l r) y z ↔ ∃ c d : Fin 10,
      Edge L10 v c d ∧ endpoint l c=some y ∧ endpoint r d=some z := by
  have he : Edge L10 (child v l r) y z ↔ Edge (ImageLanguage L10 0 r10) (child v l r) y z := by
    rw [←lang_image 0 r10 r10_cover]
  apply he.trans
  have hx : (0 : Fin 10) ∉ affix l := by cases l <;> decide
  have hB : (0 : Fin 10) ∉ affix r := by cases r <;> decide
  simpa only [child,left_local,right_local,Edge] using
    image_edge_iff L10 (lang_factorial 0 r10) source10_left 0 r10 r10_nozero r10_inj
      (affix l) (affix r) v hx hB y z
private theorem d6sync75 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem sigma_length10 (v : List (Fin 10)) : 2*v.length ≤ (sigma 0 r10 v).length := by
  induction v with
  | nil => simp [sigma]
  | cons a v ih =>
    have ha : 2 ≤ (r10 a++[0]).length := by fin_cases a <;> decide
    simp only [D6.RichImageEdges.sigma_cons,List.length_append,List.length_cons,List.length_singleton,List.length_nil] at *
    omega
private theorem d6sync76 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem child_longer (v : List (Fin 10)) (l r : Bool) : v.length < (child v l r).length := by
  have hh := sigma_length10 v
  simp only [child,List.length_append,List.length_cons]
  omega
private theorem d6sync77 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem exists_affix (x : List (Fin 10)) (hx : x=[] ∨ x=[9]) : ∃ b : Bool, x=affix b := by
  rcases hx with h | h
  · exact ⟨false,by simpa [affix] using h⟩
  · exact ⟨true,by simpa [affix] using h⟩
private theorem d6sync78 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bispecial_desub10 (w : List (Fin 10)) (hsep : (0 : Fin 10) ∈ w)
    (hb : Bispecial L10 w) : ∃ v : List (Fin 10), ∃ l r : Bool,
      w=child v l r ∧ Bispecial L10 v ∧ v.length < w.length := by
  have hw : w ∈ L10 := by
    obtain ⟨a,a',b,b',hne,h₁,h₂⟩ := hb.1
    exact lang_factorial 0 r10 _ h₁ _ ⟨[a],[b],by simp⟩
  have hwi : w ∈ ImageLanguage L10 0 r10 := by
    rw [←lang_image 0 r10 r10_cover]
    exact hw
  have hbi : Bispecial (ImageLanguage L10 0 r10) w := by
    rw [←lang_image 0 r10 r10_cover]
    exact hb
  obtain ⟨x,v,B,hx,hB,hwparse⟩ := image_parse L10 0 r10 r10_nozero w hwi hsep
  subst w
  have hparent := image_bispecial_parent L10 (lang_factorial 0 r10) source10_left
    0 r10 r10_nozero r10_inj x B v hx hB hbi
  have hxs : x=[] ∨ x=[9] := by
    obtain ⟨y,y',z,z',hne,h₁,h₂⟩ := hbi.1
    obtain ⟨c,d,hcd,hc,hd⟩ :=
      (image_edge_iff L10 (lang_factorial 0 r10) source10_left 0 r10 r10_nozero r10_inj
        x B v hx hB y z).mp h₁
    obtain ⟨c',d',hc'd',hc',hd'⟩ :=
      (image_edge_iff L10 (lang_factorial 0 r10) source10_left 0 r10 r10_nozero r10_inj
        x B v hx hB y' z').mp h₂
    exact source_suffix_branch x c c' y y' hne hc hc'
  have hBs : B=[] ∨ B=[9] := by
    obtain ⟨y,y',z,z',hne,h₁,h₂⟩ := hbi.2
    obtain ⟨c,d,hcd,hc,hd⟩ :=
      (image_edge_iff L10 (lang_factorial 0 r10) source10_left 0 r10 r10_nozero r10_inj
        x B v hx hB y z).mp h₁
    obtain ⟨c',d',hc'd',hc',hd'⟩ :=
      (image_edge_iff L10 (lang_factorial 0 r10) source10_left 0 r10 r10_nozero r10_inj
        x B v hx hB y' z').mp h₂
    exact source_prefix_branch B d d' z z' hne hd hd'
  obtain ⟨l,hl⟩ := exists_affix x hxs
  obtain ⟨r,hr⟩ := exists_affix B hBs
  have he : x++0::(sigma 0 r10 v++B) = child v l r := by rw [hl,hr]; rfl
  refine ⟨v,l,r,he,hparent,?_⟩
  simpa only [←he] using child_longer v l r
private theorem d6sync79 : True := True.intro
end

end D6.RichGraphs


namespace D6.RichGraphModel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev Letter := Fin 10
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev Graph := Finset (Letter × Letter)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def endpoint (flag : Bool) (c : Letter) : Option Letter :=
  if flag then if c=8 then some 0 else if c=9 then some 9 else none
  else some (if c=9 then 9 else c+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def edgeImage (l r : Bool) (p : Letter × Letter) : Graph :=
  match endpoint l p.1,endpoint r p.2 with
  | some a,some b => {(a,b)}
  | _,_ => ∅

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def transfer (G : Graph) (l r : Bool) : Graph := G.biUnion (edgeImage l r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def isBisp (G : Graph) : Bool :=
  decide (2 ≤ (G.image Prod.fst).card ∧ 2 ≤ (G.image Prod.snd).card)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def star (c : Fin 9) : Graph :=
  ((Finset.univ.filter (fun j : Letter => c.castSucc < j)).biUnion
    (fun j => {(c.castSucc,j),(j,c.castSucc)})) ∪ {(9,9)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def corner (a b : Fin 9) : Fin 4 → Graph :=
  ![{(a.castSucc,9),(9,b.castSucc),(9,9)},
    {(a.castSucc,b.castSucc),(9,b.castSucc),(9,9)},
    {(a.castSucc,b.castSucc),(a.castSucc,9),(9,9)},
    {(a.castSucc,b.castSucc),(a.castSucc,9),(9,b.castSucc)}]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem mem_transfer (G : Graph) (l r : Bool) (y z : Letter) :
    (y,z) ∈ transfer G l r ↔ ∃ c d : Letter,
      (c,d) ∈ G ∧ endpoint l c=some y ∧ endpoint r d=some z := by
  constructor
  · intro h
    obtain ⟨⟨c,d⟩,hcd,hmem⟩ := Finset.mem_biUnion.mp h
    cases hl : endpoint l c with
    | none => simp [edgeImage,hl] at hmem
    | some a =>
      cases hr : endpoint r d with
      | none => simp [edgeImage,hl,hr] at hmem
      | some b =>
        have he : y=a ∧ z=b := by simpa [edgeImage,hl,hr] using hmem
        rcases he with ⟨rfl,rfl⟩
        exact ⟨c,d,hcd,hl,hr⟩
  · rintro ⟨c,d,hcd,hl,hr⟩
    exact Finset.mem_biUnion.mpr ⟨(c,d),hcd,by simp [edgeImage,hl,hr]⟩
private theorem d6sync80 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem corner_flags : ∀ (a b : Fin 9) (k : Fin 4) (l r : Bool),
    isBisp (transfer (corner a b k) l r)=true →
      l=decide (a=8) ∧ r=decide (b=8) := by decide +kernel
private theorem d6sync81 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem corner_next : ∀ (a b : Fin 9) (k : Fin 4),
    transfer (corner a b k) (decide (a=8)) (decide (b=8)) = corner (a+1) (b+1) k := by
  decide +kernel
private theorem d6sync82 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem star_main : ∀ c : Fin 8,
    transfer (star c.castSucc) false false=star c.succ := by decide +kernel
private theorem d6sync83 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem star_left : ∀ c : Fin 8,
    transfer (star c.castSucc) true false=corner 0 c.succ 1 := by decide +kernel
private theorem d6sync84 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem star_right : ∀ c : Fin 8,
    transfer (star c.castSucc) false true=corner c.succ 0 2 := by decide +kernel
private theorem d6sync85 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem star_both : ∀ c : Fin 8,
    transfer (star c.castSucc) true true={(9,9)} := by decide +kernel
private theorem d6sync86 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem singleton_not_bispecial : isBisp {(9,9)}=false := by decide +kernel
private theorem d6sync87 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem last_star : star 8=corner 8 8 0 := by decide +kernel
private theorem d6sync88 : True := True.intro
end

end D6.RichGraphModel
namespace D6.RichGraphBridge
open List D6.RichImageEdges D6.RichSourceData D6.RichGraphs D6.RichGraphModel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def HasGraph (v : List (Fin 10)) (G : Graph) : Prop :=
  ∀ a b : Fin 10, Edge L10 v a b ↔ (a,b) ∈ G

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem semantic_bispecial {v : List (Fin 10)} {G : Graph} (hv : HasGraph v G) :
    Bispecial L10 v ↔ isBisp G=true := by
  simp only [isBisp,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,a',b,b',hne,h₁,h₂⟩,⟨c,c',d,d',hnd,h₃,h₄⟩⟩
    constructor
    · apply Nat.succ_le_of_lt
      exact Finset.one_lt_card.mpr ⟨a,Finset.mem_image.mpr ⟨(a,b),(hv a b).mp h₁,rfl⟩,
        a',Finset.mem_image.mpr ⟨(a',b'),(hv a' b').mp h₂,rfl⟩,hne⟩
    · apply Nat.succ_le_of_lt
      exact Finset.one_lt_card.mpr ⟨d,Finset.mem_image.mpr ⟨(c,d),(hv c d).mp h₃,rfl⟩,
        d',Finset.mem_image.mpr ⟨(c',d'),(hv c' d').mp h₄,rfl⟩,hnd⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨a,ha,a',ha',hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hl)
    obtain ⟨d,hd,d',hd',hnd⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hr)
    obtain ⟨⟨c,b⟩,hcb,hca⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨c',b'⟩,hcb',hca'⟩ := Finset.mem_image.mp ha'
    obtain ⟨⟨e,f⟩,hef,hfd⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨e',f'⟩,hef',hfd'⟩ := Finset.mem_image.mp hd'
    subst a; subst a'; subst d; subst d'
    exact ⟨⟨c,c',b,b',hne,(hv c b).mpr hcb,(hv c' b').mpr hcb'⟩,
      ⟨e,e',f,f',hnd,(hv e f).mpr hef,(hv e' f').mpr hef'⟩⟩
private theorem d6sync89 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem graph_child {v : List (Fin 10)} {G : Graph} (hv : HasGraph v G) (l r : Bool) :
    HasGraph (child v l r) (transfer G l r) := by
  intro y z
  rw [child_edge,mem_transfer]
  change ∀ a b : Fin 10, Edge L10 v a b ↔ (a,b) ∈ G at hv
  simp only [hv,D6.RichGraphs.endpoint,D6.RichGraphModel.endpoint]
private theorem d6sync90 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem graph_seed_empty : HasGraph [] (D6.RichGraphModel.star 0) := by
  intro a b
  rw [graph_empty10]
  change G0 a b ↔ (a,b) ∈ D6.RichGraphModel.star 0
  revert a b
  unfold G0
  decide +kernel
private theorem d6sync91 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem graph_seed_last : HasGraph [9] (corner 0 0 3) := by
  intro a b
  rw [graph_last10]
  change GLast a b ↔ (a,b) ∈ corner 0 0 3
  revert a b
  unfold GLast
  decide +kernel
private theorem d6sync92 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Allowed (G : Graph) : Prop :=
  (∃ c : Fin 9, G=D6.RichGraphModel.star c) ∨ (∃ a b : Fin 9, ∃ k : Fin 4, G=corner a b k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem allowed_child {G : Graph} (hG : Allowed G) (l r : Bool)
    (hb : isBisp (transfer G l r)=true) : Allowed (transfer G l r) := by
  rcases hG with ⟨c,rfl⟩ | ⟨a,b,k,rfl⟩
  · by_cases hc : c=8
    · subst c
      rw [last_star] at hb ⊢
      obtain ⟨hl,hr⟩ := corner_flags 8 8 0 l r hb
      rw [hl,hr,corner_next]
      exact Or.inr ⟨0,0,0,rfl⟩
    · let d : Fin 8 := ⟨c.val,by omega⟩
      have he : c=d.castSucc := by apply Fin.ext; rfl
      rw [he] at hb ⊢
      cases l <;> cases r
      · exact Or.inl ⟨d.succ,star_main d⟩
      · exact Or.inr ⟨d.succ,0,2,star_right d⟩
      · exact Or.inr ⟨0,d.succ,1,star_left d⟩
      · rw [star_both,singleton_not_bispecial] at hb
        contradiction
  · obtain ⟨hl,hr⟩ := corner_flags a b k l r hb
    rw [hl,hr,corner_next]
    exact Or.inr ⟨a+1,b+1,k,rfl⟩
private theorem d6sync93 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem actual_graph_classification (v : List (Fin 10)) (hb : Bispecial L10 v) :
    ∃ G : Graph, HasGraph v G ∧ Allowed G := by
  induction hlen : v.length using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hz : (0 : Fin 10) ∈ v
    · obtain ⟨u,l,r,he,hu,hlt⟩ := bispecial_desub10 v hz hb
      obtain ⟨G,hG,hA⟩ := ih u.length (by omega) u hu rfl
      have hchild := graph_child hG l r
      have hbc : isBisp (transfer G l r)=true :=
        (semantic_bispecial hchild).mp (he ▸ hb)
      refine ⟨transfer G l r,?_,allowed_child hA l r hbc⟩
      simpa only [he] using hchild
    · rcases zero_free_bispecial10 v hz hb with he | he
      · subst v
        exact ⟨D6.RichGraphModel.star 0,graph_seed_empty,Or.inl ⟨0,rfl⟩⟩
      · subst v
        exact ⟨corner 0 0 3,graph_seed_last,Or.inr ⟨0,0,3,rfl⟩⟩
private theorem d6sync94 : True := True.intro
end

end D6.RichGraphBridge

namespace D6.RichReturnTransport
open List D6.RichMarkedCode D6.RichParsing D6.RichImageEdges
variable {α β : Type*}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def ProperFactor (p C : List α) : Prop :=
  ∃ U V : List α, U ≠ [] ∧ V ≠ [] ∧ C=U++p++V

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def NoInterior (p C : List α) : Prop :=
  ∀ j : ℕ, 0 < j → j+p.length < C.length → ¬p <+: C.drop j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Complete (p C : List α) : Prop :=
  p <+: C ∧ p <:+ C ∧ p.length < C.length ∧ NoInterior p C

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem proper_iff_position (p C : List α) : ProperFactor p C ↔
    ∃ j : ℕ, 0 < j ∧ j+p.length < C.length ∧ p <+: C.drop j := by
  constructor
  · rintro ⟨U,V,hU,hV,rfl⟩
    refine ⟨U.length,?_,?_,?_⟩
    · exact List.length_pos_iff_ne_nil.mpr hU
    · have hv := List.length_pos_iff_ne_nil.mpr hV
      simp only [List.length_append]
      omega
    · simp [List.append_assoc]
  · rintro ⟨j,hj,hfit,hpre⟩
    obtain ⟨V,hV⟩ := hpre
    have hu : C.take j ≠ [] := by
      intro h
      have hh := congrArg List.length h
      simp only [List.length_take,List.length_nil] at hh
      omega
    have hv : V ≠ [] := by
      intro h
      have hh := congrArg List.length hV
      simp only [List.length_append,List.length_drop,h,List.length_nil,Nat.add_zero] at hh
      omega
    refine ⟨C.take j,V,hu,hv,?_⟩
    calc
      C = C.take j++C.drop j := (List.take_append_drop j C).symm
      _ = C.take j++(p++V) := by rw [hV]
      _ = C.take j++p++V := by simp only [List.append_assoc]
private theorem d6sync95 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem noInterior_iff (p C : List α) : NoInterior p C ↔ ¬ProperFactor p C := by
  rw [proper_iff_position]
  simp only [NoInterior,not_exists,not_and]
private theorem d6sync96 : True := True.intro
end

variable [DecidableEq β]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem proper_partial (L : Set (List α))
    (hfac : ∀ u ∈ L, ∀ v, v <:+: u → v ∈ L)
    (sep : β) (r : α → List β) (x B : List β) {p C : List α}
    (hC : C ∈ L)
    (hqual : ∀ a b : α, Edge L p a b → x <:+ r a ∧ B <+: r b)
    (h : ProperFactor p C) :
    ProperFactor (x++code sep r p++B) (x++code sep r C++B) := by
  obtain ⟨U,V,hU,hV,he⟩ := h
  obtain ⟨U',a,hU'⟩ := exists_concat hU
  cases V with
  | nil => exact False.elim (hV rfl)
  | cons b V =>
    have hpab : Edge L p a b := by
      apply hfac C hC
      refine ⟨U',V,?_⟩
      rw [he,hU']
      simp [List.append_assoc]
    obtain ⟨hx,hB⟩ := hqual a b hpab
    obtain ⟨S,hS⟩ := hx
    obtain ⟨T,hT⟩ := hB
    let P := x++sep::(sigma sep r U'++S)
    let Q := T++sep::(sigma sep r V++B)
    refine ⟨P,Q,by simp [P],by simp [Q],?_⟩
    rw [he,hU',code_tail]
    change x++sep::sigma sep r ((U'++[a])++p++(b::V))++B = P++(x++code sep r p++B)++Q
    rw [sigma_append,sigma_append,sigma_concat,D6.RichImageEdges.sigma_cons,←hS,←hT]
    simp [P,Q,code_tail,sigma,List.append_assoc]
private theorem d6sync97 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_member_reflect (L : Set (List α))
    (hfac : ∀ u ∈ L, ∀ v, v <:+: u → v ∈ L)
    (sep : β) (r : α → List β) (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (p : List α) (h : code sep r p ∈ ImageLanguage L sep r) : p ∈ L := by
  obtain ⟨u,hu,hp⟩ := h
  have hs : sigma sep r u <:+: code sep r u := by
    rw [code_tail]
    exact (List.suffix_cons sep (sigma sep r u)).isInfix
  have hi := (code_infix_iff sep r hzero hinj p u).mp (hp.trans hs)
  exact hfac u hu p hi
private theorem d6sync98 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_suffix_iff (sep : β) (r : α → List β)
    (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (hpal : ∀ a, (r a).reverse=r a) (p C : List α) :
    code sep r p <:+ code sep r C ↔ p <:+ C := by
  rw [←List.reverse_prefix,←code_reverse sep r hpal p,←code_reverse sep r hpal C,
    code_prefix_iff sep r hzero hinj,List.reverse_prefix]
private theorem d6sync99 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem outer_prefix_align (sep : β) (r : α → List β)
    (x B x' B' : List β) (p C : List α) (hx : sep ∉ x) (hx' : sep ∉ x')
    (h : x++code sep r p++B <+: x'++code sep r C++B') : x=x' := by
  have hh : x++sep::(sigma sep r p++B) <+: x'++sep::(sigma sep r C++B') := by
    simpa only [code_tail,sigma,List.append_assoc,List.cons_append] using h
  exact ((gap_prefix sep x x' _ _ hx hx').mp hh).1
private theorem d6sync100 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem partial_reverse (sep : β) (r : α → List β) (hpal : ∀ a, (r a).reverse=r a)
    (x B : List β) (p : List α) :
    (x++code sep r p++B).reverse = B.reverse++code sep r p.reverse++x.reverse := by
  simp only [List.reverse_append,←code_reverse sep r hpal p,List.append_assoc]
private theorem d6sync101 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem partial_parse_return (L : Set (List α))
    (hfac : ∀ u ∈ L, ∀ v, v <:+: u → v ∈ L)
    (sep : β) (r : α → List β) (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (hpal : ∀ a, (r a).reverse=r a)
    (x B : List β) (p : List α) (hx : sep ∉ x) (hB : sep ∉ B)
    (C' : List β) (hC' : C' ∈ ImageLanguage L sep r)
    (hpre : x++code sep r p++B <+: C') (hsuf : x++code sep r p++B <:+ C') :
    ∃ C : List α, C ∈ L ∧ C'=x++code sep r C++B := by
  have hsep : sep ∈ C' := by
    apply hpre.subset
    simp [code_tail,List.mem_append]
  obtain ⟨x',C,B',hx',hB',he⟩ := image_parse L sep r hzero C' hC' hsep
  have he' : C'=x'++code sep r C++B' := by
    simpa only [code_tail,sigma,List.append_assoc,List.cons_append] using he
  have hxx : x=x' := outer_prefix_align sep r x B x' B' p C hx hx' (he' ▸ hpre)
  have hBB : B=B' := by
    apply List.reverse_injective
    have hp := hsuf.reverse
    rw [he',partial_reverse sep r hpal x B p,partial_reverse sep r hpal x' B' C] at hp
    exact outer_prefix_align sep r B.reverse x.reverse B'.reverse x'.reverse
      p.reverse C.reverse (by simpa using hB) (by simpa using hB') hp
  subst x'; subst B'
  refine ⟨C,?_,he'⟩
  apply code_member_reflect L hfac sep r hzero hinj C
  obtain ⟨u,hu,hsub⟩ := hC'
  refine ⟨u,hu,?_⟩
  have hp : code sep r C <:+: C' := by rw [he']; exact List.infix_append x _ B
  exact hp.trans hsub
private theorem d6sync102 : True := True.intro
end

end D6.RichReturnTransport

namespace D6.RichReturnTransport
open List D6.RichMarkedCode D6.RichParsing D6.RichImageEdges
variable {α β : Type*} [DecidableEq β]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem partial_prefix_reflect (sep : β) (r : α → List β)
    (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (x B : List β) (p C : List α)
    (h : x++code sep r p++B <+: x++code sep r C++B) : p <+: C := by
  have hl := h.length_le
  simp only [List.length_append] at hl
  have hlen : (code sep r p).length ≤ (code sep r C).length := by omega
  have hs : x++(code sep r p++B) <+: x++(code sep r C++B) := by
    simpa only [List.append_assoc] using h
  have ht := (List.prefix_append_right_inj x).mp hs
  have hc : code sep r p <+: code sep r C++B := (List.prefix_append _ B).trans ht
  exact (code_prefix_iff sep r hzero hinj p C).mp
    ((List.isPrefix_append_of_length hlen).mp hc)
private theorem d6sync103 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem partial_suffix_reflect (sep : β) (r : α → List β)
    (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (hpal : ∀ a, (r a).reverse=r a) (x B : List β) (p C : List α)
    (h : x++code sep r p++B <:+ x++code sep r C++B) : p <:+ C := by
  have hr := h.reverse
  rw [partial_reverse sep r hpal x B p,partial_reverse sep r hpal x B C] at hr
  have hp := partial_prefix_reflect sep r hzero hinj B.reverse x.reverse p.reverse C.reverse hr
  simpa only [List.reverse_reverse] using hp.reverse
private theorem d6sync104 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem complete_desubstitute (L : Set (List α))
    (hfac : ∀ u ∈ L, ∀ v, v <:+: u → v ∈ L)
    (sep : β) (r : α → List β) (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (hpal : ∀ a, (r a).reverse=r a) (x B : List β) (p : List α)
    (hx : sep ∉ x) (hB : sep ∉ B)
    (hqual : ∀ a b : α, Edge L p a b → x <:+ r a ∧ B <+: r b)
    (C' : List β) (hC' : C' ∈ ImageLanguage L sep r)
    (hret : Complete (x++code sep r p++B) C') :
    ∃ C : List α, C ∈ L ∧ C'=x++code sep r C++B ∧ Complete p C := by
  obtain ⟨C,hCL,he⟩ := partial_parse_return L hfac sep r hzero hinj hpal x B p hx hB
    C' hC' hret.1 hret.2.1
  have hp : p <+: C := partial_prefix_reflect sep r hzero hinj x B p C (he ▸ hret.1)
  have hs : p <:+ C := partial_suffix_reflect sep r hzero hinj hpal x B p C (he ▸ hret.2.1)
  have hlt : p.length < C.length := by
    have hle := hp.length_le
    by_contra hn
    have heq : p=C := hp.eq_of_length (by omega)
    have hh := hret.2.2.1
    rw [he,heq] at hh
    exact Nat.lt_irrefl _ hh
  have hnone : NoInterior p C := by
    apply (noInterior_iff p C).mpr
    intro hpr
    have hchild := proper_partial L hfac sep r x B hCL hqual hpr
    have hno := (noInterior_iff (x++code sep r p++B) C').mp hret.2.2.2
    rw [he] at hno
    exact hno hchild
  exact ⟨C,hCL,he,hp,hs,hlt,hnone⟩
private theorem d6sync105 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem partial_palindrome (sep : β) (r : α → List β) (hpal : ∀ a, (r a).reverse=r a)
    (B : List β) (p : List α) (hp : p.reverse=p) :
    (B.reverse++code sep r p++B).reverse = B.reverse++code sep r p++B := by
  rw [partial_reverse sep r hpal,hp,List.reverse_reverse]
private theorem d6sync106 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem partial_palindrome_reflect (sep : β) (r : α → List β)
    (hzero : ∀ a, sep ∉ r a) (hinj : Function.Injective r)
    (hpal : ∀ a, (r a).reverse=r a)
    (x B : List β) (p : List α) (hx : sep ∉ x) (hB : sep ∉ B)
    (hp : (x++code sep r p++B).reverse = x++code sep r p++B) :
    x=B.reverse ∧ p.reverse=p := by
  have hpre : B.reverse++code sep r p.reverse++x.reverse <+: x++code sep r p++B := by
    rw [←partial_reverse sep r hpal x B p,hp]
  have hBx := outer_prefix_align sep r B.reverse x.reverse x B p.reverse p
    (by simpa using hB) hx hpre
  have hh : (B.reverse++code sep r p.reverse)++B = (B.reverse++code sep r p)++B := by
    simpa only [partial_reverse sep r hpal,hBx.symm,List.reverse_reverse] using hp
  have ht := (List.append_left_inj B).mp hh
  have hc := (List.append_right_inj B.reverse).mp ht
  exact ⟨hBx.symm,code_injective sep r hzero hinj hc⟩
private theorem d6sync107 : True := True.intro
end

end D6.RichReturnTransport

namespace D6.RichHighGap
open List D6.RichMarkedCode D6.RichImageEdges D6.RichLanguage D6.RichSourceData D6.RichGraphs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def P : ℕ → List (Fin 10)
  | 0 => []
  | n+1 => code 0 r10 (P n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem P_pal (n : ℕ) : (P n).reverse=P n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [P,←code_reverse 0 r10 r10_pal,ih]
private theorem d6sync108 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bodyLetter_mem : ∀ c : Fin 10,
    (if c=9 then 9 else c+1 : Fin 10) ∈ r10 c := by decide +kernel
private theorem d6sync109 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bodyLetter_bound : ∀ (t : Fin 9) (c : Fin 10),
    (if c=9 then 9 else c+1 : Fin 10).val < t.val+1 → c.val < t.val := by decide +kernel
private theorem d6sync110 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem endpoint_bound : ∀ (t : Fin 9) (c a : Fin 10),
    D6.RichGraphs.endpoint false c=some a → t.val+1 ≤ a.val → t.val ≤ c.val := by
  decide +kernel
private theorem d6sync111 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_letters_bound (t : Fin 9) (z : List (Fin 10))
    (h : ∀ c ∈ code 0 r10 z, c.val<t.val+1) : ∀ c ∈ z, c.val<t.val := by
  intro c hc
  apply bodyLetter_bound t c
  apply h
  rw [code_tail]
  apply List.mem_cons_of_mem
  change (if c=9 then 9 else c+1 : Fin 10) ∈ z.flatMap (fun a => r10 a++[0])
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_append_left _ (bodyLetter_mem c)⟩
private theorem d6sync112 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem first_zero (t : ℕ) (ht : t≤9) (a b j : Fin 10) (v : List (Fin 10))
    (ha : 0<t) (hat : t≤a.val) (hj : j.val<t)
    (he : Edge L10 (j::v) a b) : j=0 := by
  have hpair : Edge L10 [] a j := by
    apply lang_factorial 0 r10 _ he
    exact ⟨[],v++[b],by simp [Edge]⟩
  have hg := (graph_empty10 a j).mp hpair
  rcases hg with ⟨h,-⟩ | ⟨-,h⟩ | ⟨-,h⟩
  · have hz : a.val=0 := congrArg Fin.val h
    omega
  · exact h
  · have h9 : j.val=9 := congrArg Fin.val h
    omega
private theorem d6sync113 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem edge_reverse (v : List (Fin 10)) (a b : Fin 10) (he : Edge L10 v a b) :
    Edge L10 v.reverse b a := by
  have hr := lang_reversal 0 r10 source10_left r10_pal _ he
  simpa only [Edge,List.reverse_cons,List.reverse_append,List.reverse_singleton,
    List.singleton_append,List.append_assoc,List.reverse_nil,List.nil_append,List.cons_append] using hr
private theorem d6sync114 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem framed_parent (v : List (Fin 10)) (hv : v ∈ L10)
    (hp : [0] <+: v) (hs : [0] <:+ v) :
    ∃ z : List (Fin 10), z ∈ L10 ∧ v=code 0 r10 z := by
  have hi : v ∈ ImageLanguage L10 0 r10 := by
    rw [←lang_image 0 r10 r10_cover]
    exact hv
  have hp' : ([] : List (Fin 10))++code 0 r10 []++[] <+: v := by simpa [code] using hp
  have hs' : ([] : List (Fin 10))++code 0 r10 []++[] <:+ v := by simpa [code] using hs
  obtain ⟨z,hz,he⟩ := D6.RichReturnTransport.partial_parse_return L10
    (lang_factorial 0 r10) 0 r10 r10_nozero r10_inj r10_pal [] [] []
    (by simp) (by simp) v hi hp' hs'
  exact ⟨z,hz,by simpa using he⟩
private theorem d6sync115 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem high_gap (t : ℕ) (ht : t≤9) (v : List (Fin 10)) (a b : Fin 10)
    (he : Edge L10 v a b) (ha : t≤a.val) (hb : t≤b.val)
    (hv : ∀ j ∈ v, j.val<t) : ∃ k : ℕ, k≤t ∧ v=P k := by
  induction t generalizing v a b with
  | zero =>
    have hnil : v=[] := by
      cases v with
      | nil => rfl
      | cons j v => have hj := hv j (by simp); omega
    exact ⟨0,le_rfl,hnil⟩
  | succ t ih =>
    by_cases hnil : v=[]
    · exact ⟨0,by omega,by simpa [P] using hnil⟩
    · have hp : [0] <+: v := by
        cases v with
        | nil => contradiction
        | cons j v =>
          have hj := first_zero (t+1) ht a b j v (by omega) ha (hv j (by simp)) he
          simp [hj]
      have hs : [0] <:+ v := by
        have hvr : ∀ j ∈ v.reverse, j.val<t+1 := by simpa using hv
        have hrev : [0] <+: v.reverse := by
          cases hr : v.reverse with
          | nil => exact False.elim (hnil (List.reverse_eq_nil_iff.mp hr))
          | cons j w =>
            have hj := first_zero (t+1) ht b a j w (by omega) hb
              (hvr j (by simp [hr])) (hr ▸ edge_reverse v a b he)
            simp [hj]
        simpa only [List.reverse_reverse,List.reverse_singleton] using hrev.reverse
      have hvm : v ∈ L10 := lang_factorial 0 r10 _ he _ ⟨[a],[b],by simp [Edge]⟩
      obtain ⟨z,hz,hvz⟩ := framed_parent v hvm hp hs
      have hec : Edge L10 (child z false false) a b := by simpa [child,affix,code_tail,D6.RichImageEdges.sigma,hvz] using he
      obtain ⟨c,d,hcd,hca,hdb⟩ := (child_edge z false false a b).mp hec
      let tf : Fin 9 := ⟨t,by omega⟩
      have hc : t≤c.val := endpoint_bound tf c a hca ha
      have hd : t≤d.val := endpoint_bound tf d b hdb hb
      have hzsmall : ∀ j ∈ z, j.val<t := code_letters_bound tf z (hvz ▸ hv)
      obtain ⟨k,hk,hzk⟩ := ih (by omega) z c d hcd hc hd hzsmall
      refine ⟨k+1,by omega,?_⟩
      rw [hvz,hzk,P]
private theorem d6sync116 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem high_gap_pal (t : ℕ) (ht : t≤9) (v : List (Fin 10)) (a b : Fin 10)
    (he : Edge L10 v a b) (ha : t≤a.val) (hb : t≤b.val)
    (hv : ∀ j ∈ v, j.val<t) : v.reverse=v := by
  obtain ⟨k,-,rfl⟩ := high_gap t ht v a b he ha hb hv
  exact P_pal k
private theorem d6sync117 : True := True.intro
end

end D6.RichHighGap


namespace D6.RichPalindromes
open List
variable {α : Type*} [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def palindromicFactors (w : List α) : Finset (List α) :=
  ((Finset.range (w.length + 1)).biUnion (fun i =>
    (Finset.range (w.length - i + 1)).image (fun k => (w.drop i).take k))).filter
      (fun p => p.reverse = p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem mem_palindromicFactors {p w : List α} :
    p ∈ palindromicFactors w ↔ p.reverse = p ∧ p <:+: w := by
  constructor
  · intro h
    simp only [palindromicFactors, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_image] at h
    rcases h with ⟨⟨i, hi, k, hk, rfl⟩, hp⟩
    exact ⟨hp, (List.take_prefix k (w.drop i)).isInfix.trans (List.drop_suffix i w).isInfix⟩
  · rintro ⟨hp, a, b, rfl⟩
    simp only [palindromicFactors, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_image]
    refine ⟨⟨a.length, ?_, p.length, ?_, ?_⟩, hp⟩
    · simp only [List.length_append]; omega
    · simp only [List.length_append]; omega
    · simp
private theorem d6sync118 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem palindromicFactors_mono {u w : List α} (h : u <:+: w) :
    palindromicFactors u ⊆ palindromicFactors w := by
  intro p hp
  rw [mem_palindromicFactors] at hp ⊢
  exact ⟨hp.1, hp.2.trans h⟩
private theorem d6sync119 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem new_palindrome_suffix {w p : List α} {a : α}
    (hp : p ∈ palindromicFactors (w++[a])) (hnew : p ∉ palindromicFactors w) :
    p <:+ w++[a] := by
  rw [mem_palindromicFactors] at hp
  rcases List.infix_concat_iff.mp hp.2 with h | h
  · exact h
  · exact False.elim (hnew (mem_palindromicFactors.mpr ⟨hp.1,h⟩))
private theorem d6sync120 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem shorter_palindrome_old {w p q : List α} {a : α}
    (hp : p.reverse = p) (hq : q.reverse = q)
    (hps : p <:+ w++[a]) (hqs : q <:+ w++[a]) (hlen : p.length < q.length) :
    p <:+: w := by
  have hs : p <:+ q := List.suffix_of_suffix_length_le hps hqs (by omega)
  have ht : p <+: q := by simpa only [hp,hq] using hs.reverse
  rcases ht with ⟨t,he⟩
  rcases hqs with ⟨l,hl⟩
  cases t using List.reverseRecOn with
  | nil => simp at he; subst q; omega
  | append_singleton t b =>
    have hh : (l++p++t)++[b] = w++[a] := by
      simpa only [List.append_assoc] using (show l++(p++(t++[b])) = w++[a] by rw [he]; exact hl)
    have h := (List.append_singleton_inj.mp hh).1
    exact ⟨l,t,h⟩
private theorem d6sync121 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem new_palindrome_unique {w p q : List α} {a : α}
    (hp : p ∈ palindromicFactors (w++[a]) \ palindromicFactors w)
    (hq : q ∈ palindromicFactors (w++[a]) \ palindromicFactors w) : p = q := by
  rcases Finset.mem_sdiff.mp hp with ⟨hp,hpn⟩
  rcases Finset.mem_sdiff.mp hq with ⟨hq,hqn⟩
  have hps := new_palindrome_suffix hp hpn
  have hqs := new_palindrome_suffix hq hqn
  have hpp := (mem_palindromicFactors.mp hp).1
  have hqp := (mem_palindromicFactors.mp hq).1
  rcases lt_trichotomy p.length q.length with h | h | h
  · exact False.elim (hpn (mem_palindromicFactors.mpr
      ⟨hpp,shorter_palindrome_old hpp hqp hps hqs h⟩))
  · exact (List.suffix_of_suffix_length_le hps hqs (by omega)).eq_of_length h
  · exact False.elim (hqn (mem_palindromicFactors.mpr
      ⟨hqp,shorter_palindrome_old hqp hpp hqs hps h⟩))
private theorem d6sync122 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem one_new_palindrome (w : List α) (a : α) :
    (palindromicFactors (w++[a]) \ palindromicFactors w).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  exact new_palindrome_unique
private theorem d6sync123 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem palindrome_bound (w : List α) :
    (palindromicFactors w).card ≤ w.length+1 := by
  induction w using List.reverseRecOn with
  | nil =>
    have h : palindromicFactors ([] : List α) ⊆ {[]} := by
      intro p hp
      have hh := (mem_palindromicFactors.mp hp).2
      have he : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (by simpa using hh.length_le))
      simp [he]
    exact (Finset.card_le_card h).trans (by simp)
  | append_singleton w a ih =>
    have hsub := palindromicFactors_mono (List.infix_append_left (l₁:=w) (l₂:=[a]))
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hnew := one_new_palindrome w a
    simp only [List.length_append,List.length_singleton]
    omega
private theorem d6sync124 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem rich_prefix (w p : List α) (hpre : p <+: w)
    (h : (palindromicFactors w).card = w.length+1) :
    (palindromicFactors p).card = p.length+1 := by
  rcases hpre with ⟨t,rfl⟩
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t a ih =>
    have hsub := palindromicFactors_mono
      (List.infix_append_left (l₁:=p++t) (l₂:=[a]))
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hnew := one_new_palindrome (p++t) a
    have hbound := palindrome_bound (p++t)
    have he : (palindromicFactors (p++t)).card = (p++t).length+1 := by
      simp only [List.append_assoc, List.length_append, List.length_singleton] at *
      omega
    exact ih he
private theorem d6sync125 : True := True.intro
end

end D6.RichPalindromes

namespace D6.RichReturns
open List D6.RichPalindromes
variable {α : Type*} [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Factorial (L : Set (List α)) : Prop :=
  ∀ u ∈ L, ∀ v, v <:+: u → v ∈ L


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def CompleteReturnPal (L : Set (List α)) : Prop :=
  ∀ p v : List α, 0 < p.length → p.reverse = p → v ∈ L →
    p <+: v → p <:+ v → p.length < v.length →
    (∀ j : ℕ, 0 < j → j+p.length < v.length → ¬ p <+: v.drop j) →
    v.reverse = v


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem longer_suffix (L : Set (List α)) (hfac : Factorial L)
    (hret : CompleteReturnPal L) {w p : List α} {a : α}
    (hw : w++[a] ∈ L) (hp : 0 < p.length) (hpal : p.reverse = p)
    (hsuf : p <:+ w++[a]) (hold : p <:+: w) :
    ∃ q : List α, q.reverse = q ∧ q <:+ w++[a] ∧ p.length < q.length := by
  let z := w++[a]
  let t := z.length-p.length
  let S := (Finset.range t).filter (fun i => p <+: z.drop i)
  have hS : S.Nonempty := by
    rcases hold with ⟨l,r,he⟩
    refine ⟨l.length,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩⟩
    · have hl := congrArg List.length he
      simp only [List.length_append] at hl
      dsimp [t,z]
      simp only [List.length_append,List.length_singleton]
      omega
    · dsimp [z]
      rw [← he]
      simp [List.append_assoc]
  let k := S.max' hS
  have hk : k ∈ S := S.max'_mem hS
  have hkt : k < t := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
  have hpre : p <+: z.drop k := (Finset.mem_filter.mp hk).2
  have hlen : p.length < (z.drop k).length := by
    simp only [List.length_drop]
    dsimp [t] at hkt
    omega
  have hps : p <:+ z.drop k :=
    List.suffix_of_suffix_length_le hsuf (List.drop_suffix k z) (by omega)
  have hnone : ∀ j : ℕ, 0 < j → j+p.length < (z.drop k).length →
      ¬ p <+: (z.drop k).drop j := by
    intro j hj hlenj hocc
    have hlt : k+j < t := by
      simp only [List.length_drop] at hlenj
      dsimp [t]
      omega
    have hm : k+j ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hlt,by simpa only [List.drop_drop] using hocc⟩
    have hle : k+j ≤ k := S.le_max' _ hm
    omega
  refine ⟨z.drop k,?_,List.drop_suffix k z,hlen⟩
  exact hret p (z.drop k) hp hpal (hfac z hw _ (List.drop_suffix k z).isInfix)
    hpre hps hlen hnone
private theorem d6sync126 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem rich_of_complete_returns (L : Set (List α)) (hfac : Factorial L)
    (hret : CompleteReturnPal L) (w : List α) (hw : w ∈ L) :
    (palindromicFactors w).card = w.length+1 := by
  induction w using List.reverseRecOn with
  | nil =>
    have hb := palindrome_bound ([] : List α)
    have he : ([] : List α) ∈ palindromicFactors [] :=
      mem_palindromicFactors.mpr ⟨rfl,List.infix_rfl⟩
    have hh := Finset.card_pos.mpr ⟨[],he⟩
    simp only [List.length_nil] at *
    omega
  | append_singleton w a ih =>
    let z := w++[a]
    let T := (palindromicFactors z).filter (fun p => p <:+ z)
    have hTa : [a] ∈ T := by
      apply Finset.mem_filter.mpr
      exact ⟨mem_palindromicFactors.mpr ⟨rfl,(List.suffix_append w [a]).isInfix⟩,
        List.suffix_append w [a]⟩
    obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image T List.length ⟨[a],hTa⟩
    have hlen : 0 < p.length := by have hh := hmax [a] hTa; simp only [List.length_singleton] at hh; omega
    have hpp := (mem_palindromicFactors.mp (Finset.mem_filter.mp hp).1).1
    have hps := (Finset.mem_filter.mp hp).2
    have hnew : p ∉ palindromicFactors w := by
      intro hold
      obtain ⟨q,hqp,hqs,hql⟩ := longer_suffix L hfac hret hw hlen hpp hps
        (mem_palindromicFactors.mp hold).2
      have hq : q ∈ T := Finset.mem_filter.mpr
        ⟨mem_palindromicFactors.mpr ⟨hqp,hqs.isInfix⟩,hqs⟩
      have hh := hmax q hq
      omega
    have hpos : 1 ≤ (palindromicFactors z \ palindromicFactors w).card :=
      Finset.one_le_card.mpr ⟨p,Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hp).1,hnew⟩⟩
    have hone := one_new_palindrome w a
    have hsub := palindromicFactors_mono (List.infix_append_left (l₁:=w) (l₂:=[a]))
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hi := ih (hfac z hw w (List.infix_append_left (l₁:=w) (l₂:=[a])))
    dsimp [z] at *
    simp only [List.length_append,List.length_singleton] at *
    omega
private theorem d6sync127 : True := True.intro
end

end D6.RichReturns

namespace D6.RichCover
open List
variable {α : Type*}


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem palindrome_cover (p v : List α) (hpal : p.reverse = p)
    (hpre : p <+: v) (hsuf : p <:+ v) (hcover : v.length ≤ 2*p.length) :
    v.reverse = v := by
  have hpr : p <+: v.reverse := by simpa only [hpal] using hsuf.reverse
  have hsr : p <:+ v.reverse := by simpa only [hpal] using hpre.reverse
  apply List.ext_getElem
  · simp
  · intro i hi hj
    by_cases hp : i < p.length
    · exact (hpr.getElem hp).symm.trans (hpre.getElem hp)
    · let j := i-(v.length-p.length)
      have hlen := hpre.length_le
      have hjp : j < p.length := by dsimp [j]; omega
      have he : v.length-p.length+j = i := by dsimp [j]; omega
      have h₁ := hsr.getElem hjp
      have h₂ := hsuf.getElem hjp
      simp only [List.length_reverse,he] at h₁
      have h₂' : p[j] = v[i] := by simpa only [he] using h₂
      exact h₁.symm.trans h₂'
private theorem d6sync128 : True := True.intro
end

end D6.RichCover

namespace D6.RichSpecial
open List D6.RichReturns D6.RichCover
variable {α : Type*} [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def RightSpecial (L : Set (List α)) (p : List α) : Prop :=
  ∃ a b : α, a ≠ b ∧ p++[a] ∈ L ∧ p++[b] ∈ L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Biextendible (L : Set (List α)) : Prop :=
  ∀ v ∈ L, ∃ a b : α, a::(v++[b]) ∈ L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def ReversalClosed (L : Set (List α)) : Prop :=
  ∀ v ∈ L, v.reverse ∈ L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem unique_right (L : Set (List α)) (p : List α) (hns : ¬RightSpecial L p)
    {a b : α} (ha : p++[a] ∈ L) (hb : p++[b] ∈ L) : b = a := by
  by_contra h
  exact hns ⟨b,a,h,hb,ha⟩
private theorem d6sync129 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem strip_interior {p v : List α} {a : α} {j : ℕ}
    (hj : 0 < j)
    (hlen : j+(a::(p++[a])).length < (a::(v++[a])).length)
    (hocc : a::(p++[a]) <+: (a::(v++[a])).drop j) :
    p <+: v.drop j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hlen' : k+1+p.length < v.length := by simp only [List.length_cons,List.length_append,List.length_singleton] at hlen; omega
  have hd := hocc.drop 1
  simp only [List.drop_succ_cons,List.drop_zero,List.drop_drop] at hd
  have hh : p <+: (v++[a]).drop (k+1) := by
    apply (List.prefix_append p [a]).trans
    simpa only [Nat.add_comm] using hd
  rw [List.drop_append_of_le_length (by omega)] at hh
  exact (List.isPrefix_append_of_length (by simp only [List.length_drop]; omega)).mp hh
private theorem d6sync130 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem extend_complete (L : Set (List α)) (hfac : Factorial L)
    (hrev : ReversalClosed L) (hext : Biextendible L)
    {p v : List α} (hpal : p.reverse = p) (hv : v ∈ L)
    (hpre : p <+: v) (hsuf : p <:+ v) (hlen : p.length < v.length)
    (hnone : ∀ j : ℕ, 0 < j → j+p.length < v.length → ¬p <+: v.drop j)
    (hns : ¬RightSpecial L p) :
    ∃ a : α, a::(v++[a]) ∈ L ∧
      a::(p++[a]) <+: a::(v++[a]) ∧
      a::(p++[a]) <:+ a::(v++[a]) ∧
      (∀ j : ℕ, 0 < j → j+(a::(p++[a])).length < (a::(v++[a])).length →
        ¬a::(p++[a]) <+: (a::(v++[a])).drop j) := by
  let a := v.get ⟨p.length,hlen⟩
  have hpa : p++[a] <+: v := List.concat_get_prefix hpre hlen
  have haL : p++[a] ∈ L := hfac v hv _ hpa.isInfix
  have hpr : p <+: v.reverse := by simpa only [hpal] using hsuf.reverse
  let b := v.reverse.get ⟨p.length,by simpa only [List.length_reverse] using hlen⟩
  have hpb : p++[b] <+: v.reverse := List.concat_get_prefix hpr (by simpa using hlen)
  have hbL : p++[b] ∈ L := hfac v.reverse (hrev v hv) _ hpb.isInfix
  have hba : b = a := unique_right L p hns haL hbL
  have hap : a::p <:+ v := by
    simpa only [List.reverse_append,List.reverse_singleton,hpal,List.singleton_append,
      List.reverse_reverse,hba] using hpb.reverse
  obtain ⟨c,d,hctx⟩ := hext v hv
  have hcL : c::p ∈ L := by
    apply hfac _ hctx
    rcases hpre with ⟨t,ht⟩
    apply List.IsPrefix.isInfix
    refine ⟨t++[d],?_⟩
    simpa only [List.cons_append,List.append_assoc] using congrArg (fun x => c::(x++[d])) ht
  have hdL : p++[d] ∈ L := by
    apply hfac _ hctx
    rcases hsuf with ⟨t,ht⟩
    apply List.IsSuffix.isInfix
    refine ⟨c::t,?_⟩
    simpa only [List.cons_append,List.append_assoc] using congrArg (fun x => c::(x++[d])) ht
  have hd : d = a := unique_right L p hns haL hdL
  have hc : c = a := unique_right L p hns haL (by
    simpa only [List.reverse_cons,hpal] using hrev _ hcL)
  subst c; subst d
  refine ⟨a,hctx,?_,?_,?_⟩
  · rcases hpa with ⟨t,ht⟩
    refine ⟨t++[a],?_⟩
    simpa only [List.cons_append,List.append_assoc] using congrArg (fun x => a::(x++[a])) ht
  · rcases hap with ⟨t,ht⟩
    refine ⟨a::t,?_⟩
    simpa only [List.cons_append,List.append_assoc] using congrArg (fun x => a::(x++[a])) ht
  · intro j hj hjlen hocc
    have hlenj : j+p.length < v.length := by
      simp only [List.length_cons,List.length_append,List.length_singleton] at hjlen
      omega
    exact hnone j hj hlenj (strip_interior hj hjlen hocc)
private theorem d6sync131 : True := True.intro
end

end D6.RichSpecial

namespace D6.RichSpecial
open List D6.RichReturns D6.RichCover
variable {α : Type*} [DecidableEq α]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem complete_returns_of_special (L : Set (List α)) (hfac : Factorial L)
    (hrev : ReversalClosed L) (hext : Biextendible L)
    (hsp : ∀ p v : List α, 0 < p.length → p.reverse = p → v ∈ L →
      RightSpecial L p → p <+: v → p <:+ v → p.length < v.length →
      (∀ j : ℕ, 0 < j → j+p.length < v.length → ¬p <+: v.drop j) →
      v.reverse = v) : CompleteReturnPal L := by
  suffices H : ∀ k : ℕ, ∀ p v : List α,
      0 < p.length → p.reverse = p → v ∈ L → p <+: v → p <:+ v →
      p.length < v.length →
      (∀ j : ℕ, 0 < j → j+p.length < v.length → ¬p <+: v.drop j) →
      v.length-2*p.length = k → v.reverse = v by
    intro p v hp hpal hv hpre hsuf hlen hnone
    exact H _ p v hp hpal hv hpre hsuf hlen hnone rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p v hp hpal hv hpre hsuf hlen hnone hmeasure
    by_cases hcov : v.length ≤ 2*p.length
    · exact palindrome_cover p v hpal hpre hsuf hcov
    by_cases hrs : RightSpecial L p
    · exact hsp p v hp hpal hv hrs hpre hsuf hlen hnone
    obtain ⟨a,hctx,hpre',hsuf',hnone'⟩ :=
      extend_complete L hfac hrev hext hpal hv hpre hsuf hlen hnone hrs
    have hdec : (a::(v++[a])).length-2*(a::(p++[a])).length < k := by
      simp only [List.length_cons,List.length_append,List.length_singleton]
      omega
    have hpal' : (a::(p++[a])).reverse = a::(p++[a]) := by
      simp [List.reverse_cons,List.reverse_append,hpal]
    have hres := ih _ hdec (a::(p++[a])) (a::(v++[a]))
      (by simp) hpal' hctx hpre' hsuf'
      (by simp only [List.length_cons,List.length_append,List.length_singleton]; omega)
      hnone' rfl
    have hh : a::(v.reverse++[a]) = a::(v++[a]) := by
      simpa [List.reverse_cons,List.reverse_append,List.append_assoc] using hres
    exact (List.append_left_inj [a]).mp (List.cons.inj hh).2
private theorem d6sync132 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem rich_of_special_returns (L : Set (List α)) (hfac : Factorial L)
    (hrev : ReversalClosed L) (hext : Biextendible L)
    (hsp : ∀ p v : List α, 0 < p.length → p.reverse = p → v ∈ L →
      RightSpecial L p → p <+: v → p <:+ v → p.length < v.length →
      (∀ j : ℕ, 0 < j → j+p.length < v.length → ¬p <+: v.drop j) →
      v.reverse = v) (w : List α) (hw : w ∈ L) :
    (D6.RichPalindromes.palindromicFactors w).card = w.length+1 :=
  rich_of_complete_returns L hfac (complete_returns_of_special L hfac hrev hext hsp) w hw
private theorem d6sync133 : True := True.intro
end

end D6.RichSpecial
namespace D6.RichSourceReturns
open List D6.RichMarkedCode D6.RichImageEdges D6.RichLanguage D6.RichSourceData
open D6.RichGraphs D6.RichGraphModel D6.RichGraphBridge D6.RichReturnTransport

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem empty_return_pal (C : List (Fin 10)) (hret : Complete [] C) : C.reverse=C := by
  have hlen : C.length=1 := by
    have hpos := hret.2.2.1
    simp only [List.length_nil] at hpos
    by_contra hne
    have htwo : 2≤C.length := by omega
    exact hret.2.2.2 1 (by omega) (by simp; omega) (by simp)
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hlen
  rfl
private theorem d6sync134 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem last_return_pal (C : List (Fin 10)) (hCL : C ∈ L10) (hret : Complete [9] C) :
    C.reverse=C := by
  obtain ⟨R,hR⟩ := hret.1
  have he : C=9::R := by simpa using hR.symm
  subst C
  cases R using List.reverseRecOn with
  | nil => rfl
  | append_singleton V d =>
    have hs : [9] <:+ (9::V)++[d] := by simpa using hret.2.1
    have ht : [d] <:+ (9::V)++[d] := ⟨9::V,rfl⟩
    have hsing : [9]=[d] := (List.suffix_of_suffix_length_le hs ht (by simp)).eq_of_length (by simp)
    have hd : d=9 := by simpa using hsing.symm
    subst d
    have hfree : (9 : Fin 10) ∉ V := by
      intro hmem
      obtain ⟨U,W,hVW⟩ := List.mem_iff_append.mp hmem
      have hproper : ProperFactor [9] (9::(V++[9])) := by
        refine ⟨9::U,W++[9],by simp,by simp,?_⟩
        rw [hVW]
        simp [List.append_assoc]
      exact (noInterior_iff [9] _).mp hret.2.2.2 hproper
    have hv : ∀ j ∈ V, j.val<9 := by
      intro j hj
      have hn : j ≠ 9 := by intro h; subst j; exact hfree hj
      have hjlt := j.isLt
      have hne : j.val ≠ 9 := by intro h; apply hn; exact Fin.ext h
      omega
    have hpal : V.reverse=V := D6.RichHighGap.high_gap_pal 9 (by omega) V 9 9 hCL
      (by decide) (by decide) hv
    simpa only [List.reverse_cons,List.reverse_append,List.reverse_singleton,hpal,
      List.singleton_append,List.append_assoc]
private theorem d6sync135 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem qual_corner (a b : Fin 9) (k : Fin 4)
    (hb : isBisp (transfer (corner a b k) true true)=true) :
    ∀ c d : Fin 10, (c,d) ∈ corner a b k → [9] <:+ r10 c ∧ [9] <+: r10 d := by
  obtain ⟨ha,hb⟩ := corner_flags a b k true true hb
  have ha' : a=8 := of_decide_eq_true ha.symm
  have hb' : b=8 := of_decide_eq_true hb.symm
  subst a; subst b
  revert k
  decide +kernel
private theorem d6sync136 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem qual_true {G : Graph} (hG : Allowed G) (hb : isBisp (transfer G true true)=true) :
    ∀ c d : Fin 10, (c,d) ∈ G → [9] <:+ r10 c ∧ [9] <+: r10 d := by
  rcases hG with ⟨c,rfl⟩ | ⟨a,b,k,rfl⟩
  · by_cases hc : c=8
    · subst c
      rw [last_star] at hb ⊢
      exact qual_corner 8 8 0 hb
    · let d : Fin 8 := ⟨c.val,by omega⟩
      have he : c=d.castSucc := by apply Fin.ext; rfl
      rw [he,star_both,singleton_not_bispecial] at hb
      contradiction
  · exact qual_corner a b k hb
private theorem d6sync137 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bispecial_return_pal (p C : List (Fin 10)) (hb : Bispecial L10 p)
    (hp : p.reverse=p) (hCL : C ∈ L10) (hret : Complete p C) : C.reverse=C := by
  suffices H : ∀ n : ℕ, ∀ p C : List (Fin 10), p.length=n → Bispecial L10 p →
      p.reverse=p → C ∈ L10 → Complete p C → C.reverse=C by
    exact H _ p C rfl hb hp hCL hret
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p C hn hb hp hCL hret
    by_cases hz : (0 : Fin 10) ∈ p
    · obtain ⟨v,l,r,he,hv,hlt⟩ := bispecial_desub10 p hz hb
      have hec : p=affix l++code 0 r10 v++affix r := by
        simpa only [child,code_tail,D6.RichImageEdges.sigma,List.append_assoc,List.cons_append] using he
      have hx : (0 : Fin 10) ∉ affix l := by cases l <;> decide
      have hB : (0 : Fin 10) ∉ affix r := by cases r <;> decide
      have hp' : (affix l++code 0 r10 v++affix r).reverse=affix l++code 0 r10 v++affix r := hec ▸ hp
      obtain ⟨hsame,hvp⟩ := partial_palindrome_reflect 0 r10 r10_nozero r10_inj r10_pal
        (affix l) (affix r) v hx hB hp'
      have hlr : l=r := by cases l <;> cases r <;> simp_all [affix]
      subst r
      have hqual : ∀ a b : Fin 10, Edge L10 v a b → affix l <:+ r10 a ∧ affix l <+: r10 b := by
        cases l with
        | false => intro a b hab; simp [affix]
        | true =>
          obtain ⟨G,hG,hA⟩ := actual_graph_classification v hv
          have hc := graph_child hG true true
          have hbc : isBisp (transfer G true true)=true :=
            (semantic_bispecial hc).mp (he ▸ hb)
          intro a b hab
          exact qual_true hA hbc a b ((hG a b).mp hab)
      have hCi : C ∈ ImageLanguage L10 0 r10 := by
        rw [←lang_image 0 r10 r10_cover]
        exact hCL
      obtain ⟨D,hD,hCD,hretD⟩ := complete_desubstitute L10 (lang_factorial 0 r10)
        0 r10 r10_nozero r10_inj r10_pal (affix l) (affix l) v hx hB hqual C hCi (hec ▸ hret)
      have hDp : D.reverse=D := ih v.length (by omega) v D rfl hv hvp hD hretD
      rw [hCD]
      have haf : (affix l).reverse=affix l := by cases l <;> decide
      simpa only [haf] using partial_palindrome 0 r10 r10_pal (affix l) D hDp
    · rcases zero_free_bispecial10 p hz hb with he | he
      · subst p
        exact empty_return_pal C hret
      · subst p
        exact last_return_pal C hCL hret
private theorem d6sync138 : True := True.intro
end

end D6.RichSourceReturns

namespace D6.RichSourceReturns
open List D6.RichImageEdges D6.RichLanguage D6.RichSourceData D6.RichGraphs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem special_pal_bispecial (p : List (Fin 10)) (hp : p.reverse=p)
    (hs : D6.RichSpecial.RightSpecial L10 p) : Bispecial L10 p := by
  obtain ⟨a,b,hab,ha,hb⟩ := hs
  obtain ⟨c,hc⟩ := source10_left _ ha
  obtain ⟨d,hd⟩ := source10_left _ hb
  constructor
  · have hc' : Edge L10 p a c := by simpa only [hp] using D6.RichHighGap.edge_reverse p c a hc
    have hd' : Edge L10 p b d := by simpa only [hp] using D6.RichHighGap.edge_reverse p d b hd
    exact ⟨a,b,c,d,hab,hc',hd'⟩
  · exact ⟨c,d,a,b,hab,hc,hd⟩
private theorem d6sync139 : True := True.intro
end

end D6.RichSourceReturns


namespace D6.RichCodeBranches
open List D6.RichMarkedCode D6.RichParsing D6.RichImageEdges D6.RichLanguage
open D6.RichSourceData D6.RichGraphs D6.RichGraphModel D6.RichGraphBridge
open D6.RichCandidateData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev Lpi := ImageLanguage L10 0 D6.RichCandidateData.tails

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cp (a b : Fin 10) : List ℕ := lcpWord (D6.RichCandidateData.tails a) (D6.RichCandidateData.tails b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def fragment : Fin 8 → List ℕ := ![[], [1], [2], [2, 2], [2, 2, 3, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem cp_fragment : ∀ a b : Fin 10, a ≠ b → ∃ i : Fin 8, cp a b=fragment i := by
  decide +kernel
private theorem d6sync140 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem cp_witness : ∀ a b : Fin 10, a ≠ b → ∃ y y' : Fin 5,
    y ≠ y' ∧ y.val::(cp a b).reverse <:+ 0::D6.RichCandidateData.tails a ∧
      y'.val::(cp a b).reverse <:+ 0::D6.RichCandidateData.tails b := by
  decide +kernel
private theorem d6sync141 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem suffix_branch (x : List ℕ) (a b : Fin 10) (y y' : ℕ)
    (hy : y ≠ y') (ha : y::x <:+ 0::D6.RichCandidateData.tails a) (hb : y'::x <:+ 0::D6.RichCandidateData.tails b) :
    ∃ i : Fin 8, x=(fragment i).reverse := by
  have hab : a ≠ b := by intro h; subst b; exact hy (suffix_same_len ha hb)
  obtain ⟨z,z',hzz,hz,hz'⟩ := cp_witness a b hab
  have hn : z.val ≠ z'.val := fun h => hzz (Fin.ext h)
  have he : x=(cp a b).reverse := common_suffix hy hn ha hb hz hz'
  obtain ⟨i,hi⟩ := cp_fragment a b hab
  exact ⟨i,he.trans (congrArg List.reverse hi)⟩
private theorem d6sync142 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem prefix_branch (B : List ℕ) (a b : Fin 10) (y y' : ℕ)
    (hy : y ≠ y') (ha : B++[y] <+: D6.RichCandidateData.tails a++[0])
    (hb : B++[y'] <+: D6.RichCandidateData.tails b++[0]) : ∃ i : Fin 8, B=fragment i := by
  have ha' : y::B.reverse <:+ 0::D6.RichCandidateData.tails a := by
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,tails_pal] using ha.reverse
  have hb' : y'::B.reverse <:+ 0::D6.RichCandidateData.tails b := by
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,tails_pal] using hb.reverse
  obtain ⟨i,hi⟩ := suffix_branch B.reverse a b y y' hy ha' hb'
  exact ⟨i,by simpa only [List.reverse_reverse] using congrArg List.reverse hi⟩
private theorem d6sync143 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem next_small {B : List ℕ} {a : Fin 10} {z : ℕ}
    (h : B++[z] <+: D6.RichCandidateData.tails a++[0]) : z<5 := by
  have hz : z ∈ D6.RichCandidateData.tails a++[0] := h.subset (by simp)
  rcases List.mem_append.mp hz with hz | hz
  · exact letters_small a z hz
  · have he : z=0 := by simpa using hz
    omega
private theorem d6sync144 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def nextSet (B : List ℕ) (a : Fin 10) : Finset ℕ :=
  (Finset.range 5).filter (fun z => B++[z] <+: D6.RichCandidateData.tails a++[0])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem mem_nextSet (B : List ℕ) (a : Fin 10) (z : ℕ) :
    z ∈ nextSet B a ↔ B++[z] <+: D6.RichCandidateData.tails a++[0] := by
  simp only [nextSet,Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨next_small h,h⟩⟩
private theorem d6sync145 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def codedGraph (G : Graph) (B : List ℕ) : Finset (ℕ×ℕ) :=
  G.biUnion (fun e => (nextSet B e.1).product (nextSet B e.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def codedBisp (G : Finset (ℕ×ℕ)) : Bool :=
  decide (2 ≤ (G.image Prod.fst).card ∧ 2 ≤ (G.image Prod.snd).card)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem mem_codedGraph (G : Graph) (B : List ℕ) (y z : ℕ) :
    (y,z) ∈ codedGraph G B ↔ ∃ a b : Fin 10,
      (a,b) ∈ G ∧ B++[y] <+: D6.RichCandidateData.tails a++[0] ∧ B++[z] <+: D6.RichCandidateData.tails b++[0] := by
  simp only [codedGraph,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a,b⟩,hab,hp⟩
    obtain ⟨hy,hz⟩ := Finset.mem_product.mp hp
    exact ⟨a,b,hab,(mem_nextSet B a y).mp hy,(mem_nextSet B b z).mp hz⟩
  · rintro ⟨a,b,hab,hy,hz⟩
    exact ⟨(a,b),hab,Finset.mem_product.mpr
      ⟨(mem_nextSet B a y).mpr hy,(mem_nextSet B b z).mpr hz⟩⟩
private theorem d6sync146 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem image_pal_graph {p : List (Fin 10)} {G : Graph} (hG : HasGraph p G)
    (B : List ℕ) (hB : 0 ∉ B) (y z : ℕ) :
    Edge Lpi (B.reverse++code 0 D6.RichCandidateData.tails p++B) y z ↔ (y,z) ∈ codedGraph G B := by
  have he : B.reverse++code 0 D6.RichCandidateData.tails p++B = B.reverse++0::(sigma 0 D6.RichCandidateData.tails p++B) := by
    rw [code_tail]
    simp only [D6.RichImageEdges.sigma,List.cons_append,List.append_assoc]
  rw [he,image_edge_iff L10 (lang_factorial 0 r10) source10_left 0 D6.RichCandidateData.tails no_zero tails_inj
    B.reverse B p (by simpa using hB) hB,mem_codedGraph]
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    refine ⟨a,b,(hG a b).mp hab,?_,hb⟩
    simpa only [List.reverse_cons,List.reverse_append,List.reverse_reverse,tails_pal] using ha.reverse
  · rintro ⟨a,b,hab,ha,hb⟩
    refine ⟨a,b,(hG a b).mpr hab,?_,hb⟩
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,tails_pal] using ha.reverse
private theorem d6sync147 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem semantic_bisp {p : List ℕ} {G : Finset (ℕ×ℕ)}
    (hG : ∀ a b, Edge Lpi p a b ↔ (a,b) ∈ G) :
    Bispecial Lpi p ↔ codedBisp G=true := by
  simp only [codedBisp,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,a',b,b',hne,h₁,h₂⟩,⟨c,c',d,d',hnd,h₃,h₄⟩⟩
    constructor
    · apply Nat.succ_le_of_lt
      exact Finset.one_lt_card.mpr ⟨a,Finset.mem_image.mpr ⟨(a,b),(hG a b).mp h₁,rfl⟩,
        a',Finset.mem_image.mpr ⟨(a',b'),(hG a' b').mp h₂,rfl⟩,hne⟩
    · apply Nat.succ_le_of_lt
      exact Finset.one_lt_card.mpr ⟨d,Finset.mem_image.mpr ⟨(c,d),(hG c d).mp h₃,rfl⟩,
        d',Finset.mem_image.mpr ⟨(c',d'),(hG c' d').mp h₄,rfl⟩,hnd⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨a,ha,a',ha',hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hl)
    obtain ⟨d,hd,d',hd',hnd⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le hr)
    obtain ⟨⟨c,b⟩,hcb,hca⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨c',b'⟩,hcb',hca'⟩ := Finset.mem_image.mp ha'
    obtain ⟨⟨e,f⟩,hef,hfd⟩ := Finset.mem_image.mp hd
    obtain ⟨⟨e',f'⟩,hef',hfd'⟩ := Finset.mem_image.mp hd'
    subst a; subst a'; subst d; subst d'
    exact ⟨⟨c,c',b,b',hne,(hG c b).mpr hcb,(hG c' b').mpr hcb'⟩,
      ⟨e,e',f,f',hnd,(hG e f).mpr hef,(hG e' f').mpr hef'⟩⟩
private theorem d6sync148 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem fragment_free : ∀ i : Fin 8, (0 : ℕ) ∉ fragment i := by decide +kernel
private theorem d6sync149 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem star_qual : ∀ (c : Fin 9) (i : Fin 8),
    codedBisp (codedGraph (D6.RichGraphModel.star c) (fragment i))=true →
      (c=0 ∧ fragment i=[1]) ∨ ∀ e ∈ D6.RichGraphModel.star c,
        fragment i <+: D6.RichCandidateData.tails e.1 ∧ fragment i <+: D6.RichCandidateData.tails e.2 := by
  intro c i
  fin_cases c <;> fin_cases i <;> decide +kernel
private theorem d6sync150 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem corner_qual : ∀ i : Fin 8, ∀ (a b : Fin 9) (k : Fin 4),
    codedBisp (codedGraph (corner a b k) (fragment i))=true →
      ∀ e ∈ corner a b k, fragment i <+: D6.RichCandidateData.tails e.1 ∧ fragment i <+: D6.RichCandidateData.tails e.2 := by
  intro i
  fin_cases i <;> decide +kernel
private theorem d6sync151 : True := True.intro
end

end D6.RichCodeBranches


namespace D6.RichCodedStructure
open List D6.RichMarkedCode D6.RichImageEdges D6.RichLanguage D6.RichSourceData
open D6.RichGraphs D6.RichGraphModel D6.RichGraphBridge D6.RichReturnTransport
open D6.RichCandidateData D6.RichCodeBranches

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev tau := D6.RichCandidateData.tails
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev L := ImageLanguage L10 0 tau

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem factorial : ∀ w ∈ L, ∀ v, v <:+: w → v ∈ L := by
  rintro w ⟨u,hu,hw⟩ v hv
  exact ⟨u,hu,hv.trans hw⟩
private theorem d6sync152 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem left_ext : ∀ w ∈ L, ∃ c : ℕ, c::w ∈ L := by
  rintro w ⟨u,hu,hw⟩
  obtain ⟨a,ha⟩ := source10_left u hu
  obtain ⟨c,hc⟩ := left_context (by simp : tau a++[0] ≠ []) hw
  refine ⟨c,a::u,ha,?_⟩
  simpa only [D6.RichImageEdges.sigma_cons,List.append_assoc,List.cons_append,List.nil_append] using hc
private theorem d6sync153 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_mem {u : List (Fin 10)} (hu : u ∈ L10) : code 0 tau u ∈ L := by
  obtain ⟨a,ha⟩ := source10_left u hu
  refine ⟨a::u,ha,tau a,[],?_⟩
  simp [D6.RichImageEdges.sigma_cons,code_tail,D6.RichImageEdges.sigma]
private theorem d6sync154 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem reversal : ∀ w ∈ L, w.reverse ∈ L := by
  rintro w ⟨u,hu,hw⟩
  have hc : code 0 tau u.reverse ∈ L :=
    code_mem (lang_reversal 0 r10 source10_left r10_pal u hu)
  apply factorial _ hc
  have hi : sigma 0 tau u <:+: code 0 tau u := by
    rw [code_tail]
    exact (List.suffix_cons 0 _).isInfix
  simpa only [←code_reverse 0 tau tails_pal] using (hw.trans hi).reverse
private theorem d6sync155 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem biextendible : ∀ w ∈ L, ∃ a b : ℕ, a::(w++[b]) ∈ L := by
  intro w hw
  obtain ⟨b,hb⟩ := left_ext w.reverse (reversal w hw)
  have hbr : w++[b] ∈ L := by
    simpa only [List.reverse_cons,List.reverse_reverse] using reversal _ hb
  obtain ⟨a,ha⟩ := left_ext _ hbr
  exact ⟨a,b,ha⟩
private theorem d6sync156 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem suffix_body {x r : List ℕ} (hx : 0 ∉ x) (h : x <:+ 0::r) : x <:+ r := by
  rcases List.suffix_cons_iff.mp h with he | he
  · exact False.elim (hx (by rw [he]; simp))
  · exact he
private theorem d6sync157 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem factor_context (x B : List ℕ) (v : List (Fin 10))
    (hx : 0 ∉ x) (hB : 0 ∉ B) (h : x++code 0 tau v++B ∈ L) :
    ∃ a b : Fin 10, Edge L10 v a b ∧ x <:+ tau a ∧ B <+: tau b := by
  obtain ⟨y,z,hyz⟩ := biextendible _ h
  have he : x++code 0 tau v++B=x++0::(sigma 0 tau v++B) := by
    rw [code_tail]
    simp only [D6.RichImageEdges.sigma,List.cons_append,List.append_assoc]
  change Edge L (x++code 0 tau v++B) y z at hyz
  rw [he] at hyz
  obtain ⟨a,b,hab,ha,hb⟩ := (image_edge_iff L10 (lang_factorial 0 r10)
    source10_left 0 tau no_zero tails_inj x B v hx hB y z).mp hyz
  refine ⟨a,b,hab,?_,?_⟩
  · exact suffix_body hx ((List.suffix_cons y x).trans ha)
  · have hr : B.reverse <:+ 0::tau b := by
      have hp : B <+: tau b++[0] := (List.prefix_append B [z]).trans hb
      simpa only [List.reverse_append,List.reverse_singleton,tails_pal,List.singleton_append] using hp.reverse
    have hh := suffix_body (by simpa using hB) hr
    simpa only [List.reverse_reverse,tails_pal] using hh.reverse
private theorem d6sync158 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem graph_unique {p : List (Fin 10)} {G H : Graph}
    (hG : HasGraph p G) (hH : HasGraph p H) : G=H := by
  apply Finset.ext
  rintro ⟨a,b⟩
  exact (hG a b).symm.trans (hH a b)
private theorem d6sync159 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem endpoint_false_nozero : ∀ c : Fin 10,
    D6.RichGraphModel.endpoint false c ≠ some 0 := by decide +kernel
private theorem d6sync160 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem endpoint_true_noone : ∀ c : Fin 10,
    D6.RichGraphModel.endpoint true c ≠ some 1 := by decide +kernel
private theorem d6sync161 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem no_star0_child (G : Graph) (l r : Bool) :
    transfer G l r ≠ D6.RichGraphModel.star 0 := by
  intro he
  cases l with
  | false =>
    have hm : (0,1) ∈ transfer G false r := by rw [he]; decide +kernel
    obtain ⟨a,b,hab,ha,hb⟩ := (mem_transfer _ _ _ _ _).mp hm
    exact endpoint_false_nozero a ha
  | true =>
    have hm : (1,0) ∈ transfer G true r := by rw [he]; decide +kernel
    obtain ⟨a,b,hab,ha,hb⟩ := (mem_transfer _ _ _ _ _).mp hm
    exact endpoint_true_noone a ha
private theorem d6sync162 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem star0_empty (p : List (Fin 10)) (hb : Bispecial L10 p)
    (hG : HasGraph p (D6.RichGraphModel.star 0)) : p=[] := by
  by_cases hz : (0 : Fin 10) ∈ p
  · obtain ⟨v,l,r,he,hv,hlen⟩ := bispecial_desub10 p hz hb
    obtain ⟨G,hGv,hA⟩ := actual_graph_classification v hv
    have hC : HasGraph p (transfer G l r) := by rw [he]; exact graph_child hGv l r
    exact False.elim (no_star0_child G l r (graph_unique hC hG))
  · rcases zero_free_bispecial10 p hz hb with he | he
    · exact he
    · subst p
      have h01 : Edge L10 [9] 0 1 := (hG 0 1).mpr (by decide +kernel)
      have hh := (graph_last10 0 1).mp h01
      have hn : ¬GLast 0 1 := by unfold GLast; decide +kernel
      exact False.elim (hn hh)
private theorem d6sync163 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source_complete_returns : D6.RichReturns.CompleteReturnPal L10 := by
  apply D6.RichSpecial.complete_returns_of_special L10 (lang_factorial 0 r10)
    (lang_reversal 0 r10 source10_left r10_pal) source10_biextendible
  intro p C hp hpal hC hs hpre hsuf hlen hno
  exact D6.RichSourceReturns.bispecial_return_pal p C
    (D6.RichSourceReturns.special_pal_bispecial p hpal hs) hpal hC
    ⟨hpre,hsuf,hlen,hno⟩
private theorem d6sync164 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem marked_return (p C : List ℕ) (hz : 0 ∈ p) (hb : Bispecial L p)
    (hpal : p.reverse=p) (hC : C ∈ L) (hret : Complete p C) (hne : p ≠ [1,0,1]) :
    C.reverse=C := by
  have hpL : p ∈ L := by
    obtain ⟨a,a',b,b',h,-,h'⟩ := hb.1
    apply factorial _ h' p
    exact ⟨[a'],[b'],by simp [Edge]⟩
  obtain ⟨x,v,B,hx,hB,he⟩ := image_parse L10 0 tau no_zero p hpL hz
  have hec : p=x++code 0 tau v++B := by
    rw [code_tail]
    simpa only [D6.RichImageEdges.sigma,List.cons_append,List.append_assoc] using he
  have hp' : (x++code 0 tau v++B).reverse=x++code 0 tau v++B := hec ▸ hpal
  obtain ⟨hxb,hvp⟩ := partial_palindrome_reflect 0 tau no_zero tails_inj tails_pal x B v hx hB hp'
  subst x
  have hpar : Bispecial L10 v := image_bispecial_parent L10 (lang_factorial 0 r10)
    source10_left 0 tau no_zero tails_inj B.reverse B v (by simpa using hB) hB (he ▸ hb)
  obtain ⟨G,hG,hA⟩ := actual_graph_classification v hpar
  have hbi : codedBisp (codedGraph G B)=true :=
    (D6.RichCodeBranches.semantic_bisp (image_pal_graph hG B hB)).mp (hec ▸ hb)
  obtain ⟨y,y',z,z',hzz,h₁,h₂⟩ := hb.2
  obtain ⟨a,b,hab,ha,hb₁⟩ := (image_edge_iff L10 (lang_factorial 0 r10) source10_left
    0 tau no_zero tails_inj B.reverse B v (by simpa using hB) hB y z).mp (he ▸ h₁)
  obtain ⟨a',b',hab',ha',hb₂⟩ := (image_edge_iff L10 (lang_factorial 0 r10) source10_left
    0 tau no_zero tails_inj B.reverse B v (by simpa using hB) hB y' z').mp (he ▸ h₂)
  obtain ⟨i,hi⟩ := prefix_branch B b b' z z' hzz hb₁ hb₂
  have hqualpre : ∀ e ∈ G, B <+: tau e.1 ∧ B <+: tau e.2 := by
    rcases hA with ⟨c,rfl⟩ | ⟨a,b,k,rfl⟩
    · rcases star_qual c i (by simpa only [hi] using hbi) with ⟨hc,hf⟩ | hq
      · subst c
        have hvempty := star0_empty v hpar hG
        have hB1 : B=[1] := hi.trans hf
        exact False.elim (hne (by simpa [hvempty,hB1,code] using hec))
      · simpa only [hi] using hq
    · simpa only [hi] using corner_qual i a b k (by simpa only [hi] using hbi)
  have hqual : ∀ a b : Fin 10, Edge L10 v a b → B.reverse <:+ tau a ∧ B <+: tau b := by
    intro a b hab
    obtain ⟨ha,hb⟩ := hqualpre (a,b) ((hG a b).mp hab)
    exact ⟨by simpa only [tails_pal] using ha.reverse,hb⟩
  obtain ⟨D,hD,hCD,hretD⟩ := complete_desubstitute L10 (lang_factorial 0 r10)
    0 tau no_zero tails_inj tails_pal B.reverse B v (by simpa using hB) hB hqual C hC (hec ▸ hret)
  have hDp := D6.RichSourceReturns.bispecial_return_pal v D hpar hvp hD hretD
  rw [hCD]
  exact partial_palindrome 0 tau tails_pal B D hDp
private theorem d6sync165 : True := True.intro
end

end D6.RichCodedStructure


namespace D6.RichFreeData
open List D6.RichCandidateData
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev tau := D6.RichCandidateData.tails

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def pal : Fin 11 → List ℕ := ![[1], [2], [3], [4], [2, 2], [2, 3, 2], [3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def stem : Fin 11 → List ℕ := ![[], [], [2, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2], [], [2], [2, 2], [2], [2, 2, 3, 2, 3, 3, 2, 3, 2], [2], []]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def threshold : Fin 11 → ℕ := ![0, 3, 5, 7, 4, 5, 6, 6, 8, 7, 8]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def selected (i : Fin 11) (a : Fin 10) : Bool :=
  if i=0 then decide (a=0 ∨ a=1) else decide (threshold i≤a.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def NoLater (p x : List ℕ) : Prop :=
  ∀ j : Fin x.length, 0<j.val → ¬p <+: x.drop j.val
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
instance (p x : List ℕ) : Decidable (NoLater p x) := by unfold NoLater; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem pal_positive : ∀ i : Fin 11, 0<(pal i).length := by decide +kernel
private theorem d6sync166 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem pal_pal : ∀ i : Fin 11, (pal i).reverse=pal i := by decide +kernel
private theorem d6sync167 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem pal_free : ∀ i : Fin 11, (0 : ℕ) ∉ pal i := by decide +kernel
private theorem d6sync168 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem threshold_bound : ∀ i : Fin 11, threshold i≤8 := by decide +kernel
private theorem d6sync169 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem occurrence_fast : ∀ (i : Fin 11) (a : Fin 10),
    (pal i).isInfixOf_internal (tau a)=selected i a := by decide +kernel
private theorem d6sync170 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem occurrence_data (i : Fin 11) (a : Fin 10) :
    decide (pal i <:+: tau a)=selected i a := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [←List.isInfixOf_internal_iff_isInfix,occurrence_fast]
private theorem d6sync171 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem last_data : ∀ (i : Fin 11) (a : Fin 10), selected i a=true →
    pal i++(stem i).reverse <:+ tau a := by decide +kernel
private theorem d6sync172 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem canonical_last : ∀ i : Fin 11, NoLater (pal i) (pal i++(stem i).reverse) := by decide +kernel
private theorem d6sync173 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem selected_other (i : Fin 11) (hi : i≠0) (a : Fin 10) :
    selected i a=true ↔ threshold i≤a.val := by simp [selected,hi]
private theorem d6sync174 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem zero_selected : selected 0 0=true := by decide +kernel
private theorem d6sync175 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def bodyPals : Fin 10 → List (List ℕ) := ![[[], [1]], [[], [1], [1, 1]], [[]], [[], [2]], [[], [2], [2, 2]], [[], [2], [3], [2, 2], [2, 3, 2], [2, 2, 3, 2, 2]], [[], [2], [3], [2, 2], [3, 3], [2, 3, 2], [3, 2, 3], [2, 3, 3, 2], [3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 2]], [[], [2], [3], [4], [2, 2], [3, 3], [2, 3, 2], [2, 4, 2], [3, 2, 3], [2, 3, 3, 2], [3, 2, 4, 2, 3], [3, 2, 3, 3, 2, 3], [2, 3, 2, 4, 2, 3, 2], [2, 3, 2, 3, 3, 2, 3, 2], [3, 2, 3, 2, 4, 2, 3, 2, 3], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]], [[], [2], [3], [4], [2, 2], [3, 3], [4, 4], [2, 3, 2], [2, 4, 2], [3, 2, 3], [2, 3, 3, 2], [2, 4, 4, 2], [3, 2, 4, 2, 3], [3, 2, 3, 3, 2, 3], [3, 2, 4, 4, 2, 3], [2, 3, 2, 4, 2, 3, 2], [2, 3, 2, 3, 3, 2, 3, 2], [2, 3, 2, 4, 4, 2, 3, 2], [3, 2, 3, 2, 4, 2, 3, 2, 3], [3, 2, 3, 2, 4, 4, 2, 3, 2, 3], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2], [3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3], [2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2], [3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]], [[], [2], [3], [4], [2, 2], [3, 3], [4, 4], [2, 3, 2], [2, 4, 2], [3, 2, 3], [2, 3, 3, 2], [2, 4, 4, 2], [3, 2, 2, 3], [3, 2, 4, 2, 3], [2, 3, 2, 2, 3, 2], [3, 2, 3, 3, 2, 3], [3, 2, 4, 4, 2, 3], [2, 3, 2, 4, 2, 3, 2], [2, 3, 2, 3, 3, 2, 3, 2], [2, 3, 2, 4, 4, 2, 3, 2], [3, 2, 3, 2, 2, 3, 2, 3], [3, 2, 3, 2, 4, 2, 3, 2, 3], [3, 2, 3, 2, 4, 4, 2, 3, 2, 3], [3, 3, 2, 3, 2, 2, 3, 2, 3, 3], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2], [3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2], [4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4], [2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2], [3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3], [2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2], [3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3], [2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2], [3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3], [3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2], [4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4], [2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2], [3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3], [2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2], [3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3], [3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2], [3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3], [2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2], [3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def freeGraph (p : List ℕ) : Finset (ℕ×ℕ) :=
  ((Finset.range 5).product (Finset.range 5)).filter
    (fun yz => ∃ a : Fin 10, [yz.1]++p++[yz.2] <:+: 0::(tau a++[0]))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def freeBisp (G : Finset (ℕ×ℕ)) : Bool :=
  decide (2≤(G.image Prod.fst).card ∧ 2≤(G.image Prod.snd).card)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def fastGraph (p : List ℕ) : Finset (ℕ×ℕ) :=
  ((Finset.range 5).product (Finset.range 5)).filter (fun yz =>
    (List.finRange 10).any (fun a =>
      ([yz.1]++p++[yz.2]).isInfixOf_internal (0::(tau a++[0]))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem fastGraph_eq (p : List ℕ) : fastGraph p=freeGraph p := by
  ext yz
  simp only [fastGraph,freeGraph,Finset.mem_filter]
  apply and_congr_right
  intro h
  rw [List.any_eq_true]
  constructor
  · rintro ⟨a,ha,hp⟩
    exact ⟨a,List.isInfixOf_internal_iff_isInfix.mp hp⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,by simp,List.isInfixOf_internal_iff_isInfix.mpr ha⟩
private theorem d6sync176 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def palRow : Fin 80 → List ℕ := ![[], [1], [2], [3], [4], [1, 1], [2, 2], [3, 3], [4, 4], [2, 3, 2], [2, 4, 2], [3, 2, 3], [2, 3, 3, 2], [2, 4, 4, 2], [3, 2, 2, 3], [2, 2, 3, 2, 2], [3, 2, 4, 2, 3], [2, 3, 2, 2, 3, 2], [3, 2, 3, 3, 2, 3], [3, 2, 4, 4, 2, 3], [2, 3, 2, 4, 2, 3, 2], [2, 3, 2, 3, 3, 2, 3, 2], [2, 3, 2, 4, 4, 2, 3, 2], [3, 2, 3, 2, 2, 3, 2, 3], [3, 2, 3, 2, 4, 2, 3, 2, 3], [2, 2, 3, 2, 3, 3, 2, 3, 2, 2], [3, 2, 3, 2, 4, 4, 2, 3, 2, 3], [3, 3, 2, 3, 2, 2, 3, 2, 3, 3], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2], [3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2], [4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2], [2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2], [3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3], [2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2], [3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3], [2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2], [3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3], [3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2], [4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4], [2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2], [3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3], [2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2], [3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3], [3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2], [4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4], [2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2], [3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3], [2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2], [3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3], [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3], [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2], [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3], [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2], [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def fastLeftSet (p : List ℕ) : Finset ℕ :=
  (Finset.range 5).filter (fun y =>
    (List.finRange 10).any (fun a =>
      ([y]++p).isInfixOf_internal (0::(tau a++[0]))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem left_subset (p : List ℕ) : (fastGraph p).image Prod.fst ⊆ fastLeftSet p := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨⟨y,z⟩,hh,rfl⟩
  have hmem := Finset.mem_filter.mp hh
  apply Finset.mem_filter.mpr
  refine ⟨(Finset.mem_product.mp hmem.1).1,?_⟩
  obtain ⟨a,ha,hfull⟩ := List.any_eq_true.mp hmem.2
  apply List.any_eq_true.mpr
  refine ⟨a,ha,?_⟩
  apply List.isInfixOf_internal_iff_isInfix.mpr
  exact (List.prefix_append ([y]++p) [z]).isInfix.trans
    (List.isInfixOf_internal_iff_isInfix.mp hfull)
private theorem d6sync177 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem left_card_bound (p : List ℕ) (h : freeBisp (fastGraph p)=true) :
    2≤(fastLeftSet p).card := by
  have hg : 2≤((fastGraph p).image Prod.fst).card ∧
      2≤((fastGraph p).image Prod.snd).card := of_decide_eq_true h
  exact hg.1.trans (Finset.card_le_card (left_subset p))
private theorem d6sync178 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def rowCert (p : List ℕ) : Bool :=
  if p=[] then true
  else if (List.finRange 11).any (fun i => decide (p=pal i)) then true
  else decide ((fastLeftSet p).card≤1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem rowCert_sound (p : List ℕ) (hne : p≠[]) (hb : freeBisp (fastGraph p)=true)
    (hr : rowCert p=true) : ∃ i : Fin 11, p=pal i := by
  by_cases hpos : (List.finRange 11).any (fun i => decide (p=pal i))=true
  · obtain ⟨i,hi,hp⟩ := List.any_eq_true.mp hpos
    exact ⟨i,of_decide_eq_true hp⟩
  · have hs : (fastLeftSet p).card≤1 := by
      apply of_decide_eq_true
      simpa only [rowCert,if_neg hne,if_neg hpos] using hr
    exact False.elim ((Nat.not_succ_le_self 1) ((left_card_bound p hb).trans hs))
private theorem d6sync179 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_0 : rowCert []=true := by decide +kernel
private theorem d6sync180 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_1 : rowCert [1]=true := by decide +kernel
private theorem d6sync181 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_2 : rowCert [2]=true := by decide +kernel
private theorem d6sync182 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_3 : rowCert [3]=true := by decide +kernel
private theorem d6sync183 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_4 : rowCert [4]=true := by decide +kernel
private theorem d6sync184 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_5 : rowCert [1, 1]=true := by decide +kernel
private theorem d6sync185 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_6 : rowCert [2, 2]=true := by decide +kernel
private theorem d6sync186 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_7 : rowCert [3, 3]=true := by decide +kernel
private theorem d6sync187 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_8 : rowCert [4, 4]=true := by decide +kernel
private theorem d6sync188 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_9 : rowCert [2, 3, 2]=true := by decide +kernel
private theorem d6sync189 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_10 : rowCert [2, 4, 2]=true := by decide +kernel
private theorem d6sync190 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_11 : rowCert [3, 2, 3]=true := by decide +kernel
private theorem d6sync191 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_12 : rowCert [2, 3, 3, 2]=true := by decide +kernel
private theorem d6sync192 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_13 : rowCert [2, 4, 4, 2]=true := by decide +kernel
private theorem d6sync193 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_14 : rowCert [3, 2, 2, 3]=true := by decide +kernel
private theorem d6sync194 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_15 : rowCert [2, 2, 3, 2, 2]=true := by decide +kernel
private theorem d6sync195 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_16 : rowCert [3, 2, 4, 2, 3]=true := by decide +kernel
private theorem d6sync196 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_17 : rowCert [2, 3, 2, 2, 3, 2]=true := by decide +kernel
private theorem d6sync197 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_18 : rowCert [3, 2, 3, 3, 2, 3]=true := by decide +kernel
private theorem d6sync198 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_19 : rowCert [3, 2, 4, 4, 2, 3]=true := by decide +kernel
private theorem d6sync199 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_20 : rowCert [2, 3, 2, 4, 2, 3, 2]=true := by decide +kernel
private theorem d6sync200 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_21 : rowCert [2, 3, 2, 3, 3, 2, 3, 2]=true := by decide +kernel
private theorem d6sync201 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_22 : rowCert [2, 3, 2, 4, 4, 2, 3, 2]=true := by decide +kernel
private theorem d6sync202 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_23 : rowCert [3, 2, 3, 2, 2, 3, 2, 3]=true := by decide +kernel
private theorem d6sync203 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_24 : rowCert [3, 2, 3, 2, 4, 2, 3, 2, 3]=true := by decide +kernel
private theorem d6sync204 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_25 : rowCert [2, 2, 3, 2, 3, 3, 2, 3, 2, 2]=true := by decide +kernel
private theorem d6sync205 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_26 : rowCert [3, 2, 3, 2, 4, 4, 2, 3, 2, 3]=true := by decide +kernel
private theorem d6sync206 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_27 : rowCert [3, 3, 2, 3, 2, 2, 3, 2, 3, 3]=true := by decide +kernel
private theorem d6sync207 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_28 : rowCert [4, 2, 3, 2, 3, 3, 2, 3, 2, 4]=true := by decide +kernel
private theorem d6sync208 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_29 : rowCert [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3]=true := by decide +kernel
private theorem d6sync209 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_30 : rowCert [2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2]=true := by decide +kernel
private theorem d6sync210 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_31 : rowCert [3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3]=true := by decide +kernel
private theorem d6sync211 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_32 : rowCert [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2]=true := by decide +kernel
private theorem d6sync212 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_33 : rowCert [2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2]=true := by decide +kernel
private theorem d6sync213 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_34 : rowCert [3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3]=true := by decide +kernel
private theorem d6sync214 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_35 : rowCert [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3]=true := by decide +kernel
private theorem d6sync215 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_36 : rowCert [2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2]=true := by decide +kernel
private theorem d6sync216 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_37 : rowCert [3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3]=true := by decide +kernel
private theorem d6sync217 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_38 : rowCert [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]=true := by decide +kernel
private theorem d6sync218 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_39 : rowCert [2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2]=true := by decide +kernel
private theorem d6sync219 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_40 : rowCert [4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4]=true := by decide +kernel
private theorem d6sync220 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_41 : rowCert [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]=true := by decide +kernel
private theorem d6sync221 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_42 : rowCert [2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2]=true := by decide +kernel
private theorem d6sync222 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_43 : rowCert [4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4]=true := by decide +kernel
private theorem d6sync223 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_44 : rowCert [2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2]=true := by decide +kernel
private theorem d6sync224 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_45 : rowCert [3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3]=true := by decide +kernel
private theorem d6sync225 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_46 : rowCert [2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2]=true := by decide +kernel
private theorem d6sync226 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_47 : rowCert [3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3]=true := by decide +kernel
private theorem d6sync227 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_48 : rowCert [2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2]=true := by decide +kernel
private theorem d6sync228 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_49 : rowCert [3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3]=true := by decide +kernel
private theorem d6sync229 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_50 : rowCert [3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3]=true := by decide +kernel
private theorem d6sync230 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_51 : rowCert [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3]=true := by decide +kernel
private theorem d6sync231 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_52 : rowCert [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2]=true := by decide +kernel
private theorem d6sync232 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_53 : rowCert [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3]=true := by decide +kernel
private theorem d6sync233 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_54 : rowCert [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2]=true := by decide +kernel
private theorem d6sync234 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_55 : rowCert [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3]=true := by decide +kernel
private theorem d6sync235 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_56 : rowCert [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]=true := by decide +kernel
private theorem d6sync236 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_57 : rowCert [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3]=true := by decide +kernel
private theorem d6sync237 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_58 : rowCert [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]=true := by decide +kernel
private theorem d6sync238 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_59 : rowCert [4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4]=true := by decide +kernel
private theorem d6sync239 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_60 : rowCert [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]=true := by decide +kernel
private theorem d6sync240 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_61 : rowCert [4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4]=true := by decide +kernel
private theorem d6sync241 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_62 : rowCert [2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2]=true := by decide +kernel
private theorem d6sync242 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_63 : rowCert [3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3]=true := by decide +kernel
private theorem d6sync243 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_64 : rowCert [2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2]=true := by decide +kernel
private theorem d6sync244 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_65 : rowCert [3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3]=true := by decide +kernel
private theorem d6sync245 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_66 : rowCert [3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3]=true := by decide +kernel
private theorem d6sync246 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_67 : rowCert [2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2]=true := by decide +kernel
private theorem d6sync247 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_68 : rowCert [3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3]=true := by decide +kernel
private theorem d6sync248 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_69 : rowCert [2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2]=true := by decide +kernel
private theorem d6sync249 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_70 : rowCert [4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4]=true := by decide +kernel
private theorem d6sync250 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_71 : rowCert [2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2]=true := by decide +kernel
private theorem d6sync251 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_72 : rowCert [3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3]=true := by decide +kernel
private theorem d6sync252 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_73 : rowCert [2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2]=true := by decide +kernel
private theorem d6sync253 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_74 : rowCert [3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3]=true := by decide +kernel
private theorem d6sync254 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_75 : rowCert [3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3]=true := by decide +kernel
private theorem d6sync255 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_76 : rowCert [2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2]=true := by decide +kernel
private theorem d6sync256 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_77 : rowCert [3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3]=true := by decide +kernel
private theorem d6sync257 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_78 : rowCert [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]=true := by decide +kernel
private theorem d6sync258 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem row_79 : rowCert [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]=true := by decide +kernel
private theorem d6sync259 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem row_checked (j : Fin 80) : rowCert (palRow j)=true := by
  fin_cases j
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39
  · exact row_40
  · exact row_41
  · exact row_42
  · exact row_43
  · exact row_44
  · exact row_45
  · exact row_46
  · exact row_47
  · exact row_48
  · exact row_49
  · exact row_50
  · exact row_51
  · exact row_52
  · exact row_53
  · exact row_54
  · exact row_55
  · exact row_56
  · exact row_57
  · exact row_58
  · exact row_59
  · exact row_60
  · exact row_61
  · exact row_62
  · exact row_63
  · exact row_64
  · exact row_65
  · exact row_66
  · exact row_67
  · exact row_68
  · exact row_69
  · exact row_70
  · exact row_71
  · exact row_72
  · exact row_73
  · exact row_74
  · exact row_75
  · exact row_76
  · exact row_77
  · exact row_78
  · exact row_79
private theorem d6sync260 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem palRow_cover : ∀ a : Fin 10, (bodyPals a).all (fun p => (List.finRange 80).any (fun j => decide (p=palRow j)))=true := by
  intro a
  fin_cases a <;> decide +kernel
private theorem d6sync261 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem table_nodup : ∀ a : Fin 10, (bodyPals a).Nodup := by
  intro a
  fin_cases a <;> decide +kernel
private theorem d6sync262 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem table_length : ∀ a : Fin 10, (bodyPals a).length=(tau a).length+1 := by
  decide +kernel
private theorem d6sync263 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem table_good : ∀ a : Fin 10, (bodyPals a).all (fun p =>
    (p.reverse==p) && p.isInfixOf_internal (tau a))=true := by
  intro a
  fin_cases a <;> decide +kernel
private theorem d6sync264 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem table_eq (a : Fin 10) :
    (bodyPals a).toFinset=D6.RichPalindromes.palindromicFactors (tau a) := by
  have hsub : (bodyPals a).toFinset ⊆ D6.RichPalindromes.palindromicFactors (tau a) := by
    intro p hp
    have hh := List.all_eq_true.mp (table_good a) p (List.mem_toFinset.mp hp)
    simp only [Bool.and_eq_true,beq_iff_eq] at hh
    exact D6.RichPalindromes.mem_palindromicFactors.mpr
      ⟨hh.1,List.isInfixOf_internal_iff_isInfix.mp hh.2⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [List.toFinset_card_of_nodup (table_nodup a),table_length]
  exact D6.RichPalindromes.palindrome_bound (tau a)
private theorem d6sync265 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem body_rich (a : Fin 10) :
    (D6.RichPalindromes.palindromicFactors (tau a)).card=(tau a).length+1 := by
  rw [←table_eq,List.toFinset_card_of_nodup (table_nodup a),table_length]
private theorem d6sync266 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem mem_bodyPals {a : Fin 10} {p : List ℕ} :
    p ∈ bodyPals a ↔ p.reverse=p ∧ p <:+: tau a := by
  rw [←D6.RichPalindromes.mem_palindromicFactors,←table_eq]
  simp only [List.mem_toFinset]
private theorem d6sync267 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem free_class (a : Fin 10) (p : List ℕ) (hp : 0<p.length) (hpal : p.reverse=p)
    (hfactor : p <:+: tau a) (hb : freeBisp (freeGraph p)=true) :
    ∃ i : Fin 11, p=pal i := by
  have hm : p ∈ bodyPals a := mem_bodyPals.mpr ⟨hpal,hfactor⟩
  have hc := List.all_eq_true.mp (palRow_cover a) p hm
  obtain ⟨j,hj,he⟩ := List.any_eq_true.mp hc
  have hep : p=palRow j := of_decide_eq_true he
  have hh : rowCert p=true := by rw [hep]; exact row_checked j
  have hne : p≠[] := List.length_pos_iff.mp hp
  have hb' : freeBisp (fastGraph p)=true := by rw [fastGraph_eq]; exact hb
  exact rowCert_sound p hne hb' hh
private theorem d6sync268 : True := True.intro
end

end D6.RichFreeData


namespace D6.RichNecessity
open List D6.RichPalindromes D6.RichReturnTransport
variable {α : Type*} [DecidableEq α]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem factors_reverse (w : List α) : palindromicFactors w.reverse=palindromicFactors w := by
  ext p
  rw [mem_palindromicFactors,mem_palindromicFactors]
  constructor
  · rintro ⟨hp,h⟩
    exact ⟨hp,by simpa only [hp,List.reverse_reverse] using h.reverse⟩
  · rintro ⟨hp,h⟩
    exact ⟨hp,by simpa only [hp] using h.reverse⟩
private theorem d6sync269 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem rich_suffix {w p : List α} (hps : p <:+ w)
    (hw : (palindromicFactors w).card=w.length+1) :
    (palindromicFactors p).card=p.length+1 := by
  have hwr : (palindromicFactors w.reverse).card=w.reverse.length+1 := by
    simpa only [factors_reverse,List.length_reverse] using hw
  have h := rich_prefix w.reverse p.reverse hps.reverse hwr
  simpa only [factors_reverse,List.length_reverse] using h
private theorem d6sync270 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem rich_factor {w p : List α} (hps : p <:+: w)
    (hw : (palindromicFactors w).card=w.length+1) :
    (palindromicFactors p).card=p.length+1 := by
  obtain ⟨u,v,h⟩ := hps
  have hpre : u++p <+: w := ⟨v,h⟩
  exact rich_suffix (List.suffix_append u p) (rich_prefix w (u++p) hpre hw)
private theorem d6sync271 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem rich_return (p C : List α) (hp : 0<p.length) (hpal : p.reverse=p)
    (hret : Complete p C) (hC : (palindromicFactors C).card=C.length+1) : C.reverse=C := by
  have hne : C ≠ [] := by intro he; rw [he] at hret; have hh := hret.2.2.1; simp at hh
  obtain ⟨w,a,rfl⟩ := D6.RichImageEdges.exists_concat hne
  have hsub := palindromicFactors_mono (List.infix_append_left (l₁:=w) (l₂:=[a]))
  have hcount := Finset.card_sdiff_add_card_eq_card hsub
  have hbound := palindrome_bound w
  have hpos : 1≤(palindromicFactors (w++[a]) \ palindromicFactors w).card := by
    simp only [List.length_append,List.length_singleton] at hC
    omega
  obtain ⟨q,hq⟩ := Finset.one_le_card.mp hpos
  obtain ⟨hqnew,hqold⟩ := Finset.mem_sdiff.mp hq
  have hqp := (mem_palindromicFactors.mp hqnew).1
  have hqs := new_palindrome_suffix hqnew hqold
  have hpw : p <+: w :=
    List.prefix_of_prefix_length_le hret.1 (List.prefix_append w [a])
      (by have hh := hret.2.2.1; simp only [List.length_append,List.length_singleton] at hh; omega)
  have hlarge : p.length<q.length := by
    by_contra h
    have hsp : q <:+ p := List.suffix_of_suffix_length_le hqs hret.2.1 (by omega)
    exact hqold (mem_palindromicFactors.mpr ⟨hqp,hsp.isInfix.trans hpw.isInfix⟩)
  by_cases he : q=w++[a]
  · simpa only [he] using hqp
  have hshort : q.length<(w++[a]).length := by
    have hh := hqs.length_le
    by_contra h
    exact he (hqs.eq_of_length (by omega))
  have hps : p <:+ q := List.suffix_of_suffix_length_le hret.2.1 hqs (by omega)
  have hpp : p <+: q := by simpa only [hpal,hqp] using hps.reverse
  obtain ⟨U,hU⟩ := hqs
  obtain ⟨V,hV⟩ := hpp
  have hUn : U ≠ [] := by
    intro h
    exact he (by simpa only [h,List.nil_append] using hU)
  have hVn : V ≠ [] := by
    intro h
    have heq : p=q := by simpa only [h,List.append_nil] using hV
    exact Nat.ne_of_lt hlarge (congrArg List.length heq)
  exact False.elim ((noInterior_iff p (w++[a])).mp hret.2.2.2
    ⟨U,V,hUn,hVn,by rw [←hU,←hV]; simp [List.append_assoc]⟩)
private theorem d6sync272 : True := True.intro
end

end D6.RichNecessity

namespace D6.RichBodyCertificate
open List D6.RichPalindromes D6.RichReturnTransport D6.RichCandidateData D6.RichNecessity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem body_rich : ∀ a : Fin 10,
    (palindromicFactors (D6.RichCandidateData.tails a)).card=(D6.RichCandidateData.tails a).length+1 := by
  exact D6.RichFreeData.body_rich
private theorem d6sync273 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem body_return (a : Fin 10) (p C : List ℕ) (hp : 0<p.length) (hpal : p.reverse=p)
    (hret : Complete p C) (hC : C <:+: D6.RichCandidateData.tails a) : C.reverse=C :=
  rich_return p C hp hpal hret (rich_factor hC (body_rich a))
private theorem d6sync274 : True := True.intro
end

end D6.RichBodyCertificate


namespace D6.RichFreeReturns
open List D6.RichMarkedCode D6.RichParsing D6.RichImageEdges D6.RichLanguage D6.RichSourceData
open D6.RichGraphs D6.RichReturnTransport D6.RichCandidateData
open D6.RichFreeData D6.RichCodedStructure
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev body := D6.RichCandidateData.tails

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem free_prefix (p x S : List ℕ) (hp : 0 ∉ p) (hpre : p <+: x++0::S) : p <+: x := by
  induction x generalizing p with
  | nil =>
    cases p with
    | nil => exact List.prefix_rfl
    | cons a p =>
      have hh := List.cons_prefix_cons.mp hpre
      have ha : a=0 := hh.1
      exact False.elim (hp (by simp [ha]))
  | cons a x ih =>
    cases p with
    | nil => exact List.nil_prefix
    | cons b p =>
      have hh := List.cons_prefix_cons.mp hpre
      have ht : p <+: x++0::S := hh.2
      exact List.cons_prefix_cons.mpr ⟨hh.1,ih p (fun h => hp (by simp [h])) ht⟩
private theorem d6sync275 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem no_shorter_suffix (p x y : List ℕ) (hp : 0<p.length)
    (hpx : p <+: x) (hxy : x <:+ y) (hno : NoLater p y) : y.length≤x.length := by
  by_contra h
  obtain ⟨U,hU⟩ := hxy
  have hUl : 0<U.length := by
    have hh := congrArg List.length hU
    simp only [List.length_append] at hh
    omega
  have hxpos : 0<x.length := hp.trans_le hpx.length_le
  have hj : U.length<y.length := by
    have hh := congrArg List.length hU
    simp only [List.length_append] at hh
    omega
  have hocc : p <+: y.drop U.length := by rw [←hU]; simpa using hpx
  exact hno ⟨U.length,hj⟩ hUl hocc
private theorem d6sync276 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem last_unique (p r x y : List ℕ) (hp : 0<p.length)
    (hpx : p <+: x) (hpy : p <+: y) (hxr : x <:+ r) (hyr : y <:+ r)
    (hx : NoLater p x) (hy : NoLater p y) : x=y := by
  rcases le_total x.length y.length with hle | hle
  · have hxy := List.suffix_of_suffix_length_le hxr hyr hle
    have hge := no_shorter_suffix p x y hp hpx hxy hy
    exact hxy.eq_of_length (by omega)
  · have hyx := List.suffix_of_suffix_length_le hyr hxr hle
    have hge := no_shorter_suffix p y x hp hpy hyx hx
    exact (hyx.eq_of_length (by omega)).symm
private theorem d6sync277 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem noLater_left (p C x B : List ℕ) (v : List (Fin 10))
    (he : C=x++code 0 body v++B) (hret : Complete p C) : NoLater p x := by
  intro j hj hocc
  obtain ⟨W,hW⟩ := hocc
  have htake : x.take j.val ≠ [] := by
    intro hnil
    have hh : (x.take j.val).length=j.val := by simp [List.length_take,Nat.min_eq_left j.isLt.le]
    rw [hnil] at hh
    simp only [List.length_nil] at hh
    omega
  have hright : W++code 0 body v++B≠[] := by simp [code_tail]
  have hproper : ProperFactor p C := by
    refine ⟨x.take j.val,W++code 0 body v++B,htake,hright,?_⟩
    calc
      C=x++code 0 body v++B := he
      _ =(x.take j.val++x.drop j.val)++code 0 body v++B := by rw [List.take_append_drop]
      _ =x.take j.val++p++(W++code 0 body v++B) := by rw [←hW]; simp [List.append_assoc]
  exact (noInterior_iff p C).mp hret.2.2.2 hproper
private theorem d6sync278 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem complete_reverse (p C : List ℕ) (hp : p.reverse=p) (hret : Complete p C) :
    Complete p C.reverse := by
  refine ⟨by simpa only [hp] using hret.2.1.reverse,
    by simpa only [hp] using hret.1.reverse,by simpa using hret.2.2.1,?_⟩
  apply (noInterior_iff p C.reverse).mpr
  rintro ⟨U,V,hU,hV,he⟩
  have hh := congrArg List.reverse he
  have hproper : ProperFactor p C :=
    ⟨V.reverse,U.reverse,by simpa using hV,by simpa using hU,
      by simpa only [List.reverse_reverse,List.reverse_append,hp,List.append_assoc] using hh⟩
  exact (noInterior_iff p C).mp hret.2.2.2 hproper
private theorem d6sync279 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem last_body (i : Fin 11) (a : Fin 10) (x : List ℕ)
    (hpx : pal i <+: x) (hxr : x <:+ body a) (hno : NoLater (pal i) x) :
    selected i a=true ∧ x=pal i++(stem i).reverse := by
  have hpbody : pal i <:+: body a := hpx.isInfix.trans hxr.isInfix
  have hs : selected i a=true := by
    rw [←occurrence_data i a]
    simpa only [decide_eq_true_eq] using hpbody
  refine ⟨hs,last_unique (pal i) (body a) x (pal i++(stem i).reverse) (pal_positive i)
    hpx (List.prefix_append _ _) hxr (last_data i a hs) hno (canonical_last i)⟩
private theorem d6sync280 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem body_factor (j : Fin 10) (v : List (Fin 10)) (hj : j ∈ v) : body j <:+: code 0 body v := by
  obtain ⟨U,V,h⟩ := List.mem_iff_append.mp hj
  have hi : [j] <:+: v := ⟨U,V,by simpa using h.symm⟩
  have hc := (code_infix_iff 0 body no_zero tails_inj [j] v).mpr hi
  have hb : body j <:+: code 0 body [j] := ⟨[0],[0],by simp [code,List.append_assoc]⟩
  exact hb.trans hc
private theorem d6sync281 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem proper_middle (p C x M B : List ℕ) (hx : x≠[]) (hB : B≠[])
    (hC : C=x++M++B) (h : p <:+: M) : ProperFactor p C := by
  obtain ⟨U,V,he⟩ := h
  refine ⟨x++U,V++B,by simp [hx],by simp [hB],?_⟩
  rw [hC,←he]
  simp [List.append_assoc]
private theorem d6sync282 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem constant_pal {α : Type*} (v : List α) (a : α) (h : ∀ x ∈ v, x=a) : v.reverse=v := by
  have he : v=List.replicate v.length a := by
    induction v with
    | nil => rfl
    | cons x v ih =>
      have hx : x=a := h x (by simp)
      have hv : ∀ y ∈ v, y=a := by intro y hy; exact h y (by simp [hy])
      rw [hx,ih hv]
      simp [List.replicate_succ]
  rw [he]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def bodyLetter (a : Fin 10) : Fin 10 := if a=9 then 9 else a+1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source_free_pal (v : List (Fin 10)) (hv : v ∈ L10) (hz : (0 : Fin 10) ∉ v) :
    v.reverse=v := by
  change v ∈ lang 0 r10 at hv
  rw [lang_image 0 r10 r10_cover] at hv
  obtain ⟨u,hu,hi⟩ := hv
  rcases infix_body_of_free 0 r10 hz u hi with he | ⟨a,ha,hbody⟩
  · rw [he]; rfl
  · apply constant_pal v (D6.RichFreeReturns.bodyLetter a)
    intro j hj
    have hm := hbody.subset hj
    have hconst : ∀ (a j : Fin 10), j ∈ r10 a → j=D6.RichFreeReturns.bodyLetter a := by decide +kernel
    exact hconst a j hm
private theorem d6sync284 : True := True.intro
end

end D6.RichFreeReturns

namespace D6.RichFreeReturns
open List D6.RichMarkedCode D6.RichParsing D6.RichImageEdges D6.RichLanguage D6.RichSourceData
open D6.RichGraphs D6.RichReturnTransport D6.RichCandidateData D6.RichCodeBranches
open D6.RichFreeData D6.RichCodedStructure


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem crossing_return (i : Fin 11) (C : List ℕ) (hCL : C ∈ L)
    (hret : Complete (pal i) C) (hz : 0 ∈ C) : C.reverse=C := by
  obtain ⟨x,v,B,hx,hB,he⟩ := image_parse L10 0 body no_zero C hCL hz
  have heC : C=x++code 0 body v++B := by
    rw [code_tail]
    simpa only [D6.RichImageEdges.sigma,List.append_assoc,List.cons_append] using he
  have hpx : pal i <+: x := free_prefix (pal i) x (sigma 0 body v++B) (pal_free i)
    (by simpa only [heC,code_tail,D6.RichImageEdges.sigma,List.append_assoc,List.cons_append] using hret.1)
  obtain ⟨a,b,hEdge,hxa,hBb⟩ := factor_context x B v hx hB (heC ▸ hCL)
  obtain ⟨hsa,hX⟩ := last_body i a x hpx hxa (noLater_left _ _ x B v heC hret)
  have hrret := complete_reverse (pal i) C (pal_pal i) hret
  have heR : C.reverse=B.reverse++code 0 body v.reverse++x.reverse := by
    rw [heC,partial_reverse 0 body tails_pal]
  have hpB : pal i <+: B.reverse := free_prefix (pal i) B.reverse
    (sigma 0 body v.reverse++x.reverse) (pal_free i)
    (by simpa only [heR,code_tail,D6.RichImageEdges.sigma,List.append_assoc,List.cons_append] using hrret.1)
  have hBbs : B.reverse <:+ body b := by simpa only [tails_pal] using hBb.reverse
  obtain ⟨hsb,hBre⟩ := last_body i b B.reverse hpB hBbs
    (noLater_left _ _ B.reverse x.reverse v.reverse heR hrret)
  have hBform : B=stem i++pal i := by
    have hh := congrArg List.reverse hBre
    simpa only [List.reverse_reverse,List.reverse_append,pal_pal] using hh
  have hxn : x≠[] := by
    intro he0
    have hh := hpx.length_le
    have hp := pal_positive i
    rw [he0] at hh
    simp only [List.length_nil] at hh
    omega
  have hBn : B≠[] := by
    intro he0
    have hh := hpB.length_le
    have hp := pal_positive i
    simp only [he0,List.reverse_nil,List.length_nil] at hh
    omega
  have hnone : ∀ j ∈ v, ¬selected i j=true := by
    intro j hj hsel
    have hpbody : pal i <:+: body j := of_decide_eq_true ((occurrence_data i j).trans hsel)
    have hpcode : pal i <:+: code 0 body v := hpbody.trans (body_factor j v hj)
    have hproper := proper_middle (pal i) C x (code 0 body v) B hxn hBn heC hpcode
    exact (noInterior_iff _ C).mp hret.2.2.2 hproper
  have hvpal : v.reverse=v := by
    by_cases hi : i=0
    · subst i
      apply source_free_pal v
      · apply lang_factorial 0 r10 _ hEdge
        exact ⟨[a],[b],by simp [Edge]⟩
      · intro h0
        exact hnone 0 h0 zero_selected
    · have ha : threshold i≤a.val := (selected_other i hi a).mp hsa
      have hb : threshold i≤b.val := (selected_other i hi b).mp hsb
      have hv : ∀ j ∈ v, j.val<threshold i := by
        intro j hj
        by_contra hn
        have hge : threshold i≤j.val := by omega
        exact hnone j hj ((selected_other i hi j).mpr hge)
      obtain ⟨k,hk,hv⟩ := D6.RichHighGap.high_gap (threshold i)
        ((threshold_bound i).trans (by decide)) v a b hEdge ha hb hv
      rw [hv]
      exact D6.RichHighGap.P_pal k
  have hcode : (code 0 body v).reverse=code 0 body v := by rw [←code_reverse 0 body tails_pal,hvpal]
  rw [heC,hX,hBform]
  simp only [List.reverse_append,List.reverse_reverse,pal_pal,hcode,List.append_assoc]
private theorem d6sync285 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem window_small (a : Fin 10) (y : ℕ) (hy : y ∈ 0::(body a++[0])) : y<5 := by
  simp only [List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at hy
  rcases hy with h | h | h
  · omega
  · exact letters_small a y h
  · omega
private theorem d6sync286 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem free_graph_iff (p : List ℕ) (hp : 0 ∉ p) (y z : ℕ) :
    Edge L p y z ↔ (y,z) ∈ freeGraph p := by
  rw [image_edge_free_iff L10 source10_left (singleton_mem 0 r10) 0 body no_zero p hp]
  constructor
  · rintro ⟨a,ha⟩
    have hy : y<5 := window_small a y (ha.subset (by simp))
    have hz : z<5 := window_small a z (ha.subset (by simp))
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hy,Finset.mem_range.mpr hz⟩,a,ha⟩
  · intro h
    exact (Finset.mem_filter.mp h).2
private theorem d6sync287 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem free_return (p C : List ℕ) (hp : 0<p.length) (hpal : p.reverse=p)
    (hfree : 0 ∉ p) (hb : Bispecial L p) (hCL : C ∈ L) (hret : Complete p C) :
    C.reverse=C := by
  have hpL : p ∈ L := by
    obtain ⟨a,a',b,b',hne,he,he'⟩ := hb.1
    apply factorial _ he
    exact ⟨[a],[b],by simp [Edge]⟩
  have hbi : freeBisp (freeGraph p)=true :=
    (D6.RichCodeBranches.semantic_bisp (free_graph_iff p hfree)).mp hb
  obtain ⟨u,hu,hi⟩ := hpL
  rcases infix_body_of_free 0 body hfree u hi with he | ⟨a,ha,hBody⟩
  · subst p; simp at hp
  obtain ⟨i,he⟩ := free_class a p hp hpal hBody hbi
  subst p
  by_cases hz : (0 : ℕ) ∈ C
  · exact crossing_return i C hCL hret hz
  · obtain ⟨u,hu,hi⟩ := hCL
    rcases infix_body_of_free 0 body hz u hi with he | ⟨a,ha,hBody⟩
    · subst C
      have hh := hret.2.2.1
      simp at hh
    · exact D6.RichBodyCertificate.body_return a (pal i) C (pal_positive i) (pal_pal i) hret hBody
private theorem d6sync288 : True := True.intro
end

end D6.RichFreeReturns


namespace D6.RichReturn101
open List D6.RichMarkedCode D6.RichParsing D6.RichImageEdges D6.RichLanguage D6.RichSourceData
open D6.RichGraphs D6.RichReturnTransport D6.RichCandidateData D6.RichCodedStructure D6.RichFreeReturns
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev body := D6.RichCandidateData.tails

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def A (a : Fin 10) : Prop := a=0 ∨ a=1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
instance (a : Fin 10) : Decidable (A a) := by unfold A; infer_instance
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem one_support : ∀ a : Fin 10, (1 : ℕ) ∈ body a → A a := by decide +kernel
private theorem d6sync289 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source_one_left : ∀ a : Fin 10, G0 a 1 → a=0 := by unfold G0; decide +kernel
private theorem d6sync290 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source_one_right : ∀ a : Fin 10, G0 1 a → a=0 := by unfold G0; decide +kernel
private theorem d6sync291 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source_zero_left : ∀ a : Fin 10, A a → G0 a 0 → a=1 := by unfold A G0; decide +kernel
private theorem d6sync292 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem not_internal_code (C : List ℕ) (D : List (Fin 10))
    (hCD : C=[1]++code 0 body D++[1]) (hret : Complete [1,0,1] C) :
    ¬[0,1] <:+: D ∧ ¬[1,0] <:+: D := by
  have hno : ¬[1,0,1] <:+: code 0 body D := by
    intro h
    exact (noInterior_iff _ C).mp hret.2.2.2
      (proper_middle _ C [1] (code 0 body D) [1] (by decide) (by decide) hCD h)
  constructor
  · intro h
    have hc := (code_infix_iff 0 body no_zero tails_inj [0,1] D).mpr h
    have hf : [1,0,1] <:+: code 0 body [0,1] := by decide +kernel
    exact hno (hf.trans hc)
  · intro h
    have hc := (code_infix_iff 0 body no_zero tails_inj [1,0] D).mpr h
    have hf : [1,0,1] <:+: code 0 body [1,0] := by decide +kernel
    exact hno (hf.trans hc)
private theorem d6sync293 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem one_forces_pair (D : List (Fin 10)) (hD : D ∈ L10) (h1 : (1 : Fin 10) ∈ D)
    (hne : D≠[1]) : [0,1] <:+: D ∨ [1,0] <:+: D := by
  obtain ⟨U,V,h⟩ := List.mem_iff_append.mp h1
  cases U with
  | nil =>
    have he : D=1::V := by simpa using h
    cases V with
    | nil => exact False.elim (hne he)
    | cons b V =>
      have hb : [1,b] ∈ L10 := by
        apply lang_factorial 0 r10 _ hD
        exact ⟨[],V,by simpa [he]⟩
      have hg := (graph_empty10 1 b).mp hb
      have hb0 := source_one_right b hg
      exact Or.inr (by rw [he,hb0]; exact ⟨[],V,rfl⟩)
  | cons a U =>
    have hUn : a::U≠[] := by simp
    obtain ⟨W,b,hW⟩ := D6.RichImageEdges.exists_concat hUn
    have he : D=W++b::1::V := by rw [h,hW]; simp [List.append_assoc]
    have hb : [b,1] ∈ L10 := by
      apply lang_factorial 0 r10 _ hD
      exact ⟨W,V,by simpa [he,List.append_assoc]⟩
    have hg := (graph_empty10 b 1).mp hb
    have hb0 := source_one_left b hg
    exact Or.inl (by rw [he,hb0]; exact ⟨W,V,by simp [List.append_assoc]⟩)
private theorem d6sync294 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem head_A (C : List ℕ) (D : List (Fin 10)) (hDn : D≠[])
    (hCD : C=[1]++code 0 body D++[1]) (hpre : [1,0,1] <+: C) :
    ∃ a : Fin 10, ∃ R : List (Fin 10), D=a::R ∧ A a := by
  cases D with
  | nil => contradiction
  | cons a R =>
    have he : C=1::0::(sigma 0 body (a::R)++[1]) := by
      rw [hCD,code_tail]
      simp [D6.RichImageEdges.sigma,List.append_assoc]
    rw [he] at hpre
    have hh := (List.cons_prefix_cons.mp ((List.cons_prefix_cons.mp hpre).2)).2
    have hh' : [1] <+: body a++0::(sigma 0 body R++[1]) := by
      simpa only [D6.RichImageEdges.sigma_cons,List.append_assoc,List.cons_append] using hh
    have hp : [1] <+: body a := free_prefix [1] (body a) _ (by decide) hh'
    exact ⟨a,R,rfl,one_support a (hp.subset (by simp))⟩
private theorem d6sync295 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem exterior_one (D : List (Fin 10)) (a b c : Fin 10) (R : List (Fin 10))
    (hE : Edge L10 D a b) (ha : A a) (hShape : D=c::R) (hc : A c)
    (hno1 : (1 : Fin 10) ∉ D) : a=1 := by
  have hc0 : c=0 := by
    rcases hc with hc | hc
    · exact hc
    · exact False.elim (hno1 (by rw [hShape,hc]; simp))
  have hpair : [a,0] ∈ L10 := by
    apply lang_factorial 0 r10 _ hE
    exact ⟨[],R++[b],by simp [Edge,hShape,hc0]⟩
  exact source_zero_left a ha ((graph_empty10 a 0).mp hpair)
private theorem d6sync296 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem single_noInterior (D : List (Fin 10)) (hD : (1 : Fin 10) ∉ D) :
    NoInterior [1] (1::(D++[1])) := by
  apply (noInterior_iff _ _).mpr
  rintro ⟨U,V,hU,hV,he⟩
  cases U with
  | nil => contradiction
  | cons a U =>
    obtain ⟨W,b,hVshape⟩ := D6.RichImageEdges.exists_concat hV
    rw [hVshape] at he
    have hh : 1::(D++[1])=a::((U++[1]++W)++[b]) := by simpa [List.append_assoc] using he
    have htail := (List.cons.inj hh).2
    have hInner := (List.append_singleton_inj.mp htail).1
    exact hD (by rw [hInner]; simp)
private theorem d6sync297 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem return101 (C : List ℕ) (hCL : C ∈ L) (hret : Complete [1,0,1] C) : C.reverse=C := by
  obtain ⟨D,hDL,hCD⟩ := partial_parse_return L10 (lang_factorial 0 r10) 0 body no_zero
    tails_inj tails_pal [1] [1] [] (by decide) (by decide) C hCL hret.1 hret.2.1
  have hDn : D≠[] := by
    intro he
    have hh := hret.2.2.1
    rw [hCD,he] at hh
    simp [code] at hh
  obtain ⟨hn01,hn10⟩ := not_internal_code C D hCD hret
  by_cases he : D=[1]
  · rw [hCD,he]
    decide +kernel
  have hno1 : (1 : Fin 10) ∉ D := by
    intro h1
    rcases one_forces_pair D hDL h1 he with h | h
    · exact hn01 h
    · exact hn10 h
  obtain ⟨c,R,hHead,hc⟩ := head_A C D hDn hCD hret.1
  have hCR : C.reverse=[1]++code 0 body D.reverse++[1] := by
    rw [hCD,partial_reverse 0 body tails_pal]
    rfl
  have hpR : [1,0,1] <+: C.reverse := by simpa using hret.2.1.reverse
  obtain ⟨d,S,hHeadR,hd⟩ := head_A C.reverse D.reverse (by simpa using hDn) hCR hpR
  obtain ⟨a,b,hE,hxa,hBb⟩ := factor_context [1] [1] D (by decide) (by decide) (hCD ▸ hCL)
  have ha : A a := one_support a (hxa.subset (by simp))
  have hb : A b := one_support b (hBb.subset (by simp))
  have ha1 := exterior_one D a b c R hE ha hHead hc hno1
  have hb1 := exterior_one D.reverse b a d S (D6.RichHighGap.edge_reverse D a b hE)
    hb hHeadR hd (by simpa using hno1)
  have hSrc : 1::(D++[1]) ∈ L10 := by simpa only [D6.RichImageEdges.Edge,ha1,hb1] using hE
  have hPal := source_complete_returns [1] (1::(D++[1])) (by decide) rfl hSrc
    (by exact ⟨D++[1],rfl⟩) (by exact ⟨1::D,rfl⟩) (by simp) (single_noInterior D hno1)
  have hPal' : 1::(D.reverse++[1])=1::(D++[1]) := by
    simpa only [List.reverse_cons,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.append_assoc,List.reverse_nil,List.nil_append,List.append_nil,List.cons_append] using hPal
  have hDpal : D.reverse=D := (List.append_left_inj [1]).mp (List.cons.inj hPal').2
  rw [hCD]
  exact partial_palindrome 0 body tails_pal [1] D hDpal
private theorem d6sync298 : True := True.intro
end

end D6.RichReturn101

namespace D6.RichCodedRich
open List D6.RichImageEdges D6.RichGraphs D6.RichCodedStructure D6.RichReturnTransport

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem special_bispecial (p : List ℕ) (hp : p.reverse=p) (hs : D6.RichSpecial.RightSpecial L p) :
    Bispecial L p := by
  obtain ⟨a,b,hab,ha,hb⟩ := hs
  obtain ⟨c,hc⟩ := left_ext _ ha
  obtain ⟨d,hd⟩ := left_ext _ hb
  have hrc : Edge L p a c := by
    have hh := reversal _ hc
    simpa only [Edge,List.reverse_cons,List.reverse_append,List.reverse_singleton,
      hp,List.singleton_append,List.append_assoc,List.cons_append,List.reverse_nil,List.nil_append,List.append_nil] using hh
  have hrd : Edge L p b d := by
    have hh := reversal _ hd
    simpa only [Edge,List.reverse_cons,List.reverse_append,List.reverse_singleton,
      hp,List.singleton_append,List.append_assoc,List.cons_append,List.reverse_nil,List.nil_append,List.append_nil] using hh
  exact ⟨⟨a,b,c,d,hab,hrc,hrd⟩,⟨c,d,a,b,hab,hc,hd⟩⟩
private theorem d6sync299 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem language_rich (w : List ℕ) (hw : w ∈ L) :
    (D6.RichPalindromes.palindromicFactors w).card=w.length+1 := by
  apply D6.RichSpecial.rich_of_special_returns L factorial reversal biextendible ?_ w hw
  intro p C hpos hpal hCL hs hpre hsuf hlen hno
  have hb := special_bispecial p hpal hs
  have hret : Complete p C := ⟨hpre,hsuf,hlen,hno⟩
  by_cases hz : (0 : ℕ) ∈ p
  · by_cases he : p=[1,0,1]
    · subst p; exact D6.RichReturn101.return101 C hCL hret
    · exact marked_return p C hz hb hpal hCL hret he
  · exact D6.RichFreeReturns.free_return p C hpos hpal hz hb hCL hret
private theorem d6sync300 : True := True.intro
end

end D6.RichCodedRich


namespace D6.RichInfiniteLang
open List
variable {α : Type*}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem infinite_word_exists (L : Set (List α)) (hempty : [] ∈ L)
    (hright : ∀ v ∈ L, ∃ a : α, v++[a] ∈ L)
    (hfac : ∀ v ∈ L, ∀ u, u <:+: v → u ∈ L) :
    ∃ w : ℕ → α, ∀ i n : ℕ, List.ofFn (fun j : Fin n => w (i+j.val)) ∈ L := by
  classical
  let next : {v : List α // v ∈ L} → α := fun v => Classical.choose (hright v.val v.property)
  let extend : {v : List α // v ∈ L} → {v : List α // v ∈ L} :=
    fun v => ⟨v.val++[next v],Classical.choose_spec (hright v.val v.property)⟩
  let states : ℕ → {v : List α // v ∈ L} :=
    fun n => Nat.rec ⟨[],hempty⟩ (fun _ v => extend v) n
  let word : ℕ → α := fun n => next (states n)
  have hstep (n : ℕ) : (states (n+1)).val=(states n).val++[word n] := rfl
  have hstates (n : ℕ) : (states n).val=List.ofFn (fun j : Fin n => word j.val) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstep,ih,List.ofFn_succ']
      simp [List.concat_eq_append]
  refine ⟨word,?_⟩
  intro i n
  have he : List.ofFn (fun j : Fin n => word (i+j.val))=(states (i+n)).val.drop i := by
    rw [hstates]
    apply List.ext_getElem
    · simp
    · intro k hk hk'
      simp only [List.getElem_ofFn,List.getElem_drop]
  rw [he]
  exact hfac _ (states (i+n)).property _ (List.drop_suffix i _).isInfix
private theorem d6sync301 : True := True.intro
end

end D6.RichInfiniteLang


namespace D6.RichCandidateWord
open List D6.RichPalindromes D6.RichCodedStructure
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem pal_map_iff (f : α → β) (hf : Function.Injective f) (w : List α) (q : List β) :
    q ∈ palindromicFactors (w.map f) ↔
      ∃ p : List α, p ∈ palindromicFactors w ∧ q=p.map f := by
  have hmf : Function.Injective (List.map f) := List.map_injective_iff.mpr hf
  constructor
  · intro hq
    obtain ⟨hpal,A,B,h⟩ := mem_palindromicFactors.mp hq
    let p := (w.drop A.length).take q.length
    have hpw : p <:+: w := (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    have hpm : p.map f=q := by
      dsimp [p]
      rw [List.map_take,List.map_drop,←h]
      simp [List.append_assoc]
    have hpp : p.reverse=p := by
      apply hmf
      calc
        p.reverse.map f=(p.map f).reverse := by simp
        _=q.reverse := by rw [hpm]
        _=q := hpal
        _=p.map f := hpm.symm
    exact ⟨p,mem_palindromicFactors.mpr ⟨hpp,hpw⟩,hpm.symm⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨hpp,hpw⟩ := mem_palindromicFactors.mp hp
    have hmapPal : (p.map f).reverse=p.map f := by
      calc
        (p.map f).reverse=p.reverse.map f := List.map_reverse.symm
        _=p.map f := congrArg (List.map f) hpp
    exact mem_palindromicFactors.mpr ⟨hmapPal,hpw.map f⟩
private theorem d6sync302 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem pal_map_card (f : α → β) (hf : Function.Injective f) (w : List α) :
    (palindromicFactors w).card=(palindromicFactors (w.map f)).card := by
  apply Finset.card_bij (fun p hp => p.map f)
  · intro p hp
    exact (pal_map_iff f hf w (p.map f)).mpr ⟨p,hp,rfl⟩
  · intro p hp q hq he
    exact (List.map_injective_iff.mpr hf) he
  · intro q hq
    obtain ⟨p,hp,he⟩ := (pal_map_iff f hf w q).mp hq
    exact ⟨p,hp,he.symm⟩
private theorem d6sync303 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem letters_bound (v : List ℕ) (hv : v ∈ L) : ∀ a ∈ v, a<5 := by
  obtain ⟨u,hu,hvu⟩ := hv
  intro a ha
  have hm := hvu.subset ha
  change a ∈ u.flatMap (fun c => D6.RichCandidateData.tails c++[0]) at hm
  obtain ⟨c,hc,hac⟩ := List.mem_flatMap.mp hm
  rcases List.mem_append.mp hac with hac | hac
  · exact D6.RichCandidateData.letters_small c a hac
  · have he : a=0 := by simpa using hac
    omega
private theorem d6sync304 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem candidate (hRich : ∀ v ∈ L, (palindromicFactors v).card=v.length+1) :
    ∃ w : ℕ → Fin 5, (∀ i n : ℕ,
      (palindromicFactors (List.ofFn (fun j : Fin n => w (i+j.val)))).card=n+1) ∧
      (∀ i n : ℕ, (List.ofFn (fun j : Fin n => w (i+j.val))).map Fin.val ∈ L) := by
  have he : ([] : List ℕ) ∈ L := ⟨[2],D6.RichLanguage.singleton_mem 0 D6.RichSourceData.r10 2,[],[0],rfl⟩
  have hr : ∀ v ∈ L, ∃ a : ℕ, v++[a] ∈ L := by
    intro v hv
    obtain ⟨a,ha⟩ := left_ext v.reverse (reversal v hv)
    exact ⟨a,by simpa only [List.reverse_cons,List.reverse_reverse] using reversal _ ha⟩
  obtain ⟨u,hu⟩ := D6.RichInfiniteLang.infinite_word_exists L he hr factorial
  have hb : ∀ n : ℕ, u n<5 := by
    intro n
    have h := letters_bound _ (hu n 1) (u n) (by simp)
    exact h
  let w : ℕ → Fin 5 := fun n => ⟨u n,hb n⟩
  have hmap (i n : ℕ) : (List.ofFn (fun j : Fin n => w (i+j.val))).map Fin.val=
      List.ofFn (fun j : Fin n => u (i+j.val)) := by
    rw [List.map_ofFn]
    rfl
  refine ⟨w,?_,?_⟩
  · intro i n
    rw [pal_map_card Fin.val Fin.val_injective,hmap]
    simpa using hRich _ (hu i n)
  · intro i n
    rw [hmap]
    exact hu i n
private theorem d6sync305 : True := True.intro
end

end D6.RichCandidateWord


namespace D6.RichBounds
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev V := Fin 10 → ℤ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def M (q : V) : V :=
  ![q 0 + q 1 + q 2 + q 3 + q 4 + q 5 + q 6 + q 7 + q 8 + q 9,
    q 0, q 1, q 2, q 3, q 4, q 5, q 6, q 7, q 8 + 2 * q 9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def W (q : V) : ℤ :=
  2*q 0 + 3*q 1 + q 2 + 2*q 3 + 3*q 4 + 6*q 5 +
    11*q 6 + 20*q 7 + 39*q 8 + 75*q 9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def ell : Fin 9 → ℤ := ![0,0,0,1,2,4,9,18,38]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def state (a n : ℕ) : Fin 9 := ⟨(a+n)%9, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cost (a b n : ℕ) : V :=
  ![641,0,0,0,0,0,0,0,0,
    641*((if state a n = 8 then 1 else 0) + (if state b n = 8 then 1 else 0))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def K (a b n : ℕ) : ℤ := 641*(1+ell (state a n)+ell (state b n))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Q (a b : ℕ) (q₀ : V) : ℕ → V
  | 0 => q₀
  | n+1 => M (Q a b q₀ n) - cost a b n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem M_mono : Monotone M := by
  intro p q hp i
  have h0:=hp 0; have h1:=hp 1; have h2:=hp 2; have h3:=hp 3; have h4:=hp 4
  have h5:=hp 5; have h6:=hp 6; have h7:=hp 7; have h8:=hp 8; have h9:=hp 9
  fin_cases i <;> simp [M] <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
private theorem d6sync306 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem W_mono : Monotone W := by
  intro p q hp
  have h0:=hp 0; have h1:=hp 1; have h2:=hp 2; have h3:=hp 3; have h4:=hp 4
  have h5:=hp 5; have h6:=hp 6; have h7:=hp 7; have h8:=hp 8; have h9:=hp 9
  dsimp [W]
  linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
private theorem d6sync307 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ell_bound (i : Fin 9) : ell i ≤ 74 := by fin_cases i <;> decide
private theorem d6sync308 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem K_bound (a b n : ℕ) : K a b n ≤ W (fun _ => 641) := by
  have ha := ell_bound (state a n)
  have hb := ell_bound (state b n)
  simp only [K, W]
  omega
private theorem d6sync309 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem cone_preserved (q : V) (a b n : ℕ) (hq : (fun _ => 641) ≤ q) :
    (fun _ => 641) ≤ M q - cost a b n := by
  intro i
  have h0:=hq 0; have h1:=hq 1; have h2:=hq 2; have h3:=hq 3; have h4:=hq 4
  have h5:=hq 5; have h6:=hq 6; have h7:=hq 7; have h8:=hq 8; have h9:=hq 9
  fin_cases i <;> simp [M, cost, Pi.sub_apply] <;> (try split_ifs) <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
private theorem d6sync310 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem cone_tail (a b : ℕ) (q₀ : V) (N : ℕ)
    (hN : (fun _ => 641) ≤ Q a b q₀ N) :
    ∀ k, (fun _ => 641) ≤ Q a b q₀ (N+k) := by
  intro k
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    change (fun _ => 641) ≤ Q a b q₀ ((N+k)+1)
    rw [Q]
    exact cone_preserved (Q a b q₀ (N+k)) a b (N+k) ih
private theorem d6sync311 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
structure Cert (a b : ℕ) (q₀ : V) where
  N : ℕ
  t : Fin (N+1) → V
  first : t 0 = q₀
  step : ∀ n : Fin N, t n.succ = M (t n.castSucc) - cost a b n.val
  small : ∀ n : Fin (N+1), K a b n.val ≤ W (t n)
  last : (fun _ => 641) ≤ t (Fin.last N)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem cert_agrees (a b : ℕ) (q₀ : V) (c : Cert a b q₀) :
    ∀ n (hn : n ≤ c.N), Q a b q₀ n = c.t ⟨n, by omega⟩ := by
  intro n
  induction n with
  | zero => intro hn; exact c.first.symm
  | succ n ih =>
    intro hn
    have hh : n < c.N := by omega
    rw [Q, ih (by omega)]
    exact (c.step ⟨n,hh⟩).symm
private theorem d6sync312 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem certified_bound (a b : ℕ) (q₀ : V) (c : Cert a b q₀) :
    ∀ n, K a b n ≤ W (Q a b q₀ n) := by
  intro n
  by_cases hn : n ≤ c.N
  · rw [cert_agrees a b q₀ c n hn]
    exact c.small ⟨n,by omega⟩
  · have hc : (fun _ => 641) ≤ Q a b q₀ c.N := by
      rw [cert_agrees a b q₀ c c.N (by omega)]
      exact c.last
    have hh := cone_tail a b q₀ c.N hc (n-c.N)
    have he : c.N + (n-c.N) = n := by omega
    rw [he] at hh
    exact (K_bound a b n).trans (W_mono hh)
private theorem d6sync313 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_0 : Cert 0 0 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 38] where
  N := 48
  t := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 38], ![-603, 0, 0, 0, 0, 0, 0, 0, 0, 76], ![-1168, -603, 0, 0, 0, 0, 0, 0, 0, 152], ![-2260, -1168, -603, 0, 0, 0, 0, 0, 0, 304], ![-4368, -2260, -1168, -603, 0, 0, 0, 0, 0, 608], ![-8432, -4368, -2260, -1168, -603, 0, 0, 0, 0, 1216], ![-16256, -8432, -4368, -2260, -1168, -603, 0, 0, 0, 2432], ![-31296, -16256, -8432, -4368, -2260, -1168, -603, 0, 0, 4864], ![-60160, -31296, -16256, -8432, -4368, -2260, -1168, -603, 0, 9728], ![-115456, -60160, -31296, -16256, -8432, -4368, -2260, -1168, -603, 18174], ![-222466, -115456, -60160, -31296, -16256, -8432, -4368, -2260, -1168, 35745], ![-426758, -222466, -115456, -60160, -31296, -16256, -8432, -4368, -2260, 70322], ![-817771, -426758, -222466, -115456, -60160, -31296, -16256, -8432, -4368, 138384], ![-1565220, -817771, -426758, -222466, -115456, -60160, -31296, -16256, -8432, 272400], ![-2992056, -1565220, -817771, -426758, -222466, -115456, -60160, -31296, -16256, 536368], ![-5711712, -2992056, -1565220, -817771, -426758, -222466, -115456, -60160, -31296, 1056480], ![-10887056, -5711712, -2992056, -1565220, -817771, -426758, -222466, -115456, -60160, 2081664], ![-20717632, -10887056, -5711712, -2992056, -1565220, -817771, -426758, -222466, -115456, 4103168], ![-39353600, -20717632, -10887056, -5711712, -2992056, -1565220, -817771, -426758, -222466, 8089598], ![-74605314, -39353600, -20717632, -10887056, -5711712, -2992056, -1565220, -817771, -426758, 15956730], ![-141121030, -74605314, -39353600, -20717632, -10887056, -5711712, -2992056, -1565220, -817771, 31486702], ![-266285330, -141121030, -74605314, -39353600, -20717632, -10887056, -5711712, -2992056, -1565220, 62155633], ![-501083958, -266285330, -141121030, -74605314, -39353600, -20717632, -10887056, -5711712, -2992056, 122746046], ![-940012283, -501083958, -266285330, -141121030, -74605314, -39353600, -20717632, -10887056, -5711712, 242500036], ![-1757278520, -940012283, -501083958, -266285330, -141121030, -74605314, -39353600, -20717632, -10887056, 479288360], ![-3272057004, -1757278520, -940012283, -501083958, -266285330, -141121030, -74605314, -39353600, -20717632, 947689664], ![-6064825648, -3272057004, -1757278520, -940012283, -501083958, -266285330, -141121030, -74605314, -39353600, 1874661696], ![-11181961632, -6064825648, -3272057004, -1757278520, -940012283, -501083958, -266285330, -141121030, -74605314, 3709968510], ![-20489262850, -11181961632, -6064825648, -3272057004, -1757278520, -940012283, -501083958, -266285330, -141121030, 7345331706], ![-37268557190, -20489262850, -11181961632, -6064825648, -3272057004, -1757278520, -940012283, -501083958, -266285330, 14549542382], ![-67191782674, -37268557190, -20489262850, -11181961632, -6064825648, -3272057004, -1757278520, -940012283, -501083958, 28832799434], ![-119834022966, -67191782674, -37268557190, -20489262850, -11181961632, -6064825648, -3272057004, -1757278520, -940012283, 57164514910], ![-210835246498, -119834022966, -67191782674, -37268557190, -20489262850, -11181961632, -6064825648, -3272057004, -1757278520, 113389017537], ![-364505978086, -210835246498, -119834022966, -67191782674, -37268557190, -20489262850, -11181961632, -6064825648, -3272057004, 225020756554], ![-615622938635, -364505978086, -210835246498, -119834022966, -67191782674, -37268557190, -20489262850, -11181961632, -6064825648, 446769456104], ![-1006225120716, -615622938635, -364505978086, -210835246498, -119834022966, -67191782674, -37268557190, -20489262850, -11181961632, 887474086560], ![-1565680785328, -1006225120716, -615622938635, -364505978086, -210835246498, -119834022966, -67191782674, -37268557190, -20489262850, 1763766210206], ![-2243887485378, -1565680785328, -1006225120716, -615622938635, -364505978086, -210835246498, -119834022966, -67191782674, -37268557190, 3507043157562], ![-2724008760550, -2243887485378, -1565680785328, -1006225120716, -615622938635, -364505978086, -210835246498, -119834022966, -67191782674, 6976817757934], ![-1940974363538, -2724008760550, -2243887485378, -1565680785328, -1006225120716, -615622938635, -364505978086, -210835246498, -119834022966, 13886443733194], ![3094869030858, -1940974363538, -2724008760550, -2243887485378, -1565680785328, -1006225120716, -615622938635, -364505978086, -210835246498, 27653053443422], ![20076181794910, 3094869030858, -1940974363538, -2724008760550, -2243887485378, -1565680785328, -1006225120716, -615622938635, -364505978086, 55095271640346], ![67805417033242, 20076181794910, 3094869030858, -1940974363538, -2724008760550, -2243887485378, -1565680785328, -1006225120716, -615622938635, 109826037302606], ![190706105706830, 67805417033242, 20076181794910, 3094869030858, -1940974363538, -2724008760550, -2243887485378, -1565680785328, -1006225120716, 219036451666577], ![491238248716266, 190706105706830, 67805417033242, 20076181794910, 3094869030858, -1940974363538, -2724008760550, -2243887485378, -1565680785328, 437066678212438], ![1201512949099109, 491238248716266, 190706105706830, 67805417033242, 20076181794910, 3094869030858, -1940974363538, -2724008760550, -2243887485378, 872567675638266], ![2840092576409374, 1201512949099109, 491238248716266, 190706105706830, 67805417033242, 20076181794910, 3094869030858, -1940974363538, -2724008760550, 1742891463791154], ![6552752828457014, 2840092576409374, 1201512949099109, 491238248716266, 190706105706830, 67805417033242, 20076181794910, 3094869030858, -1940974363538, 3483058918821758], ![14848397120705182, 6552752828457014, 2840092576409374, 1201512949099109, 491238248716266, 190706105706830, 67805417033242, 20076181794910, 3094869030858, 6964176863279978]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_0 : ∀ n, K 0 0 n ≤ W (Q 0 0 ![0, 0, 0, 0, 0, 0, 0, 0, 0, 38] n) :=
  certified_bound _ _ _ cert_0
private theorem d6sync314 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_1 : Cert 0 1 ![38, 0, 0, 0, 0, 0, 0, 0, 0, 717] where
  N := 10
  t := ![![38, 0, 0, 0, 0, 0, 0, 0, 0, 717], ![114, 38, 0, 0, 0, 0, 0, 0, 0, 1434], ![945, 114, 38, 0, 0, 0, 0, 0, 0, 2868], ![3324, 945, 114, 38, 0, 0, 0, 0, 0, 5736], ![9516, 3324, 945, 114, 38, 0, 0, 0, 0, 11472], ![24768, 9516, 3324, 945, 114, 38, 0, 0, 0, 22944], ![61008, 24768, 9516, 3324, 945, 114, 38, 0, 0, 45888], ![144960, 61008, 24768, 9516, 3324, 945, 114, 38, 0, 91776], ![335808, 144960, 61008, 24768, 9516, 3324, 945, 114, 38, 182911], ![762751, 335808, 144960, 61008, 24768, 9516, 3324, 945, 114, 365219], ![1707772, 762751, 335808, 144960, 61008, 24768, 9516, 3324, 945, 730552]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_1 : ∀ n, K 0 1 n ≤ W (Q 0 1 ![38, 0, 0, 0, 0, 0, 0, 0, 0, 717] n) :=
  certified_bound _ _ _ cert_1
private theorem d6sync315 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_2 : Cert 0 1 ![173183, 86912, 43456, 21728, 10864, 5432, 2716, 1358, 679, 38] where
  N := 1
  t := ![![173183, 86912, 43456, 21728, 10864, 5432, 2716, 1358, 679, 38], ![345725, 173183, 86912, 43456, 21728, 10864, 5432, 2716, 1358, 755]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_2 : ∀ n, K 0 1 n ≤ W (Q 0 1 ![173183, 86912, 43456, 21728, 10864, 5432, 2716, 1358, 679, 38] n) :=
  certified_bound _ _ _ cert_2
private theorem d6sync316 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_3 : Cert 0 2 ![755, 38, 0, 0, 0, 0, 0, 0, 0, 2075] where
  N := 8
  t := ![![755, 38, 0, 0, 0, 0, 0, 0, 0, 2075], ![2227, 755, 38, 0, 0, 0, 0, 0, 0, 4150], ![6529, 2227, 755, 38, 0, 0, 0, 0, 0, 8300], ![17208, 6529, 2227, 755, 38, 0, 0, 0, 0, 16600], ![42716, 17208, 6529, 2227, 755, 38, 0, 0, 0, 33200], ![102032, 42716, 17208, 6529, 2227, 755, 38, 0, 0, 66400], ![237264, 102032, 42716, 17208, 6529, 2227, 755, 38, 0, 132800], ![540928, 237264, 102032, 42716, 17208, 6529, 2227, 755, 38, 264959], ![1214015, 540928, 237264, 102032, 42716, 17208, 6529, 2227, 755, 529956]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_3 : ∀ n, K 0 2 n ≤ W (Q 0 2 ![755, 38, 0, 0, 0, 0, 0, 0, 0, 2075] n) :=
  certified_bound _ _ _ cert_3
private theorem d6sync317 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_4 : Cert 0 2 ![172542, 86271, 43456, 21728, 10864, 5432, 2716, 1358, 679, 38] where
  N := 1
  t := ![![172542, 86271, 43456, 21728, 10864, 5432, 2716, 1358, 679, 38], ![344443, 172542, 86271, 43456, 21728, 10864, 5432, 2716, 1358, 755]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_4 : ∀ n, K 0 2 n ≤ W (Q 0 2 ![172542, 86271, 43456, 21728, 10864, 5432, 2716, 1358, 679, 38] n) :=
  certified_bound _ _ _ cert_4
private theorem d6sync318 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_5 : Cert 0 3 ![2868, 755, 38, 0, 0, 0, 0, 0, 0, 4791] where
  N := 7
  t := ![![2868, 755, 38, 0, 0, 0, 0, 0, 0, 4791], ![7811, 2868, 755, 38, 0, 0, 0, 0, 0, 9582], ![20413, 7811, 2868, 755, 38, 0, 0, 0, 0, 19164], ![50408, 20413, 7811, 2868, 755, 38, 0, 0, 0, 38328], ![119980, 50408, 20413, 7811, 2868, 755, 38, 0, 0, 76656], ![278288, 119980, 50408, 20413, 7811, 2868, 755, 38, 0, 153312], ![633232, 278288, 119980, 50408, 20413, 7811, 2868, 755, 38, 305983], ![1419135, 633232, 278288, 119980, 50408, 20413, 7811, 2868, 755, 612004]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_5 : ∀ n, K 0 3 n ≤ W (Q 0 3 ![2868, 755, 38, 0, 0, 0, 0, 0, 0, 4791] n) :=
  certified_bound _ _ _ cert_5
private theorem d6sync319 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_6 : Cert 0 3 ![171260, 85630, 42815, 21728, 10864, 5432, 2716, 1358, 679, 38] where
  N := 1
  t := ![![171260, 85630, 42815, 21728, 10864, 5432, 2716, 1358, 679, 38], ![341879, 171260, 85630, 42815, 21728, 10864, 5432, 2716, 1358, 755]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_6 : ∀ n, K 0 3 n ≤ W (Q 0 3 ![171260, 85630, 42815, 21728, 10864, 5432, 2716, 1358, 679, 38] n) :=
  certified_bound _ _ _ cert_6
private theorem d6sync320 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_7 : Cert 0 4 ![8452, 2868, 755, 38, 0, 0, 0, 0, 0, 10223] where
  N := 6
  t := ![![8452, 2868, 755, 38, 0, 0, 0, 0, 0, 10223], ![21695, 8452, 2868, 755, 38, 0, 0, 0, 0, 20446], ![53613, 21695, 8452, 2868, 755, 38, 0, 0, 0, 40892], ![127672, 53613, 21695, 8452, 2868, 755, 38, 0, 0, 81784], ![296236, 127672, 53613, 21695, 8452, 2868, 755, 38, 0, 163568], ![674256, 296236, 127672, 53613, 21695, 8452, 2868, 755, 38, 326495], ![1511439, 674256, 296236, 127672, 53613, 21695, 8452, 2868, 755, 653028]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_7 : ∀ n, K 0 4 n ≤ W (Q 0 4 ![8452, 2868, 755, 38, 0, 0, 0, 0, 0, 10223] n) :=
  certified_bound _ _ _ cert_7
private theorem d6sync321 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_8 : Cert 0 4 ![168696, 84348, 42174, 21087, 10864, 5432, 2716, 1358, 679, 38] where
  N := 1
  t := ![![168696, 84348, 42174, 21087, 10864, 5432, 2716, 1358, 679, 38], ![336751, 168696, 84348, 42174, 21087, 10864, 5432, 2716, 1358, 755]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_8 : ∀ n, K 0 4 n ≤ W (Q 0 4 ![168696, 84348, 42174, 21087, 10864, 5432, 2716, 1358, 679, 38] n) :=
  certified_bound _ _ _ cert_8
private theorem d6sync322 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_9 : Cert 0 5 ![22336, 8452, 2868, 755, 38, 0, 0, 0, 0, 21087] where
  N := 5
  t := ![![22336, 8452, 2868, 755, 38, 0, 0, 0, 0, 21087], ![54895, 22336, 8452, 2868, 755, 38, 0, 0, 0, 42174], ![130877, 54895, 22336, 8452, 2868, 755, 38, 0, 0, 84348], ![303928, 130877, 54895, 22336, 8452, 2868, 755, 38, 0, 168696], ![692204, 303928, 130877, 54895, 22336, 8452, 2868, 755, 38, 336751], ![1552463, 692204, 303928, 130877, 54895, 22336, 8452, 2868, 755, 673540]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_9 : ∀ n, K 0 5 n ≤ W (Q 0 5 ![22336, 8452, 2868, 755, 38, 0, 0, 0, 0, 21087] n) :=
  certified_bound _ _ _ cert_9
private theorem d6sync323 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_10 : Cert 0 5 ![163568, 81784, 40892, 20446, 10223, 5432, 2716, 1358, 679, 38] where
  N := 1
  t := ![![163568, 81784, 40892, 20446, 10223, 5432, 2716, 1358, 679, 38], ![326495, 163568, 81784, 40892, 20446, 10223, 5432, 2716, 1358, 755]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_10 : ∀ n, K 0 5 n ≤ W (Q 0 5 ![163568, 81784, 40892, 20446, 10223, 5432, 2716, 1358, 679, 38] n) :=
  certified_bound _ _ _ cert_10
private theorem d6sync324 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_11 : Cert 0 6 ![55536, 22336, 8452, 2868, 755, 38, 0, 0, 0, 42815] where
  N := 4
  t := ![![55536, 22336, 8452, 2868, 755, 38, 0, 0, 0, 42815], ![132159, 55536, 22336, 8452, 2868, 755, 38, 0, 0, 85630], ![307133, 132159, 55536, 22336, 8452, 2868, 755, 38, 0, 171260], ![699896, 307133, 132159, 55536, 22336, 8452, 2868, 755, 38, 341879], ![1570411, 699896, 307133, 132159, 55536, 22336, 8452, 2868, 755, 683796]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_11 : ∀ n, K 0 6 n ≤ W (Q 0 6 ![55536, 22336, 8452, 2868, 755, 38, 0, 0, 0, 42815] n) :=
  certified_bound _ _ _ cert_11
private theorem d6sync325 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_12 : Cert 0 6 ![153312, 76656, 38328, 19164, 9582, 4791, 2716, 1358, 679, 38] where
  N := 1
  t := ![![153312, 76656, 38328, 19164, 9582, 4791, 2716, 1358, 679, 38], ![305983, 153312, 76656, 38328, 19164, 9582, 4791, 2716, 1358, 755]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_12 : ∀ n, K 0 6 n ≤ W (Q 0 6 ![153312, 76656, 38328, 19164, 9582, 4791, 2716, 1358, 679, 38] n) :=
  certified_bound _ _ _ cert_12
private theorem d6sync326 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_13 : Cert 0 7 ![132800, 55536, 22336, 8452, 2868, 755, 38, 0, 0, 86271] where
  N := 3
  t := ![![132800, 55536, 22336, 8452, 2868, 755, 38, 0, 0, 86271], ![308415, 132800, 55536, 22336, 8452, 2868, 755, 38, 0, 172542], ![703101, 308415, 132800, 55536, 22336, 8452, 2868, 755, 38, 344443], ![1578103, 703101, 308415, 132800, 55536, 22336, 8452, 2868, 755, 688924]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_13 : ∀ n, K 0 7 n ≤ W (Q 0 7 ![132800, 55536, 22336, 8452, 2868, 755, 38, 0, 0, 86271] n) :=
  certified_bound _ _ _ cert_13
private theorem d6sync327 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_14 : Cert 0 7 ![132800, 66400, 33200, 16600, 8300, 4150, 2075, 1358, 679, 38] where
  N := 1
  t := ![![132800, 66400, 33200, 16600, 8300, 4150, 2075, 1358, 679, 38], ![264959, 132800, 66400, 33200, 16600, 8300, 4150, 2075, 1358, 755]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_14 : ∀ n, K 0 7 n ≤ W (Q 0 7 ![132800, 66400, 33200, 16600, 8300, 4150, 2075, 1358, 679, 38] n) :=
  certified_bound _ _ _ cert_14
private theorem d6sync328 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_15 : Cert 0 8 ![91776, 45888, 22944, 11472, 5736, 2868, 1434, 717, 679, 38] where
  N := 2
  t := ![![91776, 45888, 22944, 11472, 5736, 2868, 1434, 717, 679, 38], ![182911, 91776, 45888, 22944, 11472, 5736, 2868, 1434, 717, 114], ![365219, 182911, 91776, 45888, 22944, 11472, 5736, 2868, 1434, 945]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_15 : ∀ n, K 0 8 n ≤ W (Q 0 8 ![91776, 45888, 22944, 11472, 5736, 2868, 1434, 717, 679, 38] n) :=
  certified_bound _ _ _ cert_15
private theorem d6sync329 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_16 : Cert 0 8 ![309056, 132800, 55536, 22336, 8452, 2868, 755, 38, 0, 173183] where
  N := 2
  t := ![![309056, 132800, 55536, 22336, 8452, 2868, 755, 38, 0, 173183], ![704383, 309056, 132800, 55536, 22336, 8452, 2868, 755, 38, 345725], ![1581308, 704383, 309056, 132800, 55536, 22336, 8452, 2868, 755, 691488]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_16 : ∀ n, K 0 8 n ≤ W (Q 0 8 ![309056, 132800, 55536, 22336, 8452, 2868, 755, 38, 0, 173183] n) :=
  certified_bound _ _ _ cert_16
private theorem d6sync330 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_17 : Cert 8 8 ![4864, 2432, 1216, 608, 304, 152, 76, 38, 0, 679] where
  N := 6
  t := ![![4864, 2432, 1216, 608, 304, 152, 76, 38, 0, 679], ![9728, 4864, 2432, 1216, 608, 304, 152, 76, 38, 76], ![18853, 9728, 4864, 2432, 1216, 608, 304, 152, 76, 190], ![37782, 18853, 9728, 4864, 2432, 1216, 608, 304, 152, 456], ![75754, 37782, 18853, 9728, 4864, 2432, 1216, 608, 304, 1064], ![151964, 75754, 37782, 18853, 9728, 4864, 2432, 1216, 608, 2432], ![304992, 151964, 75754, 37782, 18853, 9728, 4864, 2432, 1216, 5472]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_17 : ∀ n, K 8 8 n ≤ W (Q 8 8 ![4864, 2432, 1216, 608, 304, 152, 76, 38, 0, 679] n) :=
  certified_bound _ _ _ cert_17
private theorem d6sync331 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cert_18 : Cert 8 8 ![4864, 2432, 1216, 608, 304, 152, 76, 38, 679, 0] where
  N := 40
  t := ![![4864, 2432, 1216, 608, 304, 152, 76, 38, 679, 0], ![9728, 4864, 2432, 1216, 608, 304, 152, 76, 38, -603], ![18174, 9728, 4864, 2432, 1216, 608, 304, 152, 76, -1168], ![35745, 18174, 9728, 4864, 2432, 1216, 608, 304, 152, -2260], ![70322, 35745, 18174, 9728, 4864, 2432, 1216, 608, 304, -4368], ![138384, 70322, 35745, 18174, 9728, 4864, 2432, 1216, 608, -8432], ![272400, 138384, 70322, 35745, 18174, 9728, 4864, 2432, 1216, -16256], ![536368, 272400, 138384, 70322, 35745, 18174, 9728, 4864, 2432, -31296], ![1056480, 536368, 272400, 138384, 70322, 35745, 18174, 9728, 4864, -60160], ![2081664, 1056480, 536368, 272400, 138384, 70322, 35745, 18174, 9728, -115456], ![4103168, 2081664, 1056480, 536368, 272400, 138384, 70322, 35745, 18174, -222466], ![8089598, 4103168, 2081664, 1056480, 536368, 272400, 138384, 70322, 35745, -426758], ![15956730, 8089598, 4103168, 2081664, 1056480, 536368, 272400, 138384, 70322, -817771], ![31486702, 15956730, 8089598, 4103168, 2081664, 1056480, 536368, 272400, 138384, -1565220], ![62155633, 31486702, 15956730, 8089598, 4103168, 2081664, 1056480, 536368, 272400, -2992056], ![122746046, 62155633, 31486702, 15956730, 8089598, 4103168, 2081664, 1056480, 536368, -5711712], ![242500036, 122746046, 62155633, 31486702, 15956730, 8089598, 4103168, 2081664, 1056480, -10887056], ![479288360, 242500036, 122746046, 62155633, 31486702, 15956730, 8089598, 4103168, 2081664, -20717632], ![947689664, 479288360, 242500036, 122746046, 62155633, 31486702, 15956730, 8089598, 4103168, -39353600], ![1874661696, 947689664, 479288360, 242500036, 122746046, 62155633, 31486702, 15956730, 8089598, -74605314], ![3709968510, 1874661696, 947689664, 479288360, 242500036, 122746046, 62155633, 31486702, 15956730, -141121030], ![7345331706, 3709968510, 1874661696, 947689664, 479288360, 242500036, 122746046, 62155633, 31486702, -266285330], ![14549542382, 7345331706, 3709968510, 1874661696, 947689664, 479288360, 242500036, 122746046, 62155633, -501083958], ![28832799434, 14549542382, 7345331706, 3709968510, 1874661696, 947689664, 479288360, 242500036, 122746046, -940012283], ![57164514910, 28832799434, 14549542382, 7345331706, 3709968510, 1874661696, 947689664, 479288360, 242500036, -1757278520], ![113389017537, 57164514910, 28832799434, 14549542382, 7345331706, 3709968510, 1874661696, 947689664, 479288360, -3272057004], ![225020756554, 113389017537, 57164514910, 28832799434, 14549542382, 7345331706, 3709968510, 1874661696, 947689664, -6064825648], ![446769456104, 225020756554, 113389017537, 57164514910, 28832799434, 14549542382, 7345331706, 3709968510, 1874661696, -11181961632], ![887474086560, 446769456104, 225020756554, 113389017537, 57164514910, 28832799434, 14549542382, 7345331706, 3709968510, -20489262850], ![1763766210206, 887474086560, 446769456104, 225020756554, 113389017537, 57164514910, 28832799434, 14549542382, 7345331706, -37268557190], ![3507043157562, 1763766210206, 887474086560, 446769456104, 225020756554, 113389017537, 57164514910, 28832799434, 14549542382, -67191782674], ![6976817757934, 3507043157562, 1763766210206, 887474086560, 446769456104, 225020756554, 113389017537, 57164514910, 28832799434, -119834022966], ![13886443733194, 6976817757934, 3507043157562, 1763766210206, 887474086560, 446769456104, 225020756554, 113389017537, 57164514910, -210835246498], ![27653053443422, 13886443733194, 6976817757934, 3507043157562, 1763766210206, 887474086560, 446769456104, 225020756554, 113389017537, -364505978086], ![55095271640346, 27653053443422, 13886443733194, 6976817757934, 3507043157562, 1763766210206, 887474086560, 446769456104, 225020756554, -615622938635], ![109826037302606, 55095271640346, 27653053443422, 13886443733194, 6976817757934, 3507043157562, 1763766210206, 887474086560, 446769456104, -1006225120716], ![219036451666577, 109826037302606, 55095271640346, 27653053443422, 13886443733194, 6976817757934, 3507043157562, 1763766210206, 887474086560, -1565680785328], ![437066678212438, 219036451666577, 109826037302606, 55095271640346, 27653053443422, 13886443733194, 6976817757934, 3507043157562, 1763766210206, -2243887485378], ![872567675638266, 437066678212438, 219036451666577, 109826037302606, 55095271640346, 27653053443422, 13886443733194, 6976817757934, 3507043157562, -2724008760550], ![1742891463791154, 872567675638266, 437066678212438, 219036451666577, 109826037302606, 55095271640346, 27653053443422, 13886443733194, 6976817757934, -1940974363538], ![3483058918821758, 1742891463791154, 872567675638266, 437066678212438, 219036451666577, 109826037302606, 55095271640346, 27653053443422, 13886443733194, 3094869030858]]
  first := by decide +kernel
  step := by decide +kernel
  small := by decide +kernel
  last := by intro i; fin_cases i <;> decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bound_18 : ∀ n, K 8 8 n ≤ W (Q 8 8 ![4864, 2432, 1216, 608, 304, 152, 76, 38, 679, 0] n) :=
  certified_bound _ _ _ cert_18
private theorem d6sync332 : True := True.intro
end

end D6.RichBounds


namespace D6.RichParikh10
open List D6.RichMarkedCode D6.RichImageEdges D6.RichSourceData
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev V := Fin 10 → ℤ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def counts (w : List (Fin 10)) : V := fun i => (w.count i : ℤ)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def unit (a : Fin 10) : V := fun i => if a=i then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def M (q : V) : V :=
  ![q 0+q 1+q 2+q 3+q 4+q 5+q 6+q 7+q 8+q 9,
    q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8+2*q 9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def power : ℕ → V → V
  | 0,v => v
  | n+1,v => M (power n v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_nonneg (w : List (Fin 10)) : (0 : V) ≤ counts w := by
  intro i
  change (0 : ℤ)≤(w.count i : ℤ)
  exact_mod_cast Nat.zero_le (w.count i)
private theorem d6sync333 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_append (u v : List (Fin 10)) : counts (u++v)=counts u+counts v := by
  funext i
  simp [counts]
private theorem d6sync334 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_cons (a : Fin 10) (v : List (Fin 10)) : counts (a::v)=unit a+counts v := by
  funext i
  by_cases h : a=i
  · subst i; simp [counts,unit,List.count_cons,add_comm]
  · have h' : i≠a := Ne.symm h
    simp [counts,unit,List.count_cons,h,h',add_comm]
private theorem d6sync335 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_nil : counts ([] : List (Fin 10))=0 := by funext i; simp [counts]
private theorem d6sync336 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_singleton (a : Fin 10) : counts [a]=unit a := by rw [counts_cons,counts_nil,add_zero]
private theorem d6sync337 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem M_add (u v : V) : M (u+v)=M u+M v := by
  funext i; fin_cases i <;> simp [M,Pi.add_apply] <;> ring
private theorem d6sync338 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem M_sub (u v : V) : M (u-v)=M u-M v := by
  funext i; fin_cases i <;> simp [M,Pi.sub_apply] <;> ring
private theorem d6sync339 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem M_mono : Monotone M := by
  intro u v huv i
  have h0:=huv 0; have h1:=huv 1; have h2:=huv 2; have h3:=huv 3; have h4:=huv 4
  have h5:=huv 5; have h6:=huv 6; have h7:=huv 7; have h8:=huv 8; have h9:=huv 9
  fin_cases i <;> simp [M] <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
private theorem d6sync340 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem power_mono (n : ℕ) : Monotone (power n) := by
  induction n with
  | zero => exact monotone_id
  | succ n ih => exact M_mono.comp ih
private theorem d6sync341 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_block : ∀ a : Fin 10, counts (r10 a++[0])=M (unit a) := by decide +kernel
private theorem d6sync342 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_sigma (v : List (Fin 10)) : counts (sigma 0 r10 v)=M (counts v) := by
  induction v with
  | nil => funext i; fin_cases i <;> simp [sigma,counts,M]
  | cons a v ih =>
    have he : sigma 0 r10 (a::v)=(r10 a++[0])++sigma 0 r10 v := by simp [sigma]
    rw [he,counts_append,counts_block,ih,counts_cons,M_add]
private theorem d6sync343 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_code (v : List (Fin 10)) : counts (code 0 r10 v)=M (counts v)+unit 0 := by
  rw [code_tail,counts_cons]
  change unit 0+counts (sigma 0 r10 v)=M (counts v)+unit 0
  rw [counts_sigma,add_comm]
private theorem d6sync344 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_prefix {u v : List (Fin 10)} (h : u <+: v) : counts u≤counts v := by
  obtain ⟨R,rfl⟩ := h
  rw [counts_append]
  intro i
  have hh := counts_nonneg R i
  simp only [Pi.add_apply,Pi.zero_apply] at hh ⊢
  omega
private theorem d6sync345 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem unit_mem {a : Fin 10} {v : List (Fin 10)} (h : a ∈ v) : unit a≤counts v := by
  obtain ⟨P,Q,h⟩ := List.mem_iff_append.mp h
  rw [h,counts_append,counts_cons]
  intro i
  have hp := counts_nonneg P i
  have hq := counts_nonneg Q i
  simp only [Pi.add_apply,Pi.zero_apply] at *
  omega
private theorem d6sync346 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem code_middle (U V : List (Fin 10)) (a : Fin 10) :
    code 0 r10 (U++a::V)=code 0 r10 U++r10 a++code 0 r10 V := by
  rw [code_tail,code_tail,code_tail]
  change 0::sigma 0 r10 (U++a::V)=(0::sigma 0 r10 U)++r10 a++(0::sigma 0 r10 V)
  rw [D6.RichImageEdges.sigma_append,D6.RichImageEdges.sigma_cons]
  simp [List.append_assoc]
private theorem d6sync347 : True := True.intro
end

end D6.RichParikh10

namespace D6.RichFrames
open List D6.RichMarkedCode D6.RichImageEdges D6.RichLanguage D6.RichSourceData
open D6.RichGraphs D6.RichGraphModel D6.RichGraphBridge D6.RichReturnTransport
open D6.RichHighGap D6.RichParikh10 D6.RichParsing


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Frame (t n : ℕ) (C : List (Fin 10)) : Prop :=
  ∃ a b : Fin 10, t≤a.val ∧ Edge L10 C a b ∧ P n <+: C ∧
    ∃ U : List (Fin 10), ∃ d : Fin 10, t≤d.val ∧ C=U++d::P n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def g (a : Fin 10) : Fin 10 := if a=9 then 9 else a+1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem last_body : ∀ a : Fin 10,
    (if a=9 then [9] else [])++[g a]=r10 a := by decide +kernel
private theorem d6sync348 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem endpoint_g : ∀ a : Fin 10, D6.RichGraphs.endpoint false a=some (g a) := by decide +kernel
private theorem d6sync349 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem child_code (v : List (Fin 10)) : child v false false=code 0 r10 v := by
  rw [code_tail]
  simp [child,affix,D6.RichImageEdges.sigma]
private theorem d6sync350 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem frame_step (t n : ℕ) (ht : t≤8) (C : List (Fin 10))
    (hF : Frame (t+1) (n+1) C) :
    ∃ D : List (Fin 10), Frame t n D ∧
      counts C-counts (P (n+1))=M (counts D-counts (P n)) := by
  obtain ⟨a,b,ha,hE,hpre,U,d,hd,hT⟩ := hF
  have hCL : C ∈ L10 := by
    apply lang_factorial 0 r10 _ hE
    exact ⟨[a],[b],by simp [Edge]⟩
  have hsuf : P (n+1) <:+ C := ⟨U++[d],by simpa [List.append_assoc] using hT.symm⟩
  have hzpre : [0] <+: C := by
    apply List.IsPrefix.trans _ hpre
    refine ⟨sigma 0 r10 (P n),?_⟩
    rw [P,code_tail]
    rfl
  have hzsuf : [0] <:+ C := by
    apply List.IsSuffix.trans _ hsuf
    exact ⟨(P n).flatMap (fun j => (0 : Fin 10)::r10 j),rfl⟩
  obtain ⟨D,hDL,hCD⟩ := framed_parent C hCL hzpre hzsuf
  have hpD : P n <+: D := (code_prefix_iff 0 r10 r10_nozero r10_inj _ _).mp
    (by simpa only [P,hCD] using hpre)
  have hsD : P n <:+ D := (code_suffix_iff 0 r10 r10_nozero r10_inj r10_pal _ _).mp
    (by simpa only [P,hCD] using hsuf)
  have hlongC : (P (n+1)).length<C.length := by
    rw [hT]
    simp only [List.length_append,List.length_cons]
    omega
  have hlongD : (P n).length<D.length := by
    by_contra h
    have he : P n=D := hpD.eq_of_length (by have := hpD.length_le; omega)
    rw [hCD,←he] at hlongC
    change (code 0 r10 (P n)).length<(code 0 r10 (P n)).length at hlongC
    omega
  have hChild : Edge L10 (child D false false) a b := by rw [child_code,←hCD]; exact hE
  obtain ⟨a0,b0,hDedge,ha0,hb0⟩ := (child_edge D false false a b).mp hChild
  let tt : Fin 9 := ⟨t,by omega⟩
  have hta : t≤a0.val := endpoint_bound tt a0 a ha0 ha
  obtain ⟨R,hR⟩ := hsD
  have hRn : R≠[] := by
    intro he
    subst R
    simp only [List.nil_append] at hR
    rw [←hR] at hlongD
    omega
  obtain ⟨V,c,hRc⟩ := D6.RichImageEdges.exists_concat hRn
  have hDshape : D=V++c::P n := by rw [←hR,hRc]; simp [List.append_assoc]
  let Z : List (Fin 10) := if c=9 then [9] else []
  have hCanon : C=(code 0 r10 V++Z)++g c::P (n+1) := by
    rw [hCD,hDshape,code_middle,←last_body c]
    simp only [P,Z,List.append_assoc,List.singleton_append]
  have hds : d::P (n+1) <:+ C := ⟨U,hT.symm⟩
  have hgs : g c::P (n+1) <:+ C := ⟨code 0 r10 V++Z,hCanon.symm⟩
  have hdg : d=g c := suffix_same_len hds hgs
  have htc : t≤c.val := endpoint_bound tt c d (by rw [hdg]; exact endpoint_g c) hd
  refine ⟨D,⟨a0,b0,hta,hDedge,hpD,V,c,htc,hDshape⟩,?_⟩
  rw [hCD,P,counts_code,counts_code,M_sub]
  abel
private theorem d6sync351 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem frame_iter (n t : ℕ) (ht : t+n≤9) (C : List (Fin 10))
    (hF : Frame (t+n) n C) :
    ∃ D : List (Fin 10), Frame t 0 D ∧ counts C-counts (P n)=power n (counts D) := by
  induction n generalizing t C with
  | zero =>
    refine ⟨C,by simpa using hF,?_⟩
    simp [P,counts_nil,power]
  | succ n ih =>
    have hf : Frame ((t+n)+1) (n+1) C := by simpa only [Nat.add_assoc] using hF
    obtain ⟨D,hD,hR⟩ := frame_step (t+n) n (by omega) C hf
    obtain ⟨E,hE,hRE⟩ := ih t (by omega) D hD
    refine ⟨E,hE,?_⟩
    rw [hR,hRE]
    rfl
private theorem d6sync352 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem first_selected (t : ℕ) (C : List (Fin 10))
    (h : ∃ d ∈ C, t≤d.val) :
    ∃ V : List (Fin 10), ∃ b : Fin 10, ∃ R : List (Fin 10),
      C=V++b::R ∧ t≤b.val ∧ ∀ x ∈ V, x.val<t := by
  induction C with
  | nil => obtain ⟨d,hd,htd⟩ := h; simp at hd
  | cons a C ih =>
    by_cases ha : t≤a.val
    · exact ⟨[],a,C,rfl,ha,by simp⟩
    · have hc : ∃ d ∈ C, t≤d.val := by
        obtain ⟨d,hd,htd⟩ := h
        rcases List.mem_cons.mp hd with he | he
        · subst d; contradiction
        · exact ⟨d,he,htd⟩
      obtain ⟨V,b,R,he,hb,hV⟩ := ih hc
      refine ⟨a::V,b,R,by simp [he],hb,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with he | hx
      · subst x; omega
      · exact hV x hx
private theorem d6sync353 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem graph_P (n : ℕ) (hn : n≤8) : HasGraph (P n) (D6.RichGraphModel.star ⟨n,by omega⟩) := by
  induction n with
  | zero => exact graph_seed_empty
  | succ n ih =>
    let c : Fin 8 := ⟨n,by omega⟩
    have hh := graph_child (ih (by omega)) false false
    change HasGraph (child (P n) false false) (transfer (D6.RichGraphModel.star c.castSucc) false false) at hh
    rw [star_main c,child_code] at hh
    exact hh
private theorem d6sync354 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem high_star : ∀ (c : Fin 8) (a b : Fin 10),
    (a,b) ∈ D6.RichGraphModel.star c.castSucc → c.val<a.val → c.val<b.val → a=9 ∧ b=9 := by
  decide +kernel
private theorem d6sync355 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem side_numeric : ∀ (c : Fin 8) (b : Fin 10), 8-c.val≤b.val →
    power 9 (unit 0)≤power (c.val+1) (counts (P (8-c.val))+unit b) := by
  change ∀ (c : Fin 8) (b : Fin 10), 8-c.val≤b.val → ∀ i : Fin 10,
    power 9 (unit 0) i≤power (c.val+1) (counts (P (8-c.val))+unit b) i
  decide +kernel
private theorem d6sync356 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem main_numeric : ∀ a : Fin 10,
    power 8 (unit 0)≤power 8 (unit a) ∨ power 8 (unit 1)≤power 8 (unit a) := by
  change ∀ a : Fin 10, (∀ i : Fin 10, power 8 (unit 0) i≤power 8 (unit a) i) ∨
    (∀ i : Fin 10, power 8 (unit 1) i≤power 8 (unit a) i)
  decide +kernel
private theorem d6sync357 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem frame_min (c : Fin 8) (C : List (Fin 10)) (hF : Frame 9 (c.val+1) C) :
    power (c.val+1) (unit 9)≤counts C-counts (P (c.val+1)) ∨
      power 9 (unit 0)≤counts C-counts (P (c.val+1)) := by
  let t : ℕ := 8-c.val
  have ht : t≤8 := by dsimp [t]; omega
  have he : t+(c.val+1)=9 := by dsimp [t]; omega
  obtain ⟨D,hD,hR⟩ := frame_iter (c.val+1) t (by omega) C (by simpa only [he] using hF)
  obtain ⟨a,bOut,ha,hEdge,hpre,U,d,hd,hT⟩ := hD
  have hSelected : ∃ b ∈ D, t≤b.val := ⟨d,by rw [hT]; simp,hd⟩
  obtain ⟨V,b,R,hShape,hb,hV⟩ := first_selected t D hSelected
  have hGap : Edge L10 V a b := by
    apply lang_factorial 0 r10 _ hEdge
    refine ⟨[],R++[bOut],?_⟩
    rw [hShape]
    simp [Edge,List.append_assoc]
  obtain ⟨k,hkt,hPk⟩ := high_gap t (by dsimp [t]; omega) V a b hGap ha hb hV
  have hprefix : P k++[b] <+: D := ⟨R,by rw [←hPk,hShape]; simp [List.append_assoc]⟩
  have hvec : counts (P k)+unit b≤counts D := by
    have hh := counts_prefix hprefix
    simpa only [counts_append,counts_singleton] using hh
  by_cases hlt : k<t
  · have hg := graph_P k (by dsimp [t] at hlt; omega)
    have hm : (a,b) ∈ D6.RichGraphModel.star (⟨k,by omega⟩ : Fin 9) := (hg a b).mp (hPk ▸ hGap)
    have he9 := high_star (⟨k,by dsimp [t] at hlt; omega⟩ : Fin 8) a b hm (by change k<a.val; omega) (by change k<b.val; omega)
    have hmb : b ∈ D := by rw [hShape]; simp
    have hUb := unit_mem hmb
    rw [he9.2] at hUb
    exact Or.inl (by rw [hR]; exact power_mono _ hUb)
  · have hke : k=t := by omega
    have hnum := side_numeric c b hb
    have hm := power_mono (c.val+1) hvec
    rw [hke] at hm
    exact Or.inr (by rw [hR]; exact hnum.trans hm)
private theorem d6sync358 : True := True.intro
end

end D6.RichFrames


namespace D6.RichSeedFamilies
open List D6.RichMarkedCode D6.RichImageEdges D6.RichLanguage D6.RichSourceData
open D6.RichGraphs D6.RichGraphModel D6.RichGraphBridge D6.RichReturnTransport
open D6.RichHighGap D6.RichParikh10 D6.RichFrames D6.RichParsing

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem unflagged_return (p C : List (Fin 10)) (hCL : C ∈ L10)
    (hpre : code 0 r10 p <+: C) (hsuf : code 0 r10 p <:+ C)
    (hlen : (code 0 r10 p).length<C.length) :
    ∃ D : List (Fin 10), D ∈ L10 ∧ p <+: D ∧ p <:+ D ∧ p.length<D.length ∧
      counts C-counts (code 0 r10 p)=M (counts D-counts p) := by
  have hzpre : [0] <+: C := by
    apply List.IsPrefix.trans _ hpre
    refine ⟨sigma 0 r10 p,?_⟩
    rw [code_tail]
    rfl
  have hzsuf : [0] <:+ C := by
    apply List.IsSuffix.trans _ hsuf
    exact ⟨p.flatMap (fun a => (0 : Fin 10)::r10 a),rfl⟩
  obtain ⟨D,hDL,hCD⟩ := framed_parent C hCL hzpre hzsuf
  have hpD : p <+: D := (code_prefix_iff 0 r10 r10_nozero r10_inj _ _).mp (hCD ▸ hpre)
  have hsD : p <:+ D := (code_suffix_iff 0 r10 r10_nozero r10_inj r10_pal _ _).mp (hCD ▸ hsuf)
  have hlong : p.length<D.length := by
    by_contra h
    have he : p=D := hpD.eq_of_length (by have := hpD.length_le; omega)
    rw [hCD,←he] at hlen
    omega
  refine ⟨D,hDL,hpD,hsD,hlong,?_⟩
  rw [hCD,counts_code,counts_code,M_sub]
  abel
private theorem d6sync359 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem prefix_return_power (n : ℕ) (C : List (Fin 10)) (hCL : C ∈ L10)
    (hpre : P n <+: C) (hsuf : P n <:+ C) (hlen : (P n).length<C.length) :
    ∃ D : List (Fin 10), D ∈ L10 ∧ D≠[] ∧ counts C-counts (P n)=power n (counts D) := by
  induction n generalizing C with
  | zero =>
    refine ⟨C,hCL,?_,?_⟩
    · intro he; subst C; simp [P] at hlen
    · simp [P,counts_nil,power]
  | succ n ih =>
    obtain ⟨D,hDL,hpD,hsD,hlenD,hR⟩ := unflagged_return (P n) C hCL hpre hsuf hlen
    obtain ⟨E,hEL,hEn,hRE⟩ := ih D hDL hpD hsD hlenD
    refine ⟨E,hEL,hEn,?_⟩
    rw [D6.RichHighGap.P,hR,hRE]
    rfl
private theorem d6sync360 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem main_lower (C : List (Fin 10)) (hCL : C ∈ L10)
    (hpre : P 8 <+: C) (hsuf : P 8 <:+ C) (hlen : (P 8).length<C.length) :
    power 8 (unit 0)≤counts C-counts (P 8) ∨
      power 8 (unit 1)≤counts C-counts (P 8) := by
  obtain ⟨D,hDL,hDn,hR⟩ := prefix_return_power 8 C hCL hpre hsuf hlen
  cases D with
  | nil => contradiction
  | cons a D =>
    have hm : unit a≤counts (a::D) := unit_mem (by simp)
    have hp := power_mono 8 hm
    rw [←hR] at hp
    rcases main_numeric a with h | h
    · exact Or.inl (h.trans hp)
    · exact Or.inr (h.trans hp)
private theorem d6sync361 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem side_lower (c : Fin 8) (C : List (Fin 10)) (hCL : C ∈ L10)
    (hpre : 9::P (c.val+1) <+: C) (hsuf : 9::P (c.val+1) <:+ C)
    (hlen : (9::P (c.val+1)).length<C.length) :
    power (c.val+1) (unit 9)≤counts C-counts (9::P (c.val+1)) ∨
      power 9 (unit 0)≤counts C-counts (9::P (c.val+1)) := by
  obtain ⟨R,hR⟩ := hpre
  let C0 := P (c.val+1)++R
  have hC0 : C=9::C0 := by simpa only [List.cons_append] using hR.symm
  have hlen0 : (9::P (c.val+1)).length≤C0.length := by
    rw [hC0] at hlen
    simp only [List.length_cons] at hlen ⊢
    omega
  have hs0 : 9::P (c.val+1) <:+ C0 :=
    List.suffix_of_suffix_length_le hsuf (by rw [hC0]; exact List.suffix_cons 9 C0) hlen0
  obtain ⟨U,hU⟩ := hs0
  obtain ⟨a,b,hab⟩ := source10_biextendible C hCL
  have hEdge : Edge L10 C0 9 b := by
    apply lang_factorial 0 r10 _ hab
    refine ⟨[a],[],?_⟩
    rw [hC0]
    simp [Edge]
  have hF : Frame 9 (c.val+1) C0 :=
    ⟨9,b,by decide,hEdge,List.prefix_append _ _,U,9,by decide,hU.symm⟩
  have hh := frame_min c C0 hF
  have hvec : counts C-counts (9::P (c.val+1))=counts C0-counts (P (c.val+1)) := by
    rw [hC0,counts_cons,counts_cons]
    abel
  simpa only [hvec] using hh
private theorem d6sync362 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_reverse (v : List (Fin 10)) : counts v.reverse=counts v := by funext i; simp [counts]
private theorem d6sync363 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem side_right_lower (c : Fin 8) (C : List (Fin 10)) (hCL : C ∈ L10)
    (hpre : P (c.val+1)++[9] <+: C) (hsuf : P (c.val+1)++[9] <:+ C)
    (hlen : (P (c.val+1)++[9]).length<C.length) :
    power (c.val+1) (unit 9)≤counts C-counts (P (c.val+1)++[9]) ∨
      power 9 (unit 0)≤counts C-counts (P (c.val+1)++[9]) := by
  have hhp : 9::P (c.val+1) <+: C.reverse := by simpa [P_pal] using hsuf.reverse
  have hhs : 9::P (c.val+1) <:+ C.reverse := by simpa [P_pal] using hpre.reverse
  have hh := side_lower c C.reverse (lang_reversal 0 r10 source10_left r10_pal C hCL)
    hhp hhs (by simpa using hlen)
  have he : counts (9::P (c.val+1))=counts (P (c.val+1)++[9]) := by
    rw [counts_cons,counts_append,counts_singleton,add_comm]
  simpa only [counts_reverse,he] using hh
private theorem d6sync364 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem last_lower (C : List (Fin 10)) (hpre : [9] <+: C) (hsuf : [9] <:+ C)
    (hlen : 1<C.length) : unit 9≤counts C-counts [9] := by
  obtain ⟨R,hR⟩ := hpre
  have hRp : 1≤R.length := by
    have hh := congrArg List.length hR
    simp only [List.length_append,List.length_singleton] at hh
    omega
  have hsR : [9] <:+ R :=
    List.suffix_of_suffix_length_le hsuf ⟨[9],hR⟩ hRp
  have hm : (9 : Fin 10) ∈ R := hsR.subset (by simp)
  have hh := unit_mem hm
  rw [←hR,counts_append]
  simpa only [add_sub_cancel_left] using hh
private theorem d6sync365 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def seed : Fin 18 → List (Fin 10) := ![[9], 9::P 1, 9::P 2, 9::P 3, 9::P 4, 9::P 5, 9::P 6, 9::P 7, 9::P 8, P 1++[9], P 2++[9], P 3++[9], P 4++[9], P 5++[9], P 6++[9], P 7++[9], P 8++[9], P 8]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def aSeed : Fin 18 → Fin 9 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 8]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def bSeed : Fin 18 → Fin 9 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 0, 0, 0, 0, 0, 0, 0, 0, 8]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def kSeed : Fin 18 → Fin 4 := ![3, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 0]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def st (a : Fin 9) (n : ℕ) : Fin 9 := ⟨(a.val+n)%9,Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem st_zero (a : Fin 9) : st a 0=a := by
  apply Fin.ext
  simp [st,Nat.mod_eq_of_lt a.isLt]
private theorem d6sync366 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem st_succ (a : Fin 9) (n : ℕ) : st a (n+1)=st a n+1 := by
  apply Fin.ext
  change (a.val+(n+1))%9=((a.val+n)%9+1)%9
  omega
private theorem d6sync367 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def chain (s : Fin 18) : ℕ → List (Fin 10)
  | 0 => seed s
  | n+1 => child (chain s n) (decide (st (aSeed s) n=8)) (decide (st (bSeed s) n=8))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem child_left (c : ℕ) : child (P c) true false=9::P (c+1) := by
  rw [P,code_tail]
  simp [child,affix,D6.RichImageEdges.sigma]
private theorem d6sync368 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem child_right (c : ℕ) : child (P c) false true=P (c+1)++[9] := by
  rw [P,code_tail]
  simp [child,affix,D6.RichImageEdges.sigma]
private theorem d6sync369 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem left_graph (c : Fin 8) : HasGraph (9::P (c.val+1)) (corner 0 c.succ 1) := by
  have hh := graph_child (graph_P c.val (by omega)) true false
  change HasGraph (child (P c.val) true false) (transfer (D6.RichGraphModel.star c.castSucc) true false) at hh
  rw [star_left c,child_left] at hh
  exact hh
private theorem d6sync370 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem right_graph (c : Fin 8) : HasGraph (P (c.val+1)++[9]) (corner c.succ 0 2) := by
  have hh := graph_child (graph_P c.val (by omega)) false true
  change HasGraph (child (P c.val) false true) (transfer (D6.RichGraphModel.star c.castSucc) false true) at hh
  rw [star_right c,child_right] at hh
  exact hh
private theorem d6sync371 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem seed_graph (s : Fin 18) : HasGraph (seed s) (corner (aSeed s) (bSeed s) (kSeed s)) := by
  fin_cases s
  · exact graph_seed_last
  · exact left_graph 0
  · exact left_graph 1
  · exact left_graph 2
  · exact left_graph 3
  · exact left_graph 4
  · exact left_graph 5
  · exact left_graph 6
  · exact left_graph 7
  · exact right_graph 0
  · exact right_graph 1
  · exact right_graph 2
  · exact right_graph 3
  · exact right_graph 4
  · exact right_graph 5
  · exact right_graph 6
  · exact right_graph 7
  · change HasGraph (P 8) (corner 8 8 0)
    have hh : HasGraph (P 8) (D6.RichGraphModel.star 8) := graph_P 8 (by decide)
    rw [D6.RichGraphModel.last_star] at hh
    exact hh
private theorem d6sync372 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem chain_graph (s : Fin 18) (n : ℕ) :
    HasGraph (chain s n) (corner (st (aSeed s) n) (st (bSeed s) n) (kSeed s)) := by
  induction n with
  | zero => simpa only [chain,st_zero] using seed_graph s
  | succ n ih =>
    have hh := graph_child ih (decide (st (aSeed s) n=8)) (decide (st (bSeed s) n=8))
    rw [corner_next] at hh
    simpa only [chain,st_succ] using hh
private theorem d6sync373 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem seed_left_data : ∀ c : Fin 8, seed ⟨c.val+1,by omega⟩=child (P c.val) true false := by
  intro c
  fin_cases c <;> rw [child_left] <;> rfl
private theorem d6sync374 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem seed_right_data : ∀ c : Fin 8, seed ⟨c.val+9,by omega⟩=child (P c.val) false true := by
  intro c
  fin_cases c <;> rw [child_right] <;> rfl
private theorem d6sync375 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem classify (w : List (Fin 10)) (hb : Bispecial L10 w) :
    (∃ c : Fin 8, w=P c.val) ∨ (∃ s : Fin 18, ∃ n : ℕ, w=chain s n) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hz : (0 : Fin 10) ∈ w
    · obtain ⟨v,l,r,he,hv,hlt⟩ := bispecial_desub10 w hz hb
      rcases ih v.length (by omega) v hv rfl with ⟨c,hc⟩ | ⟨s,k,hk⟩
      · subst v
        have hg := graph_child (graph_P c.val (by omega)) l r
        have hbc : isBisp (transfer (D6.RichGraphModel.star c.castSucc) l r)=true :=
          (semantic_bispecial hg).mp (he ▸ hb)
        cases l <;> cases r
        · by_cases hc7 : c.val<7
          · exact Or.inl ⟨⟨c.val+1,by omega⟩,by simpa only [child_code,D6.RichHighGap.P] using he⟩
          · have hc : c=7 := by apply Fin.ext; omega
            subst c
            exact Or.inr ⟨17,0,by change w=P 8; simpa only [child_code,D6.RichHighGap.P] using he⟩
        · exact Or.inr ⟨⟨c.val+9,by omega⟩,0,he.trans (seed_right_data c).symm⟩
        · exact Or.inr ⟨⟨c.val+1,by omega⟩,0,he.trans (seed_left_data c).symm⟩
        · rw [star_both,singleton_not_bispecial] at hbc
          contradiction
      · subst v
        have hg := graph_child (chain_graph s k) l r
        have hbc : isBisp (transfer (corner (st (aSeed s) k) (st (bSeed s) k) (kSeed s)) l r)=true :=
          (semantic_bispecial hg).mp (he ▸ hb)
        obtain ⟨hl,hr⟩ := corner_flags _ _ _ l r hbc
        exact Or.inr ⟨s,k+1,by simpa only [chain,hl,hr] using he⟩
    · rcases zero_free_bispecial10 w hz hb with he | he
      · exact Or.inl ⟨0,he⟩
      · exact Or.inr ⟨0,0,he⟩
private theorem d6sync376 : True := True.intro
end

end D6.RichSeedFamilies


namespace D6.RichSeedBounds
open List D6.RichMarkedCode D6.RichParsing D6.RichImageEdges D6.RichLanguage D6.RichSourceData
open D6.RichGraphs D6.RichGraphModel D6.RichGraphBridge D6.RichReturnTransport
open D6.RichHighGap D6.RichParikh10 D6.RichFrames D6.RichSeedFamilies

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem child_partial (v : List (Fin 10)) (l r : Bool) :
    child v l r=affix l++code 0 r10 v++affix r := by
  rw [code_tail]
  simp [child,D6.RichImageEdges.sigma,List.append_assoc]
private theorem d6sync377 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem child_return (p C : List (Fin 10)) (l r : Bool) (hCL : C ∈ L10)
    (hpre : child p l r <+: C) (hsuf : child p l r <:+ C)
    (hlen : (child p l r).length<C.length) :
    ∃ D : List (Fin 10), D ∈ L10 ∧ p <+: D ∧ p <:+ D ∧ p.length<D.length ∧
      counts C-counts (child p l r)=M (counts D-counts p) := by
  have hx : (0 : Fin 10) ∉ affix l := by cases l <;> decide
  have hB : (0 : Fin 10) ∉ affix r := by cases r <;> decide
  have hCI : C ∈ ImageLanguage L10 0 r10 := by
    rw [←lang_image 0 r10 r10_cover]
    exact hCL
  obtain ⟨D,hDL,hCD⟩ := partial_parse_return L10 (lang_factorial 0 r10) 0 r10
    r10_nozero r10_inj r10_pal (affix l) (affix r) p hx hB C hCI
    (by simpa only [child_partial] using hpre) (by simpa only [child_partial] using hsuf)
  have hpD : p <+: D := partial_prefix_reflect 0 r10 r10_nozero r10_inj
    (affix l) (affix r) p D (by simpa only [child_partial,hCD] using hpre)
  have hsD : p <:+ D := partial_suffix_reflect 0 r10 r10_nozero r10_inj r10_pal
    (affix l) (affix r) p D (by simpa only [child_partial,hCD] using hsuf)
  have hlong : p.length<D.length := by
    by_contra h
    have he : p=D := hpD.eq_of_length (by have := hpD.length_le; omega)
    rw [hCD,child_partial,←he] at hlen
    omega
  refine ⟨D,hDL,hpD,hsD,hlong,?_⟩
  rw [hCD,child_partial,counts_append,counts_append,counts_append,counts_append,
    counts_code,counts_code,M_sub]
  abel
private theorem d6sync378 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem chain_return (s : Fin 18) (n : ℕ) (C : List (Fin 10)) (hCL : C ∈ L10)
    (hpre : chain s n <+: C) (hsuf : chain s n <:+ C) (hlen : (chain s n).length<C.length) :
    ∃ D : List (Fin 10), D ∈ L10 ∧ seed s <+: D ∧ seed s <:+ D ∧ (seed s).length<D.length ∧
      counts C-counts (chain s n)=power n (counts D-counts (seed s)) := by
  induction n generalizing C with
  | zero => exact ⟨C,hCL,hpre,hsuf,hlen,rfl⟩
  | succ n ih =>
    obtain ⟨D,hDL,hpD,hsD,hlD,hR⟩ := child_return (chain s n) C
      (decide (st (aSeed s) n=8)) (decide (st (bSeed s) n=8)) hCL hpre hsuf hlen
    obtain ⟨E,hEL,hpE,hsE,hlE,hRE⟩ := ih D hDL hpD hsD hlD
    refine ⟨E,hEL,hpE,hsE,hlE,?_⟩
    rw [chain,hR,hRE]
    rfl
private theorem d6sync379 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_affix (l : Bool) : counts (affix l)=if l then unit 9 else 0 := by
  cases l <;> simp [affix,counts_nil,counts_singleton]
private theorem d6sync380 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_child (p : List (Fin 10)) (l r : Bool) :
    counts (child p l r)=M (counts p)+unit 0+(if l then unit 9 else 0)+(if r then unit 9 else 0) := by
  rw [child_partial,counts_append,counts_append,counts_code,counts_affix,counts_affix]
  abel
private theorem d6sync381 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_chain (s : Fin 18) (n : ℕ) : counts (chain s (n+1))=
    M (counts (chain s n))+unit 0+
      (if st (aSeed s) n=8 then unit 9 else 0)+(if st (bSeed s) n=8 then unit 9 else 0) := by
  by_cases ha : st (aSeed s) n=8 <;> by_cases hb : st (bSeed s) n=8 <;>
    simp [chain,counts_child,ha,hb]
private theorem d6sync382 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def first : Fin 18 → V := ![unit 9, power 1 (unit 9), power 2 (unit 9), power 3 (unit 9), power 4 (unit 9), power 5 (unit 9), power 6 (unit 9), power 7 (unit 9), power 8 (unit 9), power 1 (unit 9), power 2 (unit 9), power 3 (unit 9), power 4 (unit 9), power 5 (unit 9), power 6 (unit 9), power 7 (unit 9), power 8 (unit 9), power 8 (unit 0)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def second : Fin 18 → V := ![unit 9, power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 9 (unit 0), power 8 (unit 1)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def minimum (s : Fin 18) (b : Bool) : V := if b then second s else first s
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def index (s : Fin 18) (b : Bool) : Fin 19 :=
  if b then (![0, 2, 4, 6, 8, 10, 12, 14, 15, 2, 4, 6, 8, 10, 12, 14, 15, 17] : Fin 18 → Fin 19) s
  else (![0, 1, 3, 5, 7, 9, 11, 13, 16, 1, 3, 5, 7, 9, 11, 13, 16, 18] : Fin 18 → Fin 19) s


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def error (s : Fin 18) (r : V) (n : ℕ) : V :=
  fun i => 679*power n r i-641*counts (chain s n) i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem error_step (s : Fin 18) (r : V) (n : ℕ) : error s r (n+1)=
    D6.RichBounds.M (error s r n)-D6.RichBounds.cost (aSeed s).val (bSeed s).val n := by
  have hsa : D6.RichBounds.state (aSeed s).val n=st (aSeed s) n := rfl
  have hsb : D6.RichBounds.state (bSeed s).val n=st (bSeed s) n := rfl
  by_cases ha : st (aSeed s) n=8 <;> by_cases hb : st (bSeed s) n=8 <;>
    funext i <;> fin_cases i <;>
    simp [error,power,counts_chain,D6.RichBounds.M,D6.RichBounds.cost,hsa,hsb,
      D6.RichParikh10.M,unit,Pi.add_apply,Pi.sub_apply,ha,hb,Matrix.vecHead,Matrix.vecTail] <;> ring
private theorem d6sync383 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem error_identity (s : Fin 18) (r : V) (n : ℕ) : error s r n=
    D6.RichBounds.Q (aSeed s).val (bSeed s).val (error s r 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [error_step,D6.RichBounds.Q,ih]
private theorem d6sync384 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem cost_swap (a b n : ℕ) : D6.RichBounds.cost a b n=D6.RichBounds.cost b a n := by
  funext i
  fin_cases i <;> simp [D6.RichBounds.cost] <;> ring
private theorem d6sync385 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem Q_swap (a b : ℕ) (q0 : D6.RichBounds.V) (n : ℕ) :
    D6.RichBounds.Q a b q0 n=D6.RichBounds.Q b a q0 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [D6.RichBounds.Q,D6.RichBounds.Q,ih,cost_swap]
private theorem d6sync386 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem K_swap (a b n : ℕ) : D6.RichBounds.K a b n=D6.RichBounds.K b a n := by
  unfold D6.RichBounds.K
  ring
private theorem d6sync387 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def coreA : Fin 19 → ℕ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 8]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def coreB : Fin 19 → ℕ := ![0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 8, 8]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def start : Fin 19 → V := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 38],
 ![38, 0, 0, 0, 0, 0, 0, 0, 0, 717],
 ![173183, 86912, 43456, 21728, 10864, 5432, 2716, 1358, 679, 38],
 ![755, 38, 0, 0, 0, 0, 0, 0, 0, 2075],
 ![172542, 86271, 43456, 21728, 10864, 5432, 2716, 1358, 679, 38],
 ![2868, 755, 38, 0, 0, 0, 0, 0, 0, 4791],
 ![171260, 85630, 42815, 21728, 10864, 5432, 2716, 1358, 679, 38],
 ![8452, 2868, 755, 38, 0, 0, 0, 0, 0, 10223],
 ![168696, 84348, 42174, 21087, 10864, 5432, 2716, 1358, 679, 38],
 ![22336, 8452, 2868, 755, 38, 0, 0, 0, 0, 21087],
 ![163568, 81784, 40892, 20446, 10223, 5432, 2716, 1358, 679, 38],
 ![55536, 22336, 8452, 2868, 755, 38, 0, 0, 0, 42815],
 ![153312, 76656, 38328, 19164, 9582, 4791, 2716, 1358, 679, 38],
 ![132800, 55536, 22336, 8452, 2868, 755, 38, 0, 0, 86271],
 ![132800, 66400, 33200, 16600, 8300, 4150, 2075, 1358, 679, 38],
 ![91776, 45888, 22944, 11472, 5736, 2868, 1434, 717, 679, 38],
 ![309056, 132800, 55536, 22336, 8452, 2868, 755, 38, 0, 173183],
 ![4864, 2432, 1216, 608, 304, 152, 76, 38, 0, 679],
 ![4864, 2432, 1216, 608, 304, 152, 76, 38, 679, 0]]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem core_bound (i : Fin 19) (n : ℕ) : D6.RichBounds.K (coreA i) (coreB i) n≤
    D6.RichBounds.W (D6.RichBounds.Q (coreA i) (coreB i) (start i) n) := by
  fin_cases i
  · exact D6.RichBounds.bound_0 n
  · exact D6.RichBounds.bound_1 n
  · exact D6.RichBounds.bound_2 n
  · exact D6.RichBounds.bound_3 n
  · exact D6.RichBounds.bound_4 n
  · exact D6.RichBounds.bound_5 n
  · exact D6.RichBounds.bound_6 n
  · exact D6.RichBounds.bound_7 n
  · exact D6.RichBounds.bound_8 n
  · exact D6.RichBounds.bound_9 n
  · exact D6.RichBounds.bound_10 n
  · exact D6.RichBounds.bound_11 n
  · exact D6.RichBounds.bound_12 n
  · exact D6.RichBounds.bound_13 n
  · exact D6.RichBounds.bound_14 n
  · exact D6.RichBounds.bound_15 n
  · exact D6.RichBounds.bound_16 n
  · exact D6.RichBounds.bound_17 n
  · exact D6.RichBounds.bound_18 n
private theorem d6sync388 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem start_match : ∀ (s : Fin 18) (b : Bool), error s (minimum s b) 0=start (index s b) := by
  decide +kernel
private theorem d6sync389 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem state_match : ∀ (s : Fin 18) (b : Bool),
    ((aSeed s).val=coreA (index s b) ∧ (bSeed s).val=coreB (index s b)) ∨
      ((aSeed s).val=coreB (index s b) ∧ (bSeed s).val=coreA (index s b)) := by
  decide +kernel
private theorem d6sync390 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem seed_numeric (s : Fin 18) (b : Bool) (n : ℕ) :
    D6.RichBounds.K (aSeed s).val (bSeed s).val n≤D6.RichBounds.W (error s (minimum s b) n) := by
  rw [error_identity,start_match]
  rcases state_match s b with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb]
    exact core_bound (index s b) n
  · rw [ha,hb,K_swap,Q_swap]
    exact core_bound (index s b) n
private theorem d6sync391 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem seed_lower (s : Fin 18) (C : List (Fin 10)) (hCL : C ∈ L10)
    (hpre : seed s <+: C) (hsuf : seed s <:+ C) (hlen : (seed s).length<C.length) :
    ∃ b : Bool, minimum s b≤counts C-counts (seed s) := by
  fin_cases s
  · exact ⟨false,last_lower C hpre hsuf (by simpa [seed] using hlen)⟩
  · rcases side_lower 0 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_lower 1 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_lower 2 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_lower 3 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_lower 4 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_lower 5 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_lower 6 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_lower 7 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_right_lower 0 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_right_lower 1 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_right_lower 2 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_right_lower 3 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_right_lower 4 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_right_lower 5 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_right_lower 6 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases side_right_lower 7 C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · rcases main_lower C hCL hpre hsuf hlen with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
private theorem d6sync392 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source_weighted_bound (s : Fin 18) (n : ℕ) (C : List (Fin 10)) (hCL : C ∈ L10)
    (hpre : chain s n <+: C) (hsuf : chain s n <:+ C) (hlen : (chain s n).length<C.length) :
    D6.RichBounds.K (aSeed s).val (bSeed s).val n≤
      679*D6.RichBounds.W (counts C-counts (chain s n))-641*D6.RichBounds.W (counts (chain s n)) := by
  obtain ⟨D,hDL,hpD,hsD,hlD,hR⟩ := chain_return s n C hCL hpre hsuf hlen
  obtain ⟨b,hb⟩ := seed_lower s D hDL hpD hsD hlD
  have hpow := power_mono n hb
  rw [←hR] at hpow
  have hcmp : error s (minimum s b) n≤
      fun i => 679*(counts C-counts (chain s n)) i-641*counts (chain s n) i := by
    intro i
    have hh := hpow i
    simp only [Pi.sub_apply] at hh
    dsimp [error]
    omega
  have hW := D6.RichBounds.W_mono hcmp
  have he : D6.RichBounds.W (fun i => 679*(counts C-counts (chain s n)) i-641*counts (chain s n) i)=
      679*D6.RichBounds.W (counts C-counts (chain s n))-641*D6.RichBounds.W (counts (chain s n)) := by
    simp only [D6.RichBounds.W]
    ring
  exact (seed_numeric s b n).trans (by simpa only [he] using hW)
private theorem d6sync393 : True := True.intro
end

end D6.RichSeedBounds


namespace D6.RichUniform
open List D6.RichMarkedCode D6.RichImageEdges D6.RichLanguage
variable {α β : Type*}


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem long_flatMap (F : α → List β) (M : ℕ) (u : List α) (w : List β)
    (hM : ∀ a ∈ u, (F a).length≤M) (hw : w <:+: u.flatMap F)
    (hlen : 2*M<w.length) : ∃ a ∈ u, F a <:+: w := by
  induction u with
  | nil =>
    have hh : w.length≤0 := by simpa using hw.length_le
    omega
  | cons a u ih =>
    rw [List.flatMap_cons,List.infix_append_iff] at hw
    rcases hw with hw | hw | ⟨U,V,he,hU,hV⟩
    · have ht := hw.length_le
      have hma := hM a (by simp)
      omega
    · obtain ⟨b,hb,hbw⟩ := ih (by intro b hb; exact hM b (by simp [hb])) hw
      exact ⟨b,by simp [hb],hbw⟩
    · cases u with
      | nil =>
        have hv : V.length≤0 := by simpa using hV.length_le
        have hu := hU.length_le
        have hm := hM a (by simp)
        have ht := congrArg List.length he
        simp only [List.length_append] at ht
        omega
      | cons b u =>
        have hb : F b <+: (b::u).flatMap F := by
          simp only [List.flatMap_cons]
          exact List.prefix_append _ _
        by_cases hle : (F b).length≤V.length
        · have hBV : F b <+: V := List.prefix_of_prefix_length_le hb hV hle
          refine ⟨b,by simp,?_⟩
          rw [he]
          exact hBV.isInfix.trans (List.infix_append_right (l₁:=U) (l₂:=V))
        · have hmA := hM a (by simp)
          have hmB := hM b (by simp)
          have hu := hU.length_le
          have ht := congrArg List.length he
          simp only [List.length_append] at ht
          omega
private theorem d6sync394 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem singleton_infix_of_mem {a : α} {v : List α} (ha : a ∈ v) : [a] <:+: v := by
  obtain ⟨p,q,h⟩ := List.mem_iff_append.mp ha
  exact ⟨p,q,by simpa using h.symm⟩
private theorem d6sync395 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem iter_flatMap [DecidableEq α] (sep : α) (r : α → List α)
    (n : ℕ) (u : List α) : D6.RichLanguage.iter sep r n u=u.flatMap (fun a => D6.RichLanguage.iter sep r n [a]) := by
  induction u with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => simpa [D6.RichLanguage.iter,D6.RichImageEdges.sigma,ih]
  | cons a u ih =>
    change D6.RichLanguage.iter sep r n ([a]++u)=_
    rw [iter_append,ih]
    simp
private theorem d6sync396 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem iter_cover [DecidableEq α] (sep : α) (r : α → List α)
    (hc : ∀ a : α, ∃ b, [a] <:+: D6.RichImageEdges.sigma sep r [b]) (n : ℕ) :
    ∀ a : α, ∃ b, [a] <:+: D6.RichLanguage.iter sep r n [b] := by
  induction n with
  | zero => intro a; exact ⟨a,List.infix_rfl⟩
  | succ n ih =>
    intro a
    obtain ⟨b,hb⟩ := ih a
    obtain ⟨c,hc⟩ := hc b
    refine ⟨c,hb.trans ?_⟩
    have hh := iter_infix sep r n hc
    change D6.RichLanguage.iter sep r n [b] <:+: D6.RichLanguage.iter sep r (n+1) [c]
    rw [iter_comp sep r n 1 [c]]
    simpa only [D6.RichLanguage.iter] using hh
private theorem d6sync397 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem morphic_uniform [Fintype α] [DecidableEq α] [DecidableEq β]
    (sep : α) (r : α → List α) (out : β) (s : α → List β)
    (hc : ∀ a : α, ∃ b, [a] <:+: D6.RichImageEdges.sigma sep r [b])
    (K : ℕ) (hK : ∀ a b : α, [a] <:+: D6.RichLanguage.iter sep r K [b]) :
    ∀ w ∈ ImageLanguage (lang sep r) out s, ∃ N : ℕ,
      ∀ v ∈ ImageLanguage (lang sep r) out s, N≤v.length → w <:+: v := by
  rintro w ⟨u,⟨k,a,hu⟩,hwu⟩
  let T := k+K
  let F : α → List β := fun b => D6.RichImageEdges.sigma out s (D6.RichLanguage.iter sep r T [b])
  have hF (b : α) : w <:+: F b := by
    have hh := iter_infix sep r k (hK a b)
    have ht : D6.RichLanguage.iter sep r k [a] <:+: D6.RichLanguage.iter sep r T [b] := by
      simpa only [T,iter_comp] using hh
    exact hwu.trans ((hu.trans ht).flatMap (fun c => s c++[out]))
  let M : ℕ := ∑ b : α, (F b).length
  have hM (b : α) : (F b).length≤M := by
    change (F b).length≤∑ c : α, (F c).length
    exact Finset.single_le_sum (f:=fun c : α => (F c).length)
      (by intro i hi; exact Nat.zero_le _) (Finset.mem_univ b)
  refine ⟨2*M+1,?_⟩
  rintro v ⟨z,⟨m,b,hz⟩,hvz⟩ hvlen
  obtain ⟨c,hc'⟩ := iter_cover sep r hc T b
  have hpad : D6.RichLanguage.iter sep r m [b] <:+: D6.RichLanguage.iter sep r (m+T) [c] := by
    simpa only [iter_comp] using iter_infix sep r m hc'
  have hp : v <:+: D6.RichImageEdges.sigma out s (D6.RichLanguage.iter sep r (m+T) [c]) :=
    hvz.trans ((hz.trans hpad).flatMap (fun d => s d++[out]))
  have he : D6.RichImageEdges.sigma out s (D6.RichLanguage.iter sep r (m+T) [c]) =
      (D6.RichLanguage.iter sep r m [c]).flatMap F := by
    rw [Nat.add_comm m T,iter_comp,iter_flatMap]
    simp only [D6.RichImageEdges.sigma,List.flatMap_assoc]
    rfl
  rw [he] at hp
  obtain ⟨d,hd,hsub⟩ := long_flatMap F M (D6.RichLanguage.iter sep r m [c]) v
    (by intro d hd; exact hM d) hp (by omega)
  exact (hF d).trans hsub
private theorem d6sync398 : True := True.intro
end

end D6.RichUniform

namespace D6.RichUniform10
open List D6.RichImageEdges D6.RichLanguage D6.RichSourceData D6.RichUniform

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source10_primitive : ∀ a b : Fin 10, [a] <:+: D6.RichLanguage.iter 0 r10 10 [b] := by
  intro a b
  apply singleton_infix_of_mem
  revert a b
  decide +kernel
private theorem d6sync399 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source10_cover : ∀ a : Fin 10, ∃ b, [a] <:+: D6.RichImageEdges.sigma 0 r10 [b] := by
  intro a
  obtain ⟨b,hb⟩ := r10_cover a
  exact ⟨b,singleton_infix_of_mem (by simpa [D6.RichImageEdges.sigma] using hb)⟩
private theorem d6sync400 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem coded_uniform : ∀ w ∈ ImageLanguage (lang 0 r10) 0 D6.RichCandidateData.tails,
    ∃ N : ℕ, ∀ v ∈ ImageLanguage (lang 0 r10) 0 D6.RichCandidateData.tails,
      N≤v.length → w <:+: v :=
  morphic_uniform 0 r10 0 D6.RichCandidateData.tails source10_cover 10 source10_primitive
private theorem d6sync401 : True := True.intro
end

end D6.RichUniform10


namespace D6.RichPeriodic
open List
variable {α : Type*}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Periodic (w : List α) (p : ℕ) : Prop :=
  ∀ i : ℕ, i+p<w.length → w[i]?=w[i+p]?

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem lookup_infix (A v B : List α) (i : ℕ) (hi : i<v.length) :
    (A++v++B)[A.length+i]?=v[i]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]
private theorem d6sync402 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem periodic_infix {w v : List α} {p : ℕ} (hw : Periodic w p) (hv : v <:+: w) :
    Periodic v p := by
  obtain ⟨A,B,h⟩ := hv
  intro i hi
  have hb : A.length+i+p<w.length := by
    have ht := congrArg List.length h
    simp only [List.length_append] at ht
    omega
  have hh := hw (A.length+i) hb
  rw [←h] at hh
  have hidx : A.length+i+p=A.length+(i+p) := by omega
  rw [hidx,lookup_infix A v B i (by omega),lookup_infix A v B (i+p) hi] at hh
  exact hh
private theorem d6sync403 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem periodic_prepend {w : List α} {p : ℕ} (hp : 0<p) (hw : Periodic w p)
    (a : α) (ha : some a=w[p-1]?) : Periodic (a::w) p := by
  intro i hi
  cases i with
  | zero =>
    rw [Nat.zero_add,show p=(p-1)+1 by omega,List.getElem?_cons_zero,List.getElem?_cons_succ]
    exact ha
  | succ i =>
    have hh := hw i (by simp only [List.length_cons] at hi; omega)
    simpa only [Nat.succ_add,List.getElem?_cons_succ] using hh
private theorem d6sync404 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem periodic_append {w : List α} {p : ℕ} (hp : 0<p) (hw : Periodic w p)
    (b : α) (hb : some b=w[w.length-p]?) : Periodic (w++[b]) p := by
  intro i hi
  simp only [List.length_append,List.length_singleton] at hi
  by_cases hj : i+p<w.length
  · rw [List.getElem?_append_left (by omega : i<w.length),List.getElem?_append_left hj]
    exact hw i hj
  · have he : i+p=w.length := by omega
    have hiw : i<w.length := by omega
    have hi' : i=w.length-p := by omega
    rw [List.getElem?_append_left hiw,List.getElem?_append_right (by omega)]
    simpa only [he,Nat.sub_self,List.getElem?_cons_zero] using (by simpa only [hi'] using hb.symm)
private theorem d6sync405 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem periodic_right {w : List α} {p : ℕ} (hp : 0<p) (hle : p≤w.length)
    (a : α) (hw : Periodic (w++[a]) p) : some a=w[w.length-p]? := by
  have hh := hw (w.length-p) (by simp only [List.length_append,List.length_singleton]; omega)
  rw [Nat.sub_add_cancel hle,List.getElem?_append_left (by omega),
    List.getElem?_append_right (by omega),Nat.sub_self] at hh
  simpa using hh.symm
private theorem d6sync406 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem periodic_same_right {v w : List α} {p : ℕ} (hp : 0<p) (hle : p≤v.length)
    (a b : α) (hw : Periodic w p) (ha : v++[a] <:+: w) (hb : v++[b] <:+: w) : a=b := by
  have h₁ := periodic_right hp hle a (periodic_infix hw ha)
  have h₂ := periodic_right hp hle b (periodic_infix hw hb)
  exact Option.some.inj (h₁.trans h₂.symm)
private theorem d6sync407 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem overlap_eq {w : List α} {p : ℕ} (hle : p≤w.length) (hw : Periodic w p) :
    w.take (w.length-p)=w.drop p := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop]
    omega
  · intro i hi hi'
    have hh := hw i (by simp only [List.length_take] at hi; omega)
    have hiw : i<w.length := by simp only [List.length_take] at hi; omega
    have hip : i+p<w.length := by simp only [List.length_take] at hi; omega
    have he := Option.some.inj (by
      simpa only [List.getElem?_eq_getElem hiw,List.getElem?_eq_getElem hip] using hh)
    simpa only [List.getElem_take,List.getElem_drop,Nat.add_comm] using he
private theorem d6sync408 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bounded_periods (L : Set (List α))
    (hur : ∀ v ∈ L, ∃ N : ℕ, ∀ w ∈ L, N≤w.length → v <:+: w)
    (hrs : ∀ n : ℕ, ∃ v : List α, n≤v.length ∧
      ∃ a b : α, a≠b ∧ v++[a] ∈ L ∧ v++[b] ∈ L) :
    ∀ p : ℕ, 0<p → ∃ M : ℕ, ∀ w ∈ L, Periodic w p → w.length≤M := by
  intro p hp
  obtain ⟨v,hlen,a,b,hab,ha,hb⟩ := hrs p
  obtain ⟨Na,hNa⟩ := hur _ ha
  obtain ⟨Nb,hNb⟩ := hur _ hb
  refine ⟨max Na Nb,?_⟩
  intro w hw hwp
  by_contra hnot
  have hla : Na≤w.length := (Nat.le_max_left Na Nb).trans (by omega)
  have hlb : Nb≤w.length := (Nat.le_max_right Na Nb).trans (by omega)
  exact hab (periodic_same_right hp hlen a b hwp (hNa w hw hla) (hNb w hw hlb))
private theorem d6sync409 : True := True.intro
end

end D6.RichPeriodic
namespace D6.RichPeriodic
open List D6.RichGraphs D6.RichImageEdges
variable {α : Type*}


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem maximal_overlap (L : Set (List α))
    (hfac : ∀ w ∈ L, ∀ v, v <:+: w → v ∈ L)
    (w : List α) (p : ℕ) (hp : 0<p) (hlen : p<w.length) (hw : Periodic w p)
    (a b : α) (hab : a::(w++[b]) ∈ L)
    (hna : ¬Periodic (a::w) p) (hnb : ¬Periodic (w++[b]) p) :
    ∃ v : List α, Bispecial L v ∧ v <+: w ∧ v <:+ w ∧ v.length=w.length-p := by
  let v := w.take (w.length-p)
  have hvlen : v.length=w.length-p := by
    simp only [v,List.length_take]
    omega
  have hvpre : v <+: w := List.take_prefix _ _
  have hvsuf : v <:+ w := by
    rw [show v=w.drop p from overlap_eq (by omega) hw]
    exact List.drop_suffix _ _
  obtain ⟨R,hR⟩ := hvpre
  obtain ⟨U,hU⟩ := hvsuf
  have hRl : R.length=p := by
    have h := congrArg List.length hR
    simp only [List.length_append] at h
    omega
  have hUl : U.length=p := by
    have h := congrArg List.length hU
    simp only [List.length_append] at h
    omega
  cases R with
  | nil => simp at hRl; omega
  | cons d R =>
    have hUn : U≠[] := by intro he; subst U; simp at hUl; omega
    obtain ⟨V,c,rfl⟩ := D6.RichImageEdges.exists_concat hUn
    have hc : w[p-1]?=some c := by
      have h := lookup_infix V [c] v 0 (by simp)
      have ht : V.length+0=p-1 := by simp only [List.length_append,List.length_singleton] at hUl; omega
      simpa only [hU,ht,List.getElem?_cons_zero] using h
    have hd : w[w.length-p]?=some d := by
      have h := lookup_infix v [d] R 0 (by simp)
      have ht : v.length+0=w.length-p := by omega
      have h' : (v++d::R)[w.length-p]?=some d := by
        simpa only [List.singleton_append,List.append_assoc,ht,List.getElem?_cons_zero] using h
      simpa only [hR] using h'
    have hac : a≠c := by
      intro he
      exact hna (periodic_prepend hp hw a (by simpa only [he] using hc.symm))
    have hbd : b≠d := by
      intro he
      exact hnb (periodic_append hp hw b (by simpa only [he] using hd.symm))
    have had : Edge L v a d := by
      apply hfac _ hab
      refine ⟨[],R++[b],?_⟩
      rw [←hR]
      simp [Edge,List.append_assoc]
    have hcb : Edge L v c b := by
      apply hfac _ hab
      refine ⟨a::V,[],?_⟩
      rw [←hU]
      simp [Edge,List.append_assoc]
    exact ⟨v,⟨⟨a,c,d,b,hac,had,hcb⟩,⟨a,c,d,b,Ne.symm hbd,had,hcb⟩⟩,
      ⟨d::R,hR⟩,⟨V++[c],hU⟩,hvlen⟩
private theorem d6sync410 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem finite_exponent_bound (L : Set (List α))
    (hfac : ∀ w ∈ L, ∀ v, v <:+: w → v ∈ L)
    (hext : ∀ w ∈ L, ∃ a b : α, a::(w++[b]) ∈ L)
    (hperiod : ∀ p : ℕ, 0<p → ∃ M : ℕ, ∀ w ∈ L, Periodic w p → w.length≤M)
    (hret : ∀ v C : List α, Bispecial L v → C ∈ L → v <+: C → v <:+ C →
      v.length<C.length → 641*v.length≤679*(C.length-v.length)) :
    ∀ w ∈ L, ∀ p : ℕ, 0<p → Periodic w p → 641*w.length≤1320*p := by
  classical
  intro w hw p hp hwp
  by_cases hs : w.length≤2*p
  · omega
  obtain ⟨M,hM⟩ := hperiod p hp
  let S := (Finset.range (M+1)).filter (fun n =>
    ∃ C : List α, C ∈ L ∧ Periodic C p ∧ C.length=n)
  have hSw : w.length ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := hM w hw hwp; omega),w,hw,hwp,rfl⟩
  let m := S.max' ⟨w.length,hSw⟩
  have hm : m ∈ S := S.max'_mem _
  obtain ⟨C,hCL,hCp,hCm⟩ := (Finset.mem_filter.mp hm).2
  have hmax : ∀ W ∈ L, Periodic W p → W.length≤C.length := by
    intro W hWL hWp
    have hWS : W.length ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hM W hWL hWp; omega),W,hWL,hWp,rfl⟩
    have hh := S.le_max' W.length hWS
    dsimp [m] at hCm
    omega
  have hlen : w.length≤C.length := hmax w hw hwp
  obtain ⟨a,b,hab⟩ := hext C hCL
  have hna : ¬Periodic (a::C) p := by
    intro h
    have hLC : a::C ∈ L := hfac _ hab _ (by exact ⟨[],[b],by simp⟩)
    have hh := hmax _ hLC h
    simp only [List.length_cons] at hh
    omega
  have hnb : ¬Periodic (C++[b]) p := by
    intro h
    have hLC : C++[b] ∈ L := hfac _ hab _ (List.suffix_cons a _).isInfix
    have hh := hmax _ hLC h
    simp only [List.length_append,List.length_singleton] at hh
    omega
  obtain ⟨v,hv,hpre,hsuf,hvl⟩ := maximal_overlap L hfac C p hp (by omega) hCp a b hab hna hnb
  have hh := hret v C hv hCL hpre hsuf (by omega)
  omega
private theorem d6sync411 : True := True.intro
end

end D6.RichPeriodic


namespace D6.RichCornerUpper
open List D6.RichMarkedCode D6.RichParsing D6.RichImageEdges D6.RichLanguage
open D6.RichSourceData D6.RichGraphs D6.RichGraphModel D6.RichGraphBridge
open D6.RichCodeBranches D6.RichCandidateData D6.RichReturnTransport

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev tau := D6.RichCandidateData.tails
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev L := ImageLanguage L10 0 tau

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem corner_letters (a b : Fin 9) (k : Fin 4) (u v : Fin 10)
    (h : (u,v) ∈ corner a b k) :
    (u=a.castSucc ∨ u=9) ∧ (v=b.castSucc ∨ v=9) := by
  fin_cases k
  · change (u,v) ∈ ({(a.castSucc,9),(9,b.castSucc),(9,9)} : Graph) at h
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
    rcases h with h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> simp
  · change (u,v) ∈ ({(a.castSucc,b.castSucc),(9,b.castSucc),(9,9)} : Graph) at h
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
    rcases h with h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> simp
  · change (u,v) ∈ ({(a.castSucc,b.castSucc),(a.castSucc,9),(9,9)} : Graph) at h
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
    rcases h with h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> simp
  · change (u,v) ∈ ({(a.castSucc,b.castSucc),(a.castSucc,9),(9,b.castSucc)} : Graph) at h
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at h
    rcases h with h | h | h <;> rcases h with ⟨rfl,rfl⟩ <;> simp
private theorem d6sync412 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem suffix_exact (x : List ℕ) (a b : Fin 10) (y y' : ℕ)
    (hy : y≠y') (ha : y::x <:+ 0::tau a) (hb : y'::x <:+ 0::tau b) :
    x=(cp a b).reverse := by
  have hab : a≠b := by intro he; subst b; exact hy (suffix_same_len ha hb)
  obtain ⟨z,z',hzz,hz,hz'⟩ := cp_witness a b hab
  exact common_suffix hy (fun h => hzz (Fin.ext h)) ha hb hz hz'
private theorem d6sync413 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma lcpWord_symm (a b : List ℕ) : D6.RichCandidateData.lcpWord a b=D6.RichCandidateData.lcpWord b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      by_cases h : x=y
      · subst y
        simp only [D6.RichCandidateData.lcpWord,if_pos rfl]
        exact congrArg (List.cons x) (ih ys)
      · have h' : y≠x := Ne.symm h
        simp only [D6.RichCandidateData.lcpWord,if_neg h,if_neg h']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem cp_symm (a b : Fin 10) : cp a b=cp b a := by
  exact lcpWord_symm _ _
private theorem d6sync414 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem corner_suffix (a b : Fin 9) (k : Fin 4) (x : List ℕ)
    (u u' v v' : Fin 10) (y y' : ℕ) (hne : y≠y')
    (hu : (u,v) ∈ corner a b k) (hu' : (u',v') ∈ corner a b k)
    (hy : y::x <:+ 0::tau u) (hy' : y'::x <:+ 0::tau u') :
    x=(cp a.castSucc 9).reverse := by
  have huu : u≠u' := by intro he; subst u'; exact hne (suffix_same_len hy hy')
  have he := suffix_exact x u u' y y' hne hy hy'
  rcases (corner_letters a b k u v hu).1 with rfl | rfl <;>
    rcases (corner_letters a b k u' v' hu').1 with rfl | rfl
  · exact False.elim (huu rfl)
  · exact he
  · simpa only [cp_symm (9 : Fin 10) a.castSucc] using he
  · exact False.elim (huu rfl)
private theorem d6sync415 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem corner_affixes {p : List (Fin 10)} (a b : Fin 9) (k : Fin 4)
    (hG : HasGraph p (corner a b k)) (x B : List ℕ)
    (hx : 0 ∉ x) (hB : 0 ∉ B) (hb : Bispecial L (x++code 0 tau p++B)) :
    x=(cp a.castSucc 9).reverse ∧ B=cp b.castSucc 9 := by
  have he : x++code 0 tau p++B=x++0::(sigma 0 tau p++B) := by
    rw [code_tail]
    simp only [D6.RichImageEdges.sigma,List.cons_append,List.append_assoc]
  have edge (y z : ℕ) (hh : Edge L (x++code 0 tau p++B) y z) :=
    (image_edge_iff L10 (lang_factorial 0 r10) source10_left 0 tau no_zero
      tails_inj x B p hx hB y z).mp (he ▸ hh)
  constructor
  · obtain ⟨y,y',z,z',hne,h₁,h₂⟩ := hb.1
    obtain ⟨u,v,hu,hy,hz⟩ := edge y z h₁
    obtain ⟨u',v',hu',hy',hz'⟩ := edge y' z' h₂
    exact corner_suffix a b k x u u' v v' y y' hne
      ((hG u v).mp hu) ((hG u' v').mp hu') hy hy'
  · obtain ⟨y,y',z,z',hne,h₁,h₂⟩ := hb.2
    obtain ⟨u,v,hu,hy,hz⟩ := edge y z h₁
    obtain ⟨u',v',hu',hy',hz'⟩ := edge y' z' h₂
    have hvv : v≠v' := by
      intro heq
      subst v'
      have hh : z=z' := by
        have h₁ : z::B.reverse <:+ 0::tau v := by
          simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,tails_pal] using hz.reverse
        have h₂ : z'::B.reverse <:+ 0::tau v := by
          simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,tails_pal] using hz'.reverse
        exact suffix_same_len h₁ h₂
      exact hne hh
    have hf : B.reverse=(cp v v').reverse := by
      apply suffix_exact B.reverse v v' z z' hne
      · simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,tails_pal] using hz.reverse
      · simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,tails_pal] using hz'.reverse
    have hf' : B=cp v v' := by simpa only [List.reverse_reverse] using congrArg List.reverse hf
    rcases (corner_letters a b k u v ((hG u v).mp hu)).2 with rfl | rfl <;>
      rcases (corner_letters a b k u' v' ((hG u' v').mp hu')).2 with rfl | rfl
    · exact False.elim (hvv rfl)
    · exact hf'
    · exact hf'.trans (cp_symm 9 b.castSucc)
    · exact False.elim (hvv rfl)
private theorem d6sync416 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem cp_length (a : Fin 9) : ((cp a.castSucc 9).length : ℤ)=D6.RichBounds.ell a := by
  fin_cases a <;> decide +kernel
private theorem d6sync417 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem W_counts (v : List (Fin 10)) :
    ((sigma 0 tau v).length : ℤ)=D6.RichBounds.W (D6.RichParikh10.counts v) := by
  induction v with
  | nil => simp [sigma,D6.RichParikh10.counts,D6.RichBounds.W]
  | cons a v ih =>
    have hunit : D6.RichBounds.W (D6.RichParikh10.unit a)=((tau a).length+1 : ℕ) := by
      revert a
      decide +kernel
    rw [D6.RichImageEdges.sigma_cons,List.length_append,List.length_cons,
      Nat.cast_add,Nat.cast_add,ih,D6.RichParikh10.counts_cons]
    have hlin : D6.RichBounds.W (D6.RichParikh10.unit a+D6.RichParikh10.counts v)=
        D6.RichBounds.W (D6.RichParikh10.unit a)+D6.RichBounds.W (D6.RichParikh10.counts v) := by
      simp only [D6.RichBounds.W,Pi.add_apply]
      ring
    rw [hlin,hunit]
    push_cast
    ring
private theorem d6sync418 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem partial_length (x B : List ℕ) (v : List (Fin 10)) :
    ((x++code 0 tau v++B).length : ℤ)=
      x.length+1+D6.RichBounds.W (D6.RichParikh10.counts v)+B.length := by
  have hc : ((code 0 tau v).length : ℤ)=1+D6.RichBounds.W (D6.RichParikh10.counts v) := by
    rw [code_tail]
    change (((0::D6.RichImageEdges.sigma 0 tau v).length : ℕ) : ℤ)=_
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,W_counts]
    ring
  simp only [List.length_append,Nat.cast_add,hc]
  ring
private theorem d6sync419 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem chain_return_bound (s : Fin 18) (n : ℕ) (x B C : List ℕ)
    (hx : 0 ∉ x) (hB : 0 ∉ B)
    (hb : Bispecial L (x++code 0 tau (D6.RichSeedFamilies.chain s n)++B))
    (hCL : C ∈ L) (hpre : x++code 0 tau (D6.RichSeedFamilies.chain s n)++B <+: C)
    (hsuf : x++code 0 tau (D6.RichSeedFamilies.chain s n)++B <:+ C)
    (hlen : (x++code 0 tau (D6.RichSeedFamilies.chain s n)++B).length<C.length) :
    641*(x++code 0 tau (D6.RichSeedFamilies.chain s n)++B).length ≤
      679*(C.length-(x++code 0 tau (D6.RichSeedFamilies.chain s n)++B).length) := by
  obtain ⟨hxa,hBb⟩ := corner_affixes _ _ _ (D6.RichSeedFamilies.chain_graph s n) x B hx hB hb
  obtain ⟨D,hDL,hCD⟩ := partial_parse_return L10 (lang_factorial 0 r10)
    0 tau no_zero tails_inj tails_pal x B (D6.RichSeedFamilies.chain s n) hx hB C hCL hpre hsuf
  have hpD := partial_prefix_reflect 0 tau no_zero tails_inj x B
    (D6.RichSeedFamilies.chain s n) D (hCD ▸ hpre)
  have hsD := partial_suffix_reflect 0 tau no_zero tails_inj tails_pal x B
    (D6.RichSeedFamilies.chain s n) D (hCD ▸ hsuf)
  have hlD : (D6.RichSeedFamilies.chain s n).length<D.length := by
    have hh := hpD.length_le
    by_contra hn
    have heq := hpD.eq_of_length (by omega)
    rw [hCD,heq] at hlen
    exact Nat.lt_irrefl _ hlen
  have hh := D6.RichSeedBounds.source_weighted_bound s n D hDL hpD hsD hlD
  have hlenC := partial_length x B D
  have hlenP := partial_length x B (D6.RichSeedFamilies.chain s n)
  rw [←hCD] at hlenC
  have hxl : (x.length : ℤ)=D6.RichBounds.ell (D6.RichSeedFamilies.st (D6.RichSeedFamilies.aSeed s) n) := by
    rw [hxa,List.length_reverse]
    exact cp_length _
  have hBl : (B.length : ℤ)=D6.RichBounds.ell (D6.RichSeedFamilies.st (D6.RichSeedFamilies.bSeed s) n) := by
    rw [hBb]
    exact cp_length _
  have hW : D6.RichBounds.W (D6.RichParikh10.counts D-D6.RichParikh10.counts (D6.RichSeedFamilies.chain s n))=
      D6.RichBounds.W (D6.RichParikh10.counts D)-D6.RichBounds.W (D6.RichParikh10.counts (D6.RichSeedFamilies.chain s n)) := by
    simp only [D6.RichBounds.W,Pi.sub_apply]
    ring
  have hK : D6.RichBounds.K (D6.RichSeedFamilies.aSeed s).val (D6.RichSeedFamilies.bSeed s).val n=
      641*(1+x.length+B.length : ℤ) := by
    rw [hxl,hBl]
    rfl
  rw [hW,hK] at hh
  have hcast : ((C.length-(x++code 0 tau (D6.RichSeedFamilies.chain s n)++B).length : ℕ) : ℤ)=
      (C.length : ℤ)-(x++code 0 tau (D6.RichSeedFamilies.chain s n)++B).length := by omega
  have hz : (641 : ℤ)*(x++code 0 tau (D6.RichSeedFamilies.chain s n)++B).length ≤
      679*((C.length-(x++code 0 tau (D6.RichSeedFamilies.chain s n)++B).length : ℕ) : ℤ) := by omega
  exact_mod_cast hz
private theorem d6sync420 : True := True.intro
end

end D6.RichCornerUpper


namespace D6.RichBodyUpper
open List D6.RichCandidateData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem common_prefix_length (p a b : List ℕ) (ha : p <+: a) (hb : p <+: b) :
    p.length≤(lcpWord a b).length := by
  induction p generalizing a b with
  | nil => exact Nat.zero_le _
  | cons c p ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        have hA := List.cons_prefix_cons.mp ha
        have hB := List.cons_prefix_cons.mp hb
        have hxy : x=y := hA.1.symm.trans hB.1
        simpa only [lcpWord,if_pos hxy,List.length_cons] using
          Nat.succ_le_succ (ih a b hA.2 hB.2)
private theorem d6sync421 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def maxBody : Fin 5 → Fin 10 := ![1,5,6,7,9]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem body_cover : ∀ a : Fin 10, ∃ b : Fin 5, tails a <:+: tails (maxBody b) := by
  decide +kernel
private theorem d6sync422 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def suffixTest (a : Fin 10) (i j : Fin 75) : Prop :=
  i.val<j.val → 641*(lcpWord ((tails a).drop i.val) ((tails a).drop j.val)).length≤679*(j.val-i.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
instance (a : Fin 10) (i j : Fin 75) : Decidable (suffixTest a i j) := by
  unfold suffixTest
  infer_instance


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix_small_1 : ∀ i j : Fin 75, suffixTest 1 i j := by decide +kernel
private theorem d6sync423 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix_small_5 : ∀ i j : Fin 75, suffixTest 5 i j := by decide +kernel
private theorem d6sync424 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix_small_6 : ∀ i j : Fin 75, suffixTest 6 i j := by decide +kernel
private theorem d6sync425 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix_small_7 : ∀ i j : Fin 75, suffixTest 7 i j := by decide +kernel
private theorem d6sync426 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_0 : ∀ j : Fin 75, suffixTest 9 0 j := by decide +kernel
private theorem d6sync427 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_1 : ∀ j : Fin 75, suffixTest 9 1 j := by decide +kernel
private theorem d6sync428 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_2 : ∀ j : Fin 75, suffixTest 9 2 j := by decide +kernel
private theorem d6sync429 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_3 : ∀ j : Fin 75, suffixTest 9 3 j := by decide +kernel
private theorem d6sync430 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_4 : ∀ j : Fin 75, suffixTest 9 4 j := by decide +kernel
private theorem d6sync431 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_5 : ∀ j : Fin 75, suffixTest 9 5 j := by decide +kernel
private theorem d6sync432 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_6 : ∀ j : Fin 75, suffixTest 9 6 j := by decide +kernel
private theorem d6sync433 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_7 : ∀ j : Fin 75, suffixTest 9 7 j := by decide +kernel
private theorem d6sync434 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_8 : ∀ j : Fin 75, suffixTest 9 8 j := by decide +kernel
private theorem d6sync435 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_9 : ∀ j : Fin 75, suffixTest 9 9 j := by decide +kernel
private theorem d6sync436 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_10 : ∀ j : Fin 75, suffixTest 9 10 j := by decide +kernel
private theorem d6sync437 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_11 : ∀ j : Fin 75, suffixTest 9 11 j := by decide +kernel
private theorem d6sync438 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_12 : ∀ j : Fin 75, suffixTest 9 12 j := by decide +kernel
private theorem d6sync439 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_13 : ∀ j : Fin 75, suffixTest 9 13 j := by decide +kernel
private theorem d6sync440 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_14 : ∀ j : Fin 75, suffixTest 9 14 j := by decide +kernel
private theorem d6sync441 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_15 : ∀ j : Fin 75, suffixTest 9 15 j := by decide +kernel
private theorem d6sync442 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_16 : ∀ j : Fin 75, suffixTest 9 16 j := by decide +kernel
private theorem d6sync443 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_17 : ∀ j : Fin 75, suffixTest 9 17 j := by decide +kernel
private theorem d6sync444 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_18 : ∀ j : Fin 75, suffixTest 9 18 j := by decide +kernel
private theorem d6sync445 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_19 : ∀ j : Fin 75, suffixTest 9 19 j := by decide +kernel
private theorem d6sync446 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_20 : ∀ j : Fin 75, suffixTest 9 20 j := by decide +kernel
private theorem d6sync447 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_21 : ∀ j : Fin 75, suffixTest 9 21 j := by decide +kernel
private theorem d6sync448 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_22 : ∀ j : Fin 75, suffixTest 9 22 j := by decide +kernel
private theorem d6sync449 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_23 : ∀ j : Fin 75, suffixTest 9 23 j := by decide +kernel
private theorem d6sync450 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_24 : ∀ j : Fin 75, suffixTest 9 24 j := by decide +kernel
private theorem d6sync451 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_25 : ∀ j : Fin 75, suffixTest 9 25 j := by decide +kernel
private theorem d6sync452 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_26 : ∀ j : Fin 75, suffixTest 9 26 j := by decide +kernel
private theorem d6sync453 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_27 : ∀ j : Fin 75, suffixTest 9 27 j := by decide +kernel
private theorem d6sync454 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_28 : ∀ j : Fin 75, suffixTest 9 28 j := by decide +kernel
private theorem d6sync455 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_29 : ∀ j : Fin 75, suffixTest 9 29 j := by decide +kernel
private theorem d6sync456 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_30 : ∀ j : Fin 75, suffixTest 9 30 j := by decide +kernel
private theorem d6sync457 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_31 : ∀ j : Fin 75, suffixTest 9 31 j := by decide +kernel
private theorem d6sync458 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_32 : ∀ j : Fin 75, suffixTest 9 32 j := by decide +kernel
private theorem d6sync459 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_33 : ∀ j : Fin 75, suffixTest 9 33 j := by decide +kernel
private theorem d6sync460 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_34 : ∀ j : Fin 75, suffixTest 9 34 j := by decide +kernel
private theorem d6sync461 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_35 : ∀ j : Fin 75, suffixTest 9 35 j := by decide +kernel
private theorem d6sync462 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_36 : ∀ j : Fin 75, suffixTest 9 36 j := by decide +kernel
private theorem d6sync463 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_37 : ∀ j : Fin 75, suffixTest 9 37 j := by decide +kernel
private theorem d6sync464 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_38 : ∀ j : Fin 75, suffixTest 9 38 j := by decide +kernel
private theorem d6sync465 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_39 : ∀ j : Fin 75, suffixTest 9 39 j := by decide +kernel
private theorem d6sync466 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_40 : ∀ j : Fin 75, suffixTest 9 40 j := by decide +kernel
private theorem d6sync467 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_41 : ∀ j : Fin 75, suffixTest 9 41 j := by decide +kernel
private theorem d6sync468 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_42 : ∀ j : Fin 75, suffixTest 9 42 j := by decide +kernel
private theorem d6sync469 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_43 : ∀ j : Fin 75, suffixTest 9 43 j := by decide +kernel
private theorem d6sync470 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_44 : ∀ j : Fin 75, suffixTest 9 44 j := by decide +kernel
private theorem d6sync471 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_45 : ∀ j : Fin 75, suffixTest 9 45 j := by decide +kernel
private theorem d6sync472 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_46 : ∀ j : Fin 75, suffixTest 9 46 j := by decide +kernel
private theorem d6sync473 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_47 : ∀ j : Fin 75, suffixTest 9 47 j := by decide +kernel
private theorem d6sync474 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_48 : ∀ j : Fin 75, suffixTest 9 48 j := by decide +kernel
private theorem d6sync475 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_49 : ∀ j : Fin 75, suffixTest 9 49 j := by decide +kernel
private theorem d6sync476 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_50 : ∀ j : Fin 75, suffixTest 9 50 j := by decide +kernel
private theorem d6sync477 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_51 : ∀ j : Fin 75, suffixTest 9 51 j := by decide +kernel
private theorem d6sync478 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_52 : ∀ j : Fin 75, suffixTest 9 52 j := by decide +kernel
private theorem d6sync479 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_53 : ∀ j : Fin 75, suffixTest 9 53 j := by decide +kernel
private theorem d6sync480 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_54 : ∀ j : Fin 75, suffixTest 9 54 j := by decide +kernel
private theorem d6sync481 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_55 : ∀ j : Fin 75, suffixTest 9 55 j := by decide +kernel
private theorem d6sync482 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_56 : ∀ j : Fin 75, suffixTest 9 56 j := by decide +kernel
private theorem d6sync483 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_57 : ∀ j : Fin 75, suffixTest 9 57 j := by decide +kernel
private theorem d6sync484 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_58 : ∀ j : Fin 75, suffixTest 9 58 j := by decide +kernel
private theorem d6sync485 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_59 : ∀ j : Fin 75, suffixTest 9 59 j := by decide +kernel
private theorem d6sync486 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_60 : ∀ j : Fin 75, suffixTest 9 60 j := by decide +kernel
private theorem d6sync487 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_61 : ∀ j : Fin 75, suffixTest 9 61 j := by decide +kernel
private theorem d6sync488 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_62 : ∀ j : Fin 75, suffixTest 9 62 j := by decide +kernel
private theorem d6sync489 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_63 : ∀ j : Fin 75, suffixTest 9 63 j := by decide +kernel
private theorem d6sync490 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_64 : ∀ j : Fin 75, suffixTest 9 64 j := by decide +kernel
private theorem d6sync491 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_65 : ∀ j : Fin 75, suffixTest 9 65 j := by decide +kernel
private theorem d6sync492 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_66 : ∀ j : Fin 75, suffixTest 9 66 j := by decide +kernel
private theorem d6sync493 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_67 : ∀ j : Fin 75, suffixTest 9 67 j := by decide +kernel
private theorem d6sync494 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_68 : ∀ j : Fin 75, suffixTest 9 68 j := by decide +kernel
private theorem d6sync495 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_69 : ∀ j : Fin 75, suffixTest 9 69 j := by decide +kernel
private theorem d6sync496 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_70 : ∀ j : Fin 75, suffixTest 9 70 j := by decide +kernel
private theorem d6sync497 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_71 : ∀ j : Fin 75, suffixTest 9 71 j := by decide +kernel
private theorem d6sync498 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_72 : ∀ j : Fin 75, suffixTest 9 72 j := by decide +kernel
private theorem d6sync499 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_73 : ∀ j : Fin 75, suffixTest 9 73 j := by decide +kernel
private theorem d6sync500 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem suffix9_74 : ∀ j : Fin 75, suffixTest 9 74 j := by decide +kernel
private theorem d6sync501 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem suffix_bound (b : Fin 5) (i j : Fin 75) : suffixTest (maxBody b) i j := by
  fin_cases b
  · exact suffix_small_1 i j
  · exact suffix_small_5 i j
  · exact suffix_small_6 i j
  · exact suffix_small_7 i j
  · fin_cases i
    · exact suffix9_0 j
    · exact suffix9_1 j
    · exact suffix9_2 j
    · exact suffix9_3 j
    · exact suffix9_4 j
    · exact suffix9_5 j
    · exact suffix9_6 j
    · exact suffix9_7 j
    · exact suffix9_8 j
    · exact suffix9_9 j
    · exact suffix9_10 j
    · exact suffix9_11 j
    · exact suffix9_12 j
    · exact suffix9_13 j
    · exact suffix9_14 j
    · exact suffix9_15 j
    · exact suffix9_16 j
    · exact suffix9_17 j
    · exact suffix9_18 j
    · exact suffix9_19 j
    · exact suffix9_20 j
    · exact suffix9_21 j
    · exact suffix9_22 j
    · exact suffix9_23 j
    · exact suffix9_24 j
    · exact suffix9_25 j
    · exact suffix9_26 j
    · exact suffix9_27 j
    · exact suffix9_28 j
    · exact suffix9_29 j
    · exact suffix9_30 j
    · exact suffix9_31 j
    · exact suffix9_32 j
    · exact suffix9_33 j
    · exact suffix9_34 j
    · exact suffix9_35 j
    · exact suffix9_36 j
    · exact suffix9_37 j
    · exact suffix9_38 j
    · exact suffix9_39 j
    · exact suffix9_40 j
    · exact suffix9_41 j
    · exact suffix9_42 j
    · exact suffix9_43 j
    · exact suffix9_44 j
    · exact suffix9_45 j
    · exact suffix9_46 j
    · exact suffix9_47 j
    · exact suffix9_48 j
    · exact suffix9_49 j
    · exact suffix9_50 j
    · exact suffix9_51 j
    · exact suffix9_52 j
    · exact suffix9_53 j
    · exact suffix9_54 j
    · exact suffix9_55 j
    · exact suffix9_56 j
    · exact suffix9_57 j
    · exact suffix9_58 j
    · exact suffix9_59 j
    · exact suffix9_60 j
    · exact suffix9_61 j
    · exact suffix9_62 j
    · exact suffix9_63 j
    · exact suffix9_64 j
    · exact suffix9_65 j
    · exact suffix9_66 j
    · exact suffix9_67 j
    · exact suffix9_68 j
    · exact suffix9_69 j
    · exact suffix9_70 j
    · exact suffix9_71 j
    · exact suffix9_72 j
    · exact suffix9_73 j
    · exact suffix9_74 j
private theorem d6sync502 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem body_return_bound (a : Fin 10) (p C : List ℕ) (hC : C <:+: tails a)
    (hpre : p <+: C) (hsuf : p <:+ C) (hlen : p.length<C.length) :
    641*p.length≤679*(C.length-p.length) := by
  by_cases hp : p=[]
  · subst p
    simp
  have hpp : 0<p.length := List.length_pos_iff.mpr hp
  have aux (b : Fin 5) (hCC : C <:+: tails (maxBody b)) :
      641*p.length≤679*(C.length-p.length) := by
    have hbnd : (tails (maxBody b)).length<75 := by fin_cases b <;> decide +kernel
    obtain ⟨U,V,hUV⟩ := hCC
    obtain ⟨R,hR⟩ := hsuf
    have hRl : R.length=C.length-p.length := by
      have hh := congrArg List.length hR
      simp only [List.length_append] at hh
      omega
    have hU : U.length<75 := by
      have hh := congrArg List.length hUV
      simp only [List.length_append] at hh
      omega
    have hUR : U.length+R.length<75 := by
      have hh := congrArg List.length hUV
      have hhR := congrArg List.length hR
      simp only [List.length_append] at hh hhR
      omega
    let i : Fin 75 := ⟨U.length,hU⟩
    let j : Fin 75 := ⟨U.length+R.length,hUR⟩
    have hpos : i.val<j.val := by dsimp [i,j]; omega
    have hpi : p <+: (U++C++V).drop i.val := by
      simp only [i,List.append_assoc,List.drop_left]
      exact hpre.trans (List.prefix_append C V)
    have hpj : p <+: (U++C++V).drop j.val := by
      dsimp only [j]
      rw [←List.drop_drop,List.append_assoc,List.drop_left,←hR,
        List.append_assoc,List.drop_left]
      exact List.prefix_append p V
    have hlcp := common_prefix_length p _ _ hpi hpj
    rw [hUV] at hlcp
    have hcert := suffix_bound b i j hpos
    have hq : j.val-i.val=C.length-p.length := by dsimp [i,j]; omega
    rw [hq] at hcert
    exact (Nat.mul_le_mul_left 641 hlcp).trans hcert
  obtain ⟨b,hb⟩ := body_cover a
  exact aux b (hC.trans hb)
private theorem d6sync503 : True := True.intro
end

end D6.RichBodyUpper


namespace D6.RichFiniteUpper
open List D6.RichMarkedCode D6.RichParsing D6.RichImageEdges D6.RichLanguage
open D6.RichSourceData D6.RichGraphs D6.RichGraphModel D6.RichGraphBridge
open D6.RichCodeBranches D6.RichCandidateData D6.RichReturnTransport
open D6.RichFrames D6.RichHighGap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev tau := D6.RichCandidateData.tails
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev L := ImageLanguage L10 0 tau

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def graph2 (G : Graph) (BL BR : List ℕ) : Finset (ℕ×ℕ) :=
  G.biUnion (fun e => (nextSet BL e.1).product (nextSet BR e.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem mem_graph2 (G : Graph) (BL BR : List ℕ) (y z : ℕ) :
    (y,z) ∈ graph2 G BL BR ↔ ∃ a b : Fin 10,
      (a,b) ∈ G ∧ BL++[y] <+: tau a++[0] ∧ BR++[z] <+: tau b++[0] := by
  simp only [graph2,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a,b⟩,hab,hp⟩
    obtain ⟨hy,hz⟩ := Finset.mem_product.mp hp
    exact ⟨a,b,hab,(mem_nextSet BL a y).mp hy,(mem_nextSet BR b z).mp hz⟩
  · rintro ⟨a,b,hab,hy,hz⟩
    exact ⟨(a,b),hab,Finset.mem_product.mpr
      ⟨(mem_nextSet BL a y).mpr hy,(mem_nextSet BR b z).mpr hz⟩⟩
private theorem d6sync504 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem image_graph2 {p : List (Fin 10)} {G : Graph} (hG : HasGraph p G)
    (BL BR : List ℕ) (hBL : 0 ∉ BL) (hBR : 0 ∉ BR) (y z : ℕ) :
    Edge L (BL.reverse++code 0 tau p++BR) y z ↔ (y,z) ∈ graph2 G BL BR := by
  have he : BL.reverse++code 0 tau p++BR=BL.reverse++0::(sigma 0 tau p++BR) := by
    rw [code_tail]
    simp only [D6.RichImageEdges.sigma,List.cons_append,List.append_assoc]
  rw [he,image_edge_iff L10 (lang_factorial 0 r10) source10_left 0 tau no_zero tails_inj
    BL.reverse BR p (by simpa using hBL) hBR,mem_graph2]
  constructor
  · rintro ⟨a,b,hab,ha,hb⟩
    refine ⟨a,b,(hG a b).mp hab,?_,hb⟩
    simpa only [List.reverse_cons,List.reverse_append,List.reverse_reverse,tails_pal] using ha.reverse
  · rintro ⟨a,b,hab,ha,hb⟩
    refine ⟨a,b,(hG a b).mpr hab,?_,hb⟩
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,tails_pal] using ha.reverse
private theorem d6sync505 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem no_source00 : ¬([0,0] : List (Fin 10)) ∈ L10 := by
  intro h
  have he : Edge L10 [] 0 0 := by simpa [Edge] using h
  have hh := (graph_seed_empty 0 0).mp he
  have hn : (0,0) ∉ D6.RichGraphModel.star 0 := by decide +kernel
  exact hn hh
private theorem d6sync506 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem no_source101 : ¬([1,0,1] : List (Fin 10)) ∈ L10 := by
  intro h
  have he : Edge L10 (P 1) 1 1 := by simpa [P,code,Edge] using h
  have hh := (graph_P 1 (by omega) 1 1).mp he
  have hn : (1,1) ∉ D6.RichGraphModel.star 1 := by decide +kernel
  exact hn hh
private theorem d6sync507 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def badWords : List (List ℕ) :=
  [[1,0,1,0,1],[0,1,0,1,0],
   [0,1,0,1,1,0,1,0,1,1,0,1,0],
   [0,1,0,1,1,0,1,0,1,0,1,1,0,1,0]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem no_bad (C : List ℕ) (hCL : C ∈ L) : C ∉ badWords := by
  intro h
  simp only [badWords,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨a,b,hab,ha,hb⟩ := D6.RichCodedStructure.factor_context [1] [1] [0]
      (by decide) (by decide) (by change ([1,0,1,0,1] : List ℕ) ∈ L; exact hCL)
    have haa : a=0 ∨ a=1 := by
      have hh : ∀ a : Fin 10, [1] <:+ tau a → a=0 ∨ a=1 := by decide +kernel
      exact hh a ha
    have hbb : b=0 ∨ b=1 := by
      have hh : ∀ b : Fin 10, [1] <+: tau b → b=0 ∨ b=1 := by decide +kernel
      exact hh b hb
    have hG := (graph_P 1 (by omega) a b).mp (by simpa [P,code] using hab)
    have hn : ∀ a b : Fin 10, (a=0 ∨ a=1) → (b=0 ∨ b=1) →
        (a,b) ∉ D6.RichGraphModel.star 1 := by decide +kernel
    exact hn a b haa hbb hG
  · have hh : code 0 tau ([0,0] : List (Fin 10)) ∈ L := by
      change ([0,1,0,1,0] : List ℕ) ∈ L; exact hCL
    exact no_source00 (code_member_reflect L10 (lang_factorial 0 r10) 0 tau no_zero tails_inj _ hh)
  · have hh : code 0 tau ([0,1,0,1,0] : List (Fin 10)) ∈ L := by
      change ([0,1,0,1,1,0,1,0,1,1,0,1,0] : List ℕ) ∈ L; exact hCL
    have hD := code_member_reflect L10 (lang_factorial 0 r10) 0 tau no_zero tails_inj _ hh
    exact no_source101 (lang_factorial 0 r10 _ hD _ (by decide +kernel))
  · have hh : code 0 tau ([0,1,0,0,1,0] : List (Fin 10)) ∈ L := by
      change ([0,1,0,1,1,0,1,0,1,0,1,1,0,1,0] : List ℕ) ∈ L; exact hCL
    have hD := code_member_reflect L10 (lang_factorial 0 r10) 0 tau no_zero tails_inj _ hh
    exact no_source00 (lang_factorial 0 r10 _ hD _ (by decide +kernel))
private theorem d6sync508 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def finiteWord (c i j : Fin 8) : List ℕ :=
  (fragment i).reverse++code 0 tau (P c.val)++fragment j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_0 : List ℕ := [0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_1 : List ℕ := [0, 1]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_2 : List ℕ := [0, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_3 : List ℕ := [1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_4 : List ℕ := [2, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_5 : List ℕ := [0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_6 : List ℕ := [0, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_7 : List ℕ := [1, 0, 1]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_8 : List ℕ := [2, 2, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_9 : List ℕ := [0, 1, 0, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_10 : List ℕ := [2, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_11 : List ℕ := [0, 1, 0, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_12 : List ℕ := [0, 2, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_13 : List ℕ := [2, 2, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_14 : List ℕ := [2, 3, 2, 2, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_15 : List ℕ := [0, 1, 0, 2, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_16 : List ℕ := [2, 3, 2, 2, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_17 : List ℕ := [0, 1, 0, 1, 1, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_18 : List ℕ := [0, 1, 0, 1, 1, 0, 1, 0, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_19 : List ℕ := [2, 0, 1, 0, 1, 1, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_20 : List ℕ := [0, 1, 0, 1, 1, 0, 1, 0, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_21 : List ℕ := [0, 2, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_22 : List ℕ := [2, 2, 0, 1, 0, 1, 1, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_23 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 2, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_24 : List ℕ := [0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_25 : List ℕ := [0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_26 : List ℕ := [2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_27 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_28 : List ℕ := [0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_29 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_30 : List ℕ := [2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_31 : List ℕ := [0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_32 : List ℕ := [2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_33 : List ℕ := [2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_34 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_35 : List ℕ := [0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_36 : List ℕ := [2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_37 : List ℕ := [2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_38 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_39 : List ℕ := [0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_40 : List ℕ := [2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_41 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_42 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_43 : List ℕ := [2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_44 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_45 : List ℕ := [2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_46 : List ℕ := [0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_47 : List ℕ := [2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_48 : List ℕ := [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_49 : List ℕ := [2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_50 : List ℕ := [0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_51 : List ℕ := [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_52 : List ℕ := [2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_53 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_54 : List ℕ := [0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_55 : List ℕ := [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_56 : List ℕ := [2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_57 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_58 : List ℕ := [2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_59 : List ℕ := [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_60 : List ℕ := [2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_61 : List ℕ := [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_62 : List ℕ := [2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_63 : List ℕ := [2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_64 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_65 : List ℕ := [2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_66 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_67 : List ℕ := [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_68 : List ℕ := [2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_69 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_70 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_71 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_72 : List ℕ := [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_73 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_74 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_75 : List ℕ := [2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def finiteRow_76 : List ℕ := [2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 2, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 4, 2, 3, 2, 3, 3, 2, 3, 2, 4, 2, 3, 2, 3, 3, 2, 3, 2, 2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def wordRow : Fin 77 → List ℕ := ![finiteRow_0, finiteRow_1, finiteRow_2, finiteRow_3, finiteRow_4, finiteRow_5, finiteRow_6, finiteRow_7, finiteRow_8, finiteRow_9, finiteRow_10, finiteRow_11, finiteRow_12, finiteRow_13, finiteRow_14, finiteRow_15, finiteRow_16, finiteRow_17, finiteRow_18, finiteRow_19, finiteRow_20, finiteRow_21, finiteRow_22, finiteRow_23, finiteRow_24, finiteRow_25, finiteRow_26, finiteRow_27, finiteRow_28, finiteRow_29, finiteRow_30, finiteRow_31, finiteRow_32, finiteRow_33, finiteRow_34, finiteRow_35, finiteRow_36, finiteRow_37, finiteRow_38, finiteRow_39, finiteRow_40, finiteRow_41, finiteRow_42, finiteRow_43, finiteRow_44, finiteRow_45, finiteRow_46, finiteRow_47, finiteRow_48, finiteRow_49, finiteRow_50, finiteRow_51, finiteRow_52, finiteRow_53, finiteRow_54, finiteRow_55, finiteRow_56, finiteRow_57, finiteRow_58, finiteRow_59, finiteRow_60, finiteRow_61, finiteRow_62, finiteRow_63, finiteRow_64, finiteRow_65, finiteRow_66, finiteRow_67, finiteRow_68, finiteRow_69, finiteRow_70, finiteRow_71, finiteRow_72, finiteRow_73, finiteRow_74, finiteRow_75, finiteRow_76]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def coverIndex : Fin 8 → Fin 8 → Fin 8 → Fin 77 := ![![![0, 1, 2, 6, 12, 21, 31, 46], ![3, 7, 0, 0, 0, 0, 0, 0], ![4, 0, 0, 0, 0, 0, 0, 0], ![8, 0, 0, 0, 0, 0, 0, 0], ![14, 0, 0, 0, 0, 0, 0, 0], ![23, 0, 0, 0, 0, 0, 0, 0], ![34, 0, 0, 0, 0, 0, 0, 0], ![48, 0, 0, 0, 0, 0, 0, 0]], ![![5, 0, 9, 11, 15, 25, 35, 50], ![0, 0, 0, 0, 0, 0, 0, 0], ![10, 0, 0, 0, 0, 0, 0, 0], ![13, 0, 0, 0, 0, 0, 0, 0], ![16, 0, 0, 0, 0, 0, 0, 0], ![27, 0, 0, 0, 0, 0, 0, 0], ![38, 0, 0, 0, 0, 0, 0, 0], ![51, 0, 0, 0, 0, 0, 0, 0]], ![![17, 0, 18, 20, 24, 28, 39, 54], ![0, 0, 0, 0, 0, 0, 0, 0], ![19, 0, 0, 0, 0, 0, 0, 0], ![22, 0, 0, 0, 0, 0, 0, 0], ![26, 0, 0, 0, 0, 0, 0, 0], ![29, 0, 0, 0, 0, 0, 0, 0], ![42, 0, 0, 0, 0, 0, 0, 0], ![55, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 30, 32, 36, 40, 43, 58], ![0, 0, 33, 0, 0, 0, 0, 0], ![0, 0, 37, 0, 0, 0, 0, 0], ![0, 0, 41, 0, 0, 0, 0, 0], ![0, 0, 44, 0, 0, 0, 0, 0], ![0, 0, 59, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 45, 47, 52, 56, 60], ![0, 0, 0, 49, 0, 0, 0, 0], ![0, 0, 0, 53, 0, 0, 0, 0], ![0, 0, 0, 57, 0, 0, 0, 0], ![0, 0, 0, 61, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 62, 63, 65, 68], ![0, 0, 0, 0, 64, 0, 0, 0], ![0, 0, 0, 0, 66, 0, 0, 0], ![0, 0, 0, 0, 67, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 69, 70, 73], ![0, 0, 0, 0, 0, 71, 0, 0], ![0, 0, 0, 0, 0, 72, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 74, 76], ![0, 0, 0, 0, 0, 0, 75, 0]]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem cover_checked : ∀ c i j : Fin 8,
    codedBisp (graph2 (D6.RichGraphModel.star c.castSucc) (fragment i) (fragment j))=true →
      finiteWord c i j=wordRow (coverIndex c i j) := by
  intro c
  fin_cases c <;> decide +kernel
private theorem d6sync509 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem finite_covered : ∀ c i j : Fin 8,
    codedBisp (graph2 (D6.RichGraphModel.star c.castSucc) (fragment i) (fragment j))=true →
      ∃ k : Fin 77, finiteWord c i j=wordRow k := by
  intro c i j h
  exact ⟨coverIndex c i j,cover_checked c i j h⟩
private theorem d6sync510 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def periodTest (p : List ℕ) : Prop := ∀ q : Fin p.length, 0<q.val →
  p <+: p.take q.val++p → 641*p.length≤679*q.val ∨ p.take q.val++p ∈ badWords

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
instance (p : List ℕ) : Decidable (periodTest p) := by
  unfold periodTest
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem prefix_repeat_iff (p : List ℕ) (q : ℕ) :
    p <+: p.take q++p ↔ p.drop q <+: p := by
  constructor
  · intro hp
    apply (List.prefix_self_append_iff (l₃ := p.take q)).mp
    simpa only [List.take_append_drop] using hp
  · intro hp
    have hh : p.take q++p.drop q <+: p.take q++p :=
      List.prefix_self_append_iff.mpr hp
    simpa only [List.take_append_drop] using hh
private theorem d6sync511 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def fastPeriodTest (p : List ℕ) : Prop := ∀ q : Fin p.length, 0<q.val →
  641*p.length≤679*q.val ∨ (p.drop q.val).isPrefixOf p=false ∨
    p.take q.val++p ∈ badWords

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
instance (p : List ℕ) : Decidable (fastPeriodTest p) := by
  unfold fastPeriodTest
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem fastPeriod_sound (p : List ℕ) (h : fastPeriodTest p) : periodTest p := by
  intro q hq hp
  rcases h q hq with hb | hf | hbad
  · exact Or.inl hb
  · have ht : (p.drop q.val).isPrefixOf p=true :=
      List.isPrefixOf_iff_prefix.mpr ((prefix_repeat_iff p q.val).mp hp)
    simp only [hf, Bool.false_eq_true] at ht
  · exact Or.inr hbad
private theorem d6sync512 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_0 : fastPeriodTest finiteRow_0 := by decide +kernel
private theorem d6sync513 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_1 : fastPeriodTest finiteRow_1 := by decide +kernel
private theorem d6sync514 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_2 : fastPeriodTest finiteRow_2 := by decide +kernel
private theorem d6sync515 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_3 : fastPeriodTest finiteRow_3 := by decide +kernel
private theorem d6sync516 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_4 : fastPeriodTest finiteRow_4 := by decide +kernel
private theorem d6sync517 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_5 : fastPeriodTest finiteRow_5 := by decide +kernel
private theorem d6sync518 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_6 : fastPeriodTest finiteRow_6 := by decide +kernel
private theorem d6sync519 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_7 : fastPeriodTest finiteRow_7 := by decide +kernel
private theorem d6sync520 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_8 : fastPeriodTest finiteRow_8 := by decide +kernel
private theorem d6sync521 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_9 : fastPeriodTest finiteRow_9 := by decide +kernel
private theorem d6sync522 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_10 : fastPeriodTest finiteRow_10 := by decide +kernel
private theorem d6sync523 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_11 : fastPeriodTest finiteRow_11 := by decide +kernel
private theorem d6sync524 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_12 : fastPeriodTest finiteRow_12 := by decide +kernel
private theorem d6sync525 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_13 : fastPeriodTest finiteRow_13 := by decide +kernel
private theorem d6sync526 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_14 : fastPeriodTest finiteRow_14 := by decide +kernel
private theorem d6sync527 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_15 : fastPeriodTest finiteRow_15 := by decide +kernel
private theorem d6sync528 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_16 : fastPeriodTest finiteRow_16 := by decide +kernel
private theorem d6sync529 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_17 : fastPeriodTest finiteRow_17 := by decide +kernel
private theorem d6sync530 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_18 : fastPeriodTest finiteRow_18 := by decide +kernel
private theorem d6sync531 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_19 : fastPeriodTest finiteRow_19 := by decide +kernel
private theorem d6sync532 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_20 : fastPeriodTest finiteRow_20 := by decide +kernel
private theorem d6sync533 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_21 : fastPeriodTest finiteRow_21 := by decide +kernel
private theorem d6sync534 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_22 : fastPeriodTest finiteRow_22 := by decide +kernel
private theorem d6sync535 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_23 : fastPeriodTest finiteRow_23 := by decide +kernel
private theorem d6sync536 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_24 : fastPeriodTest finiteRow_24 := by decide +kernel
private theorem d6sync537 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_25 : fastPeriodTest finiteRow_25 := by decide +kernel
private theorem d6sync538 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_26 : fastPeriodTest finiteRow_26 := by decide +kernel
private theorem d6sync539 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_27 : fastPeriodTest finiteRow_27 := by decide +kernel
private theorem d6sync540 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_28 : fastPeriodTest finiteRow_28 := by decide +kernel
private theorem d6sync541 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_29 : fastPeriodTest finiteRow_29 := by decide +kernel
private theorem d6sync542 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_30 : fastPeriodTest finiteRow_30 := by decide +kernel
private theorem d6sync543 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_31 : fastPeriodTest finiteRow_31 := by decide +kernel
private theorem d6sync544 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_32 : fastPeriodTest finiteRow_32 := by decide +kernel
private theorem d6sync545 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_33 : fastPeriodTest finiteRow_33 := by decide +kernel
private theorem d6sync546 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_34 : fastPeriodTest finiteRow_34 := by decide +kernel
private theorem d6sync547 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_35 : fastPeriodTest finiteRow_35 := by decide +kernel
private theorem d6sync548 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_36 : fastPeriodTest finiteRow_36 := by decide +kernel
private theorem d6sync549 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_37 : fastPeriodTest finiteRow_37 := by decide +kernel
private theorem d6sync550 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_38 : fastPeriodTest finiteRow_38 := by decide +kernel
private theorem d6sync551 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_39 : fastPeriodTest finiteRow_39 := by decide +kernel
private theorem d6sync552 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_40 : fastPeriodTest finiteRow_40 := by decide +kernel
private theorem d6sync553 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_41 : fastPeriodTest finiteRow_41 := by decide +kernel
private theorem d6sync554 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_42 : fastPeriodTest finiteRow_42 := by decide +kernel
private theorem d6sync555 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_43 : fastPeriodTest finiteRow_43 := by decide +kernel
private theorem d6sync556 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_44 : fastPeriodTest finiteRow_44 := by decide +kernel
private theorem d6sync557 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_45 : fastPeriodTest finiteRow_45 := by decide +kernel
private theorem d6sync558 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_46 : fastPeriodTest finiteRow_46 := by decide +kernel
private theorem d6sync559 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_47 : fastPeriodTest finiteRow_47 := by decide +kernel
private theorem d6sync560 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_48 : fastPeriodTest finiteRow_48 := by decide +kernel
private theorem d6sync561 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_49 : fastPeriodTest finiteRow_49 := by decide +kernel
private theorem d6sync562 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_50 : fastPeriodTest finiteRow_50 := by decide +kernel
private theorem d6sync563 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_51 : fastPeriodTest finiteRow_51 := by decide +kernel
private theorem d6sync564 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_52 : fastPeriodTest finiteRow_52 := by decide +kernel
private theorem d6sync565 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_53 : fastPeriodTest finiteRow_53 := by decide +kernel
private theorem d6sync566 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_54 : fastPeriodTest finiteRow_54 := by decide +kernel
private theorem d6sync567 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_55 : fastPeriodTest finiteRow_55 := by decide +kernel
private theorem d6sync568 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_56 : fastPeriodTest finiteRow_56 := by decide +kernel
private theorem d6sync569 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_57 : fastPeriodTest finiteRow_57 := by decide +kernel
private theorem d6sync570 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_58 : fastPeriodTest finiteRow_58 := by decide +kernel
private theorem d6sync571 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_59 : fastPeriodTest finiteRow_59 := by decide +kernel
private theorem d6sync572 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_60 : fastPeriodTest finiteRow_60 := by decide +kernel
private theorem d6sync573 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_61 : fastPeriodTest finiteRow_61 := by decide +kernel
private theorem d6sync574 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_62 : fastPeriodTest finiteRow_62 := by decide +kernel
private theorem d6sync575 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_63 : fastPeriodTest finiteRow_63 := by decide +kernel
private theorem d6sync576 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_64 : fastPeriodTest finiteRow_64 := by decide +kernel
private theorem d6sync577 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_65 : fastPeriodTest finiteRow_65 := by decide +kernel
private theorem d6sync578 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_66 : fastPeriodTest finiteRow_66 := by decide +kernel
private theorem d6sync579 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_67 : fastPeriodTest finiteRow_67 := by decide +kernel
private theorem d6sync580 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_68 : fastPeriodTest finiteRow_68 := by decide +kernel
private theorem d6sync581 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_69 : fastPeriodTest finiteRow_69 := by decide +kernel
private theorem d6sync582 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_70 : fastPeriodTest finiteRow_70 := by decide +kernel
private theorem d6sync583 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_71 : fastPeriodTest finiteRow_71 := by decide +kernel
private theorem d6sync584 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_72 : fastPeriodTest finiteRow_72 := by decide +kernel
private theorem d6sync585 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_73 : fastPeriodTest finiteRow_73 := by decide +kernel
private theorem d6sync586 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_74 : fastPeriodTest finiteRow_74 := by decide +kernel
private theorem d6sync587 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_75 : fastPeriodTest finiteRow_75 := by decide +kernel
private theorem d6sync588 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem period_76 : fastPeriodTest finiteRow_76 := by decide +kernel
private theorem d6sync589 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem word_fast_period (k : Fin 77) : fastPeriodTest (wordRow k) := by
  fin_cases k
  · exact period_0
  · exact period_1
  · exact period_2
  · exact period_3
  · exact period_4
  · exact period_5
  · exact period_6
  · exact period_7
  · exact period_8
  · exact period_9
  · exact period_10
  · exact period_11
  · exact period_12
  · exact period_13
  · exact period_14
  · exact period_15
  · exact period_16
  · exact period_17
  · exact period_18
  · exact period_19
  · exact period_20
  · exact period_21
  · exact period_22
  · exact period_23
  · exact period_24
  · exact period_25
  · exact period_26
  · exact period_27
  · exact period_28
  · exact period_29
  · exact period_30
  · exact period_31
  · exact period_32
  · exact period_33
  · exact period_34
  · exact period_35
  · exact period_36
  · exact period_37
  · exact period_38
  · exact period_39
  · exact period_40
  · exact period_41
  · exact period_42
  · exact period_43
  · exact period_44
  · exact period_45
  · exact period_46
  · exact period_47
  · exact period_48
  · exact period_49
  · exact period_50
  · exact period_51
  · exact period_52
  · exact period_53
  · exact period_54
  · exact period_55
  · exact period_56
  · exact period_57
  · exact period_58
  · exact period_59
  · exact period_60
  · exact period_61
  · exact period_62
  · exact period_63
  · exact period_64
  · exact period_65
  · exact period_66
  · exact period_67
  · exact period_68
  · exact period_69
  · exact period_70
  · exact period_71
  · exact period_72
  · exact period_73
  · exact period_74
  · exact period_75
  · exact period_76
private theorem d6sync590 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem word_period (k : Fin 77) : periodTest (wordRow k) :=
  fastPeriod_sound _ (word_fast_period k)
private theorem d6sync591 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem overlap_form (p C : List ℕ) (hpre : p <+: C) (hsuf : p <:+ C)
    (hlen : p.length<C.length) (hq : C.length-p.length<p.length) :
    C=p.take (C.length-p.length)++p := by
  obtain ⟨U,hU⟩ := hsuf
  have hUl : U.length=C.length-p.length := by
    have hh := congrArg List.length hU
    simp only [List.length_append] at hh
    omega
  have hUp : U <+: p := List.prefix_of_prefix_length_le (List.prefix_append U p)
    (hU ▸ hpre) (by omega)
  have he := List.prefix_iff_eq_take.mp hUp
  calc
    C=U++p := hU.symm
    _=p.take U.length++p := congrArg (fun v => v++p) he
    _=p.take (C.length-p.length)++p := by rw [hUl]
private theorem d6sync592 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem finite_return_bound (c i j : Fin 8) (hb : Bispecial L (finiteWord c i j))
    (C : List ℕ) (hCL : C ∈ L) (hpre : finiteWord c i j <+: C)
    (hsuf : finiteWord c i j <:+ C) (hlen : (finiteWord c i j).length<C.length) :
    641*(finiteWord c i j).length≤679*(C.length-(finiteWord c i j).length) := by
  have hG := image_graph2 (graph_P c.val (by omega)) (fragment i) (fragment j)
    (fragment_free i) (fragment_free j)
  have hbs := (D6.RichCodeBranches.semantic_bisp hG).mp hb
  obtain ⟨k,hk⟩ := finite_covered c i j hbs
  by_cases hq : C.length-(finiteWord c i j).length<(finiteWord c i j).length
  · let q := C.length-(finiteWord c i j).length
    have he := overlap_form _ C hpre hsuf hlen hq
    have hp : 0<q := by dsimp [q]; omega
    have hqk : q<(wordRow k).length := by simpa only [q,←hk] using hq
    have heC : C=(wordRow k).take q++wordRow k :=
      he.trans (congrArg (fun p : List ℕ => p.take q++p) hk)
    have hpref : wordRow k <+: (wordRow k).take q++wordRow k := by
      rw [←heC]
      exact hk ▸ hpre
    have hh := word_period k ⟨q,hqk⟩ hp hpref
    rcases hh with hineq | hbad
    · change 641*(wordRow k).length≤679*q at hineq
      have hlenEq := congrArg List.length hk
      simpa only [q,←hlenEq] using hineq
    · change (wordRow k).take q++wordRow k ∈ badWords at hbad
      exact False.elim (no_bad C hCL (heC.symm ▸ hbad))
  · omega
private theorem d6sync593 : True := True.intro
end

end D6.RichFiniteUpper


namespace D6.RichAllUpper
open List D6.RichMarkedCode D6.RichParsing D6.RichImageEdges D6.RichLanguage
open D6.RichSourceData D6.RichGraphs D6.RichGraphModel D6.RichGraphBridge
open D6.RichCodeBranches D6.RichCandidateData D6.RichReturnTransport

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev tau := D6.RichCandidateData.tails
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev L := ImageLanguage L10 0 tau

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem bispecial_return_bound (p C : List ℕ) (hb : Bispecial L p) (hCL : C ∈ L)
    (hpre : p <+: C) (hsuf : p <:+ C) (hlen : p.length<C.length) :
    641*p.length≤679*(C.length-p.length) := by
  by_cases hz : 0 ∈ p
  · have hpL := D6.RichCodedStructure.factorial C hCL p hpre.isInfix
    obtain ⟨x,v,B,hx,hB,he⟩ := image_parse L10 0 tau no_zero p hpL hz
    have hec : p=x++code 0 tau v++B := by
      rw [code_tail]
      simpa only [D6.RichImageEdges.sigma,List.cons_append,List.append_assoc] using he
    have hbv : Bispecial L10 v := image_bispecial_parent L10 (lang_factorial 0 r10)
      source10_left 0 tau no_zero tails_inj x B v hx hB (he ▸ hb)
    rcases D6.RichSeedFamilies.classify v hbv with ⟨c,rfl⟩ | ⟨s,n,rfl⟩
    · have edge (y z : ℕ) (hh : Edge L p y z) :=
        (image_edge_iff L10 (lang_factorial 0 r10) source10_left 0 tau no_zero tails_inj
          x B (D6.RichHighGap.P c.val) hx hB y z).mp (he ▸ hh)
      obtain ⟨y,y',z,z',hyy,h₁,h₂⟩ := hb.1
      obtain ⟨a,b,hab,ha,hb₁⟩ := edge y z h₁
      obtain ⟨a',b',hab',ha',hb₂⟩ := edge y' z' h₂
      obtain ⟨i,hi⟩ := suffix_branch x a a' y y' hyy ha ha'
      obtain ⟨u,u',w,w',hww,h₃,h₄⟩ := hb.2
      obtain ⟨d,e,hde,hd,he₁⟩ := edge u w h₃
      obtain ⟨d',e',hde',hd',he₂⟩ := edge u' w' h₄
      obtain ⟨j,hj⟩ := prefix_branch B e e' w w' hww he₁ he₂
      have hp : p=D6.RichFiniteUpper.finiteWord c i j := by
        simpa only [D6.RichFiniteUpper.finiteWord,hi,hj] using hec
      have hh := D6.RichFiniteUpper.finite_return_bound c i j (hp ▸ hb) C hCL
        (hp ▸ hpre) (hp ▸ hsuf) (hp ▸ hlen)
      simpa only [←hp] using hh
    · have hh := D6.RichCornerUpper.chain_return_bound s n x B C hx hB
        (hec ▸ hb) hCL (hec ▸ hpre) (hec ▸ hsuf) (hec ▸ hlen)
      simpa only [←hec] using hh
  · by_cases hq : C.length-p.length<p.length
    · have he := D6.RichFiniteUpper.overlap_form p C hpre hsuf hlen hq
      have hfree : 0 ∉ C := by
        rw [he]
        intro h
        rcases List.mem_append.mp h with h | h
        · exact hz ((List.take_prefix _ _).subset h)
        · exact hz h
      obtain ⟨u,hu,hCu⟩ := hCL
      rcases infix_body_of_free 0 tau hfree u hCu with he | ⟨a,ha,hCa⟩
      · subst C
        simp at hlen
      · exact D6.RichBodyUpper.body_return_bound a p C hCa hpre hsuf hlen
    · omega
private theorem d6sync594 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem sigma_length (v : List (Fin 10)) : v.length≤(sigma 0 tau v).length := by
  induction v with
  | nil => simp [sigma]
  | cons a v ih =>
    simp only [D6.RichImageEdges.sigma_cons,List.length_cons,List.length_append,List.length_singleton]
    omega
private theorem d6sync595 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem chain_length (n : ℕ) : n+1≤(D6.RichSeedFamilies.chain 0 n).length := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have hh := D6.RichGraphs.child_longer (D6.RichSeedFamilies.chain 0 n)
      (decide (D6.RichSeedFamilies.st (D6.RichSeedFamilies.aSeed 0) n=8))
      (decide (D6.RichSeedFamilies.st (D6.RichSeedFamilies.bSeed 0) n=8))
    change n+1+1≤(D6.RichGraphs.child (D6.RichSeedFamilies.chain 0 n) _ _).length
    omega
private theorem d6sync596 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem corner_coded_data : ∀ a : Fin 9,
    (0 : ℕ) ∉ cp a.castSucc 9 ∧
    codedBisp (codedGraph (corner a a 3) (cp a.castSucc 9))=true := by
  intro a
  fin_cases a <;> decide +kernel
private theorem d6sync597 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem padded_length_bridge (n V S A B : ℕ) (hv : n+1≤V) (hs : V≤S) :
    n≤A+(S+1)+B := by omega
private theorem d6PaddedBridgeSync : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem right_extensions_bridge (K : Set (List ℕ))
    (hfac : ∀ w ∈ K, ∀ v, v <:+: w → v ∈ K)
    (p : List ℕ) (hb : Bispecial K p) :
    ∃ b b' : ℕ, b≠b' ∧ p++[b] ∈ K ∧ p++[b'] ∈ K := by
  obtain ⟨a,a',b,b',hne,h₁,h₂⟩ := hb.2
  refine ⟨b,b',hne,?_,?_⟩
  · exact hfac (a::(p++[b])) h₁ (p++[b]) (List.suffix_cons a (p++[b])).isInfix
  · exact hfac (a'::(p++[b'])) h₂ (p++[b']) (List.suffix_cons a' (p++[b'])).isInfix
private theorem d6RightBridgeSync : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ninth_length_bridge (n V S : ℕ) (hv : 9*n+1≤V) (hs : V≤S) :
    n≤S+1 := by omega
private theorem d6NinthBridgeSync : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem long_right_special (n : ℕ) : ∃ p : List ℕ, n≤p.length ∧
    ∃ a b : ℕ, a≠b ∧ p++[a] ∈ L ∧ p++[b] ∈ L := by
  let v := D6.RichSeedFamilies.chain 0 (9*n)
  let p := code 0 tau v
  have hstate : D6.RichSeedFamilies.st 0 (9*n)=(0 : Fin 9) := by
    apply Fin.ext
    simp [D6.RichSeedFamilies.st,Nat.mul_mod]
  have hG : HasGraph v (corner 0 0 3) := by
    have h := D6.RichSeedFamilies.chain_graph 0 (9*n)
    change HasGraph v (corner (D6.RichSeedFamilies.st 0 (9*n))
      (D6.RichSeedFamilies.st 0 (9*n)) 3) at h
    simpa only [hstate] using h
  have hdata := corner_coded_data (0 : Fin 9)
  have hb : Bispecial L p := by
    have hg := (D6.RichCodeBranches.semantic_bisp
      (image_pal_graph hG [] (by simp))).mpr hdata.2
    simpa only [List.reverse_nil,List.nil_append,List.append_nil] using hg
  have hlen : n≤p.length := by
    have hv : 9*n+1≤v.length := chain_length (9*n)
    have hs := sigma_length v
    simp only [p,code_tail,List.length_cons]
    dsimp only [D6.RichImageEdges.sigma] at hs
    exact ninth_length_bridge n v.length _ hv hs
  refine ⟨p,hlen,?_⟩
  exact right_extensions_bridge L D6.RichCodedStructure.factorial p hb
private theorem d6sync598 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem language_period_bound : ∀ w ∈ L, ∀ p : ℕ, 0<p →
    D6.RichPeriodic.Periodic w p → 641*w.length≤1320*p := by
  apply D6.RichPeriodic.finite_exponent_bound L D6.RichCodedStructure.factorial
    D6.RichCodedStructure.biextendible
  · exact D6.RichPeriodic.bounded_periods L D6.RichUniform10.coded_uniform long_right_special
  · exact bispecial_return_bound
private theorem d6sync599 : True := True.intro
end

end D6.RichAllUpper


namespace D6.RichSubstitution
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def substitution (d i : ℕ) : List ℕ :=
  if i + 1 < d then [0, i + 1] else [0, d - 1, d - 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def iterateFromZero (d : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => (iterateFromZero d k).flatMap (substitution d)


end D6.RichSubstitution


namespace D6.RichEmbedding
open List D6.RichMarkedCode D6.RichImageEdges D6.RichLanguage D6.RichSourceData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def phi (u : List (Fin 9)) : List (Fin 9) := u.flatMap (fun a => (0 : Fin 9)::r9 a)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def phiIter : ℕ → List (Fin 9) → List (Fin 9)
  | 0,u => u
  | n+1,u => phi (phiIter n u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem phiIter_comp (n m : ℕ) (u : List (Fin 9)) :
    phiIter (n+m) u=phiIter n (phiIter m u) := by
  induction n with
  | zero => simp [phiIter]
  | succ n ih => simp only [Nat.succ_add,phiIter,ih]
private theorem d6sync600 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem phiIter_infix (n : ℕ) {u v : List (Fin 9)} (h : u <:+: v) :
    phiIter n u <:+: phiIter n v := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.flatMap (fun a => (0 : Fin 9)::r9 a)
private theorem d6sync601 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem phi_reverse (u : List (Fin 9)) : (phi u).reverse=sigma 0 r9 u.reverse := by
  rw [phi,List.reverse_flatMap]
  unfold sigma
  apply List.flatMap_congr
  intro a ha
  simp [Function.comp_def,r9_pal]
private theorem d6sync602 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem phiIter_reverse (n : ℕ) (u : List (Fin 9)) :
    (phiIter n u).reverse=iter 0 r9 n u.reverse := by
  induction n with
  | zero => rfl
  | succ n ih => rw [phiIter,phi_reverse,ih]; rfl
private theorem d6sync603 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem cover : ∀ a : Fin 9, a ∈ phiIter 8 [0] := by decide +kernel
private theorem d6sync604 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem source_image (a : Fin 9) :
    ((0 : Fin 9)::r9 a).map Fin.val=D6.RichSubstitution.substitution 9 a.val := by
  fin_cases a <;> rfl
private theorem d6sync605 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem phi_map (u : List (Fin 9)) :
    (phi u).map Fin.val=(u.map Fin.val).flatMap (D6.RichSubstitution.substitution 9) := by
  simp only [phi,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro a ha
  exact source_image a
private theorem d6sync606 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem phiIter_map (n : ℕ) : (phiIter n [0]).map Fin.val=
    D6.RichSubstitution.iterateFromZero 9 n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [phiIter,phi_map,ih]; rfl
private theorem d6sync607 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem lang_prefix_infix (v : List (Fin 9)) (hv : v ∈ lang 0 r9) :
    ∃ k : ℕ, v.map Fin.val <:+: D6.RichSubstitution.iterateFromZero 9 k := by
  obtain ⟨n,a,hrev⟩ := lang_reversal 0 r9 source9_left r9_pal v hv
  have he : (iter 0 r9 n [a]).reverse=phiIter n [a] := by
    have hh := congrArg List.reverse (phiIter_reverse n [a])
    simpa using hh.symm
  have hh : v <:+: phiIter n [a] := by
    simpa only [List.reverse_reverse,he] using hrev.reverse
  have hcov : [a] <:+: phiIter 8 [0] := by
    obtain ⟨p,q,h⟩ := List.mem_iff_append.mp (cover a)
    exact ⟨p,q,by simpa using h.symm⟩
  have hi : phiIter n [a] <:+: phiIter (n+8) [0] := by
    rw [phiIter_comp]
    exact phiIter_infix n hcov
  refine ⟨n+8,?_⟩
  rw [←phiIter_map]
  exact (hh.trans hi).map Fin.val
private theorem d6sync608 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem factor_of_prefix {α : Type*} (u : ℕ → α) (z v : List α)
    (hz : List.ofFn (fun j : Fin z.length => u j.val)=z) (hv : v <:+: z) :
    ∃ i : ℕ, List.ofFn (fun j : Fin v.length => u (i+j.val))=v := by
  obtain ⟨p,q,h⟩ := hv
  refine ⟨p.length,?_⟩
  apply List.ext_getElem
  · simp
  · intro j hj hj'
    have hlt : p.length+j<z.length := by
      have hh := congrArg List.length h
      simp only [List.length_append] at hh
      omega
    have he := congrArg (fun l : List α => l[p.length+j]?) hz
    rw [List.getElem?_ofFn,dif_pos hlt] at he
    change some (u (p.length+j))=z[p.length+j]? at he
    rw [←h,List.append_assoc,List.getElem?_append_right (by omega : p.length≤p.length+j),
      Nat.add_sub_cancel_left,List.getElem?_append_left hj',List.getElem?_eq_getElem hj'] at he
    simpa only [List.getElem_ofFn] using Option.some.inj he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem actual_factor (u : ℕ → ℕ)
    (hu : ∀ k, List.ofFn (fun j : Fin (D6.RichSubstitution.iterateFromZero 9 k).length => u j.val)=
      D6.RichSubstitution.iterateFromZero 9 k)
    (v : List (Fin 9)) (hv : v ∈ lang 0 r9) :
    ∃ i : ℕ, List.ofFn (fun j : Fin v.length => u (i+j.val))=v.map Fin.val := by
  obtain ⟨k,hk⟩ := lang_prefix_infix v hv
  obtain ⟨i,hi⟩ := factor_of_prefix u _ _ (hu k) hk
  exact ⟨i,by simpa using hi⟩
private theorem d6sync610 : True := True.intro
end

end D6.RichEmbedding


namespace D6.RichLowerWords
open List D6.RichMarkedCode D6.RichImageEdges D6.RichLanguage D6.RichSourceData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev L9 := lang (0 : Fin 9) r9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def affine (n : ℕ) : List (Fin 9) := if n%8=7 then [8] else []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def st (n : ℕ) : Fin 9 := ⟨n%8,by have := Nat.mod_lt n (by decide : 0<8); omega⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def poly : ℕ → List (Fin 9)
  | 0 => [8]
  | n+1 => affine n++code 0 r9 (poly n)++affine n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def ret : ℕ → List (Fin 9)
  | 0 => [8,8]
  | n+1 => affine n++code 0 r9 (ret n)++affine n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem affine_free (n : ℕ) : (0 : Fin 9) ∉ affine n := by
  unfold affine
  split_ifs <;> decide
private theorem d6sync611 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem affine_pal (n : ℕ) : (affine n).reverse=affine n := by
  unfold affine
  split_ifs <;> rfl
private theorem d6sync612 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem poly_pal (n : ℕ) : (poly n).reverse=poly n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [poly,List.reverse_append,affine_pal,←code_reverse 0 r9 r9_pal,ih,List.append_assoc]
private theorem d6sync613 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ret_pal (n : ℕ) : (ret n).reverse=ret n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ret,List.reverse_append,affine_pal,←code_reverse 0 r9 r9_pal,ih,List.append_assoc]
private theorem d6sync614 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem local_data : ∀ c : Fin 8,
    let A : List (Fin 9) := if c=7 then [8] else []
    let d : Fin 9 := (c+1).castSucc
    d::A <:+ 0::r9 c.castSucc ∧ A++[d] <+: r9 c.castSucc++[0] := by
  decide +kernel
private theorem d6sync615 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem local_step (n : ℕ) :
    st (n+1)::affine n <:+ 0::r9 (st n) ∧
      affine n++[st (n+1)] <+: r9 (st n)++[0] := by
  let c : Fin 8 := ⟨n%8,Nat.mod_lt n (by decide)⟩
  have h := local_data c
  have hs : st n=c.castSucc := rfl
  have hs' : st (n+1)=(c+1).castSucc := by
    apply Fin.ext
    simp [st,c,Fin.val_add,Nat.add_mod]
  have hA : affine n=(if c=7 then [8] else []) := by
    have he : c=7 ↔ n%8=7 := by simp [c,Fin.ext_iff]
    simp only [affine,he]
  simpa only [←hs,←hs',←hA] using h
private theorem d6sync616 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ret_edge (n : ℕ) : st n::(ret n++[st n]) ∈ L9 := by
  induction n with
  | zero =>
    refine ⟨2,8,?_⟩
    decide +kernel
  | succ n ih =>
    have he : affine n++code 0 r9 (ret n)++affine n =
        affine n++0::(sigma 0 r9 (ret n)++affine n) := by
      rw [code_tail]
      simp only [D6.RichImageEdges.sigma,List.cons_append,List.append_assoc]
    change st (n+1)::((affine n++code 0 r9 (ret n)++affine n)++[st (n+1)]) ∈ lang 0 r9
    rw [lang_image 0 r9 r9_cover]
    change Edge (ImageLanguage L9 0 r9)
      (affine n++code 0 r9 (ret n)++affine n) (st (n+1)) (st (n+1))
    rw [he,image_edge_iff L9 (lang_factorial 0 r9) source9_left 0 r9 r9_nozero r9_inj
      (affine n) (affine n) (ret n) (affine_free n) (affine_free n)]
    exact ⟨st n,st n,ih,(local_step n).1,(local_step n).2⟩
private theorem d6sync617 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ret_member (n : ℕ) : ret n ∈ L9 := by
  apply lang_factorial 0 r9 _ (ret_edge n)
  exact ⟨[st n],[st n],by simp⟩
private theorem d6sync618 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ret_prefix (n : ℕ) : ∃ R : List (Fin 9), ret n=poly n++8::R := by
  induction n with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨R,hR⟩ := ih
    have hc : code 0 r9 (ret n) = code 0 r9 (poly n)++[8,8,0]++sigma 0 r9 R := by
      rw [hR,code_tail,code_tail]
      change 0::sigma 0 r9 (poly n++8::R) =
        (0::sigma 0 r9 (poly n))++[8,8,0]++sigma 0 r9 R
      rw [D6.RichImageEdges.sigma_append,D6.RichImageEdges.sigma_cons]
      simp [r9,List.append_assoc]
    by_cases hf : n%8=7
    · refine ⟨[0]++sigma 0 r9 R++[8],?_⟩
      simp only [ret,poly,affine,hf,if_true,hc]
      simp [List.append_assoc]
    · refine ⟨[8,0]++sigma 0 r9 R,?_⟩
      simp only [ret,poly,affine,hf,if_false,hc]
      simp [List.append_assoc]
private theorem d6sync619 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ret_suffix (n : ℕ) : poly n <:+ ret n := by
  obtain ⟨R,hR⟩ := ret_prefix n
  have h := congrArg List.reverse hR
  simp only [ret_pal,List.reverse_append,List.reverse_cons,poly_pal] at h
  exact ⟨R.reverse++[8],by simpa [List.reverse_append,List.reverse_cons,List.append_assoc] using h.symm⟩
private theorem d6sync620 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def counts (v : List (Fin 9)) : Fin 9 → ℤ := fun i => (v.count i : ℤ)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def unit (a : Fin 9) : Fin 9 → ℤ := fun i => if a=i then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def M9 (q : Fin 9 → ℤ) : Fin 9 → ℤ :=
  ![q 0+q 1+q 2+q 3+q 4+q 5+q 6+q 7+q 8,
    q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7+2*q 8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_append (u v : List (Fin 9)) : counts (u++v)=counts u+counts v := by
  funext i
  simp [counts]
private theorem d6sync621 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_cons (a : Fin 9) (v : List (Fin 9)) : counts (a::v)=unit a+counts v := by
  funext i
  by_cases h : a=i
  · subst i
    simp [counts,unit,List.count_cons,add_comm]
  · have h' : i≠a := Ne.symm h
    simp [counts,unit,List.count_cons,h,h',add_comm]
private theorem d6sync622 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem M9_add (u v : Fin 9 → ℤ) : M9 (u+v)=M9 u+M9 v := by
  funext i
  fin_cases i <;> simp [M9,Pi.add_apply] <;> ring
private theorem d6sync623 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem M9_sub (u v : Fin 9 → ℤ) : M9 (u-v)=M9 u-M9 v := by
  funext i
  fin_cases i <;> simp [M9,Pi.sub_apply] <;> ring
private theorem d6sync624 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_block : ∀ a : Fin 9, counts (r9 a++[0])=M9 (unit a) := by
  decide +kernel
private theorem d6sync625 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_sigma (v : List (Fin 9)) : counts (sigma 0 r9 v)=M9 (counts v) := by
  induction v with
  | nil => funext i; fin_cases i <;> simp [sigma,counts,M9]
  | cons a v ih =>
    have he : sigma 0 r9 (a::v)=(r9 a++[0])++sigma 0 r9 v := by simp [sigma]
    rw [he,counts_append,counts_block,ih,counts_cons,M9_add]
private theorem d6sync626 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_code (v : List (Fin 9)) : counts (code 0 r9 v)=M9 (counts v)+unit 0 := by
  rw [code_tail,counts_cons]
  change unit 0+counts (sigma 0 r9 v)=M9 (counts v)+unit 0
  rw [counts_sigma,add_comm]
private theorem d6sync627 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem affine_count (n : ℕ) : counts (affine n)=if n%8=7 then unit 8 else 0 := by
  unfold affine
  split_ifs <;> funext i <;> simp [counts,unit,List.count_cons]
private theorem d6sync628 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_child (w : List (Fin 9)) (n : ℕ) :
    counts (affine n++code 0 r9 w++affine n)=
      M9 (counts w)+![1,0,0,0,0,0,0,0,if n%8=7 then 2 else 0] := by
  rw [counts_append,counts_append,counts_code,affine_count]
  funext i
  fin_cases i <;> split_ifs <;> simp [unit,Pi.add_apply] <;> ring
private theorem d6sync629 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_poly (n : ℕ) : counts (poly (n+1))=
    M9 (counts (poly n))+![1,0,0,0,0,0,0,0,if n%8=7 then 2 else 0] := counts_child _ _
private theorem d6sync630 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_period (n : ℕ) :
    counts (ret (n+1))-counts (poly (n+1))=M9 (counts (ret n)-counts (poly n)) := by
  rw [ret,counts_child,counts_poly,M9_sub]
  abel
private theorem d6sync631 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem sigma_length (v : List (Fin 9)) : 2*v.length ≤ (sigma 0 r9 v).length := by
  induction v with
  | nil => simp [sigma]
  | cons a v ih =>
    have h : 1 ≤ (r9 a).length := by revert a; decide +kernel
    rw [D6.RichImageEdges.sigma_cons]
    simp only [List.length_append,List.length_cons]
    omega
private theorem d6sync632 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem period_length (n : ℕ) : n+1 ≤ (ret n).length-(poly n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨R,hR⟩ := ret_prefix n
    have hp : (ret (n+1)).length-(poly (n+1)).length =
        (sigma 0 r9 (8::R)).length := by
      have hs : (sigma 0 r9 (ret n)).length=(sigma 0 r9 (poly n)).length+
          (sigma 0 r9 (8::R)).length := by
        rw [hR,D6.RichImageEdges.sigma_append,List.length_append]
      simp only [ret,poly,code_tail,List.length_append,List.length_cons]
      change ((affine n).length+((sigma 0 r9 (ret n)).length+1)+(affine n).length)-
        ((affine n).length+((sigma 0 r9 (poly n)).length+1)+(affine n).length)=_
      omega
    have hg := sigma_length (8::R)
    rw [hp]
    simp only [List.length_cons] at hg
    simp only [hR,List.length_append,List.length_cons] at ih
    omega
private theorem d6sync633 : True := True.intro
end

end D6.RichLowerWords


namespace D6.RichLower
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
abbrev V := Fin 9 → ℤ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def M (q : V) : V :=
  ![q 0+q 1+q 2+q 3+q 4+q 5+q 6+q 7+q 8,
    q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7+2*q 8]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def cost (n : ℕ) : V := ![1000000,0,0,0,0,0,0,0,if n%8=7 then 2000000 else 0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def q : ℕ → V
  | 0 => ![0,0,0,0,0,0,0,0,-59284]
  | n+1 => M (q n)+cost n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem positive_step (z : V) (n : ℕ) (hz : (fun _ => 0) ≤ z) :
    (fun _ => 0) ≤ M z+cost n := by
  intro i
  have h0:=hz 0; have h1:=hz 1; have h2:=hz 2; have h3:=hz 3; have h4:=hz 4
  have h5:=hz 5; have h6:=hz 6; have h7:=hz 7; have h8:=hz 8
  fin_cases i <;> simp [M,cost,Pi.add_apply] <;> (try split_ifs) <;>
    linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8]
private theorem d6sync634 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_0 : V := ![0, 0, 0, 0, 0, 0, 0, 0, -59284]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_1 : V := ![940716, 0, 0, 0, 0, 0, 0, 0, -118568]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_2 : V := ![1822148, 940716, 0, 0, 0, 0, 0, 0, -237136]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_3 : V := ![3525728, 1822148, 940716, 0, 0, 0, 0, 0, -474272]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_4 : V := ![6814320, 3525728, 1822148, 940716, 0, 0, 0, 0, -948544]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_5 : V := ![13154368, 6814320, 3525728, 1822148, 940716, 0, 0, 0, -1897088]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_6 : V := ![25360192, 13154368, 6814320, 3525728, 1822148, 940716, 0, 0, -3794176]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_7 : V := ![48823296, 25360192, 13154368, 6814320, 3525728, 1822148, 940716, 0, -7588352]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_8 : V := ![93852416, 48823296, 25360192, 13154368, 6814320, 3525728, 1822148, 940716, -13176704]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_9 : V := ![182116480, 93852416, 48823296, 25360192, 13154368, 6814320, 3525728, 1822148, -25412692]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_10 : V := ![351056256, 182116480, 93852416, 48823296, 25360192, 13154368, 6814320, 3525728, -49003236]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_11 : V := ![676699820, 351056256, 182116480, 93852416, 48823296, 25360192, 13154368, 6814320, -94480744]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_12 : V := ![1304396404, 676699820, 351056256, 182116480, 93852416, 48823296, 25360192, 13154368, -182147168]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_13 : V := ![2514312064, 1304396404, 676699820, 351056256, 182116480, 93852416, 48823296, 25360192, -351139968]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_14 : V := ![4846476960, 2514312064, 1304396404, 676699820, 351056256, 182116480, 93852416, 48823296, -676919744]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_15 : V := ![9341813952, 4846476960, 2514312064, 1304396404, 676699820, 351056256, 182116480, 93852416, -1305016192]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_16 : V := ![18006708160, 9341813952, 4846476960, 2514312064, 1304396404, 676699820, 351056256, 182116480, -2514179968]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_17 : V := ![34710400128, 18006708160, 9341813952, 4846476960, 2514312064, 1304396404, 676699820, 351056256, -4846243456]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_18 : V := ![66906620288, 34710400128, 18006708160, 9341813952, 4846476960, 2514312064, 1304396404, 676699820, -9341430656]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_19 : V := ![128966997120, 66906620288, 34710400128, 18006708160, 9341813952, 4846476960, 2514312064, 1304396404, -18006161492]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_20 : V := ![248592563584, 128966997120, 66906620288, 34710400128, 18006708160, 9341813952, 4846476960, 2514312064, -34707926580]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_21 : V := ![479178965676, 248592563584, 128966997120, 66906620288, 34710400128, 18006708160, 9341813952, 4846476960, -66901541096]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_22 : V := ![923650004772, 479178965676, 248592563584, 128966997120, 66906620288, 34710400128, 18006708160, 9341813952, -128956605232]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_23 : V := ![1780398468448, 923650004772, 479178965676, 248592563584, 128966997120, 66906620288, 34710400128, 18006708160, -248571396512]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_24 : V := ![3431840331664, 1780398468448, 923650004772, 479178965676, 248592563584, 128966997120, 66906620288, 34710400128, -479134084864]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_25 : V := ![6615111266816, 3431840331664, 1780398468448, 923650004772, 479178965676, 248592563584, 128966997120, 66906620288, -923557769600]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_26 : V := ![12751088448768, 6615111266816, 3431840331664, 1780398468448, 923650004772, 479178965676, 248592563584, 128966997120, -1780208918912]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_27 : V := ![24578619127936, 12751088448768, 6615111266816, 3431840331664, 1780398468448, 923650004772, 479178965676, 248592563584, -3431450840704]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_28 : V := ![47377029336960, 24578619127936, 12751088448768, 6615111266816, 3431840331664, 1780398468448, 923650004772, 479178965676, -6614309117824]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_29 : V := ![91322607833216, 47377029336960, 24578619127936, 12751088448768, 6615111266816, 3431840331664, 1780398468448, 923650004772, -12749439269972]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_30 : V := ![176030906548608, 91322607833216, 47377029336960, 24578619127936, 12751088448768, 6615111266816, 3431840331664, 1780398468448, -24575228535172]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_31 : V := ![339312373827244, 176030906548608, 91322607833216, 47377029336960, 24578619127936, 12751088448768, 6615111266816, 3431840331664, -47370058601896]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_32 : V := ![654049519119316, 339312373827244, 176030906548608, 91322607833216, 47377029336960, 24578619127936, 12751088448768, 6615111266816, -91308274872128]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_33 : V := ![1260728981636736, 654049519119316, 339312373827244, 176030906548608, 91322607833216, 47377029336960, 24578619127936, 12751088448768, -176001438477440]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_34 : V := ![2430149688401344, 1260728981636736, 654049519119316, 339312373827244, 176030906548608, 91322607833216, 47377029336960, 24578619127936, -339251788506112]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_35 : V := ![4684297938325248, 2430149688401344, 1260728981636736, 654049519119316, 339312373827244, 176030906548608, 91322607833216, 47377029336960, -653924957884288]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_36 : V := ![9029344088144384, 4684297938325248, 2430149688401344, 1260728981636736, 654049519119316, 339312373827244, 176030906548608, 91322607833216, -1260472886431616]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_37 : V := ![17404763218404480, 9029344088144384, 4684297938325248, 2430149688401344, 1260728981636736, 654049519119316, 339312373827244, 176030906548608, -2429623165030016]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_38 : V := ![33549053550377344, 17404763218404480, 9029344088144384, 4684297938325248, 2430149688401344, 1260728981636736, 654049519119316, 339312373827244, -4683215423511424]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_39 : V := ![64668483935724672, 33549053550377344, 17404763218404480, 9029344088144384, 4684297938325248, 2430149688401344, 1260728981636736, 654049519119316, -9027118473195604]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_40 : V := ![124653752447937920, 64668483935724672, 33549053550377344, 17404763218404480, 9029344088144384, 4684297938325248, 2430149688401344, 1260728981636736, -17400187425271892]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_41 : V := ![240280386424680236, 124653752447937920, 64668483935724672, 33549053550377344, 17404763218404480, 9029344088144384, 4684297938325248, 2430149688401344, -33539645868907048]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_42 : V := ![463160585424088580, 240280386424680236, 124653752447937920, 64668483935724672, 33549053550377344, 17404763218404480, 9029344088144384, 4684297938325248, -64649142049412752]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_43 : V := ![892781524979270112, 463160585424088580, 240280386424680236, 124653752447937920, 64668483935724672, 33549053550377344, 17404763218404480, 9029344088144384, -124613986160500256]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_44 : V := ![1720913907909127472, 892781524979270112, 463160585424088580, 240280386424680236, 124653752447937920, 64668483935724672, 33549053550377344, 17404763218404480, -240198628232856128]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_45 : V := ![3317213829657754688, 1720913907909127472, 892781524979270112, 463160585424088580, 240280386424680236, 124653752447937920, 64668483935724672, 33549053550377344, -462992493247307776]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_46 : V := ![6394229031082653248, 3317213829657754688, 1720913907909127472, 892781524979270112, 463160585424088580, 240280386424680236, 124653752447937920, 64668483935724672, -892435932944238208]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_47 : V := ![12325465568917998720, 6394229031082653248, 3317213829657754688, 1720913907909127472, 892781524979270112, 463160585424088580, 240280386424680236, 124653752447937920, -1720203381952751744]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_48 : V := ![23758495204891759232, 12325465568917998720, 6394229031082653248, 3317213829657754688, 1720913907909127472, 892781524979270112, 463160585424088580, 240280386424680236, -3315753011455565568]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_49 : V := ![45796787027832766720, 23758495204891759232, 12325465568917998720, 6394229031082653248, 3317213829657754688, 1720913907909127472, 892781524979270112, 463160585424088580, -6391225636486450900]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_50 : V := ![88277821044209967872, 45796787027832766720, 23758495204891759232, 12325465568917998720, 6394229031082653248, 3317213829657754688, 1720913907909127472, 892781524979270112, -12319290687548813220]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_51 : V := ![170164416451933484844, 88277821044209967872, 45796787027832766720, 23758495204891759232, 12325465568917998720, 6394229031082653248, 3317213829657754688, 1720913907909127472, -23745799850118356328]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_52 : V := ![328009542216318156468, 170164416451933484844, 88277821044209967872, 45796787027832766720, 23758495204891759232, 12325465568917998720, 6394229031082653248, 3317213829657754688, -45770685792327585184]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_53 : V := ![632273284582517956608, 328009542216318156468, 170164416451933484844, 88277821044209967872, 45796787027832766720, 23758495204891759232, 12325465568917998720, 6394229031082653248, -88224157754997415680]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_54 : V := ![1218775883372708328032, 632273284582517956608, 328009542216318156468, 170164416451933484844, 88277821044209967872, 45796787027832766720, 23758495204891759232, 12325465568917998720, -170054086478912178112]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_55 : V := ![2349327608990419240384, 1218775883372708328032, 632273284582517956608, 328009542216318156468, 170164416451933484844, 88277821044209967872, 45796787027832766720, 23758495204891759232, -327782707388906357504]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_56 : V := ![4528601131501926302656, 2349327608990419240384, 1218775883372708328032, 632273284582517956608, 328009542216318156468, 170164416451933484844, 88277821044209967872, 45796787027832766720, -631806919572918955776]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_57 : V := ![8729419555614948247808, 4528601131501926302656, 2349327608990419240384, 1218775883372708328032, 632273284582517956608, 328009542216318156468, 170164416451933484844, 88277821044209967872, -1217817052118005144832]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_58 : V := ![16827032191656977539840, 8729419555614948247808, 4528601131501926302656, 2349327608990419240384, 1218775883372708328032, 632273284582517956608, 328009542216318156468, 170164416451933484844, -2347356283191800321792]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_59 : V := ![32436247331195949934848, 16827032191656977539840, 8729419555614948247808, 4528601131501926302656, 2349327608990419240384, 1218775883372708328032, 632273284582517956608, 328009542216318156468, -4524548149931667158740]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_60 : V := ![62525138379200099547904, 32436247331195949934848, 16827032191656977539840, 8729419555614948247808, 4528601131501926302656, 2349327608990419240384, 1218775883372708328032, 632273284582517956608, -8721086757647016161012]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_61 : V := ![120525728608468531937068, 62525138379200099547904, 32436247331195949934848, 16827032191656977539840, 8729419555614948247808, 4528601131501926302656, 2349327608990419240384, 1218775883372708328032, -16809900230711514365416]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_62 : V := ![232330370459290047713124, 120525728608468531937068, 62525138379200099547904, 32436247331195949934848, 16827032191656977539840, 8729419555614948247808, 4528601131501926302656, 2349327608990419240384, -32401024578050320402800]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_63 : V := ![447850840687868581060832, 232330370459290047713124, 120525728608468531937068, 62525138379200099547904, 32436247331195949934848, 16827032191656977539840, 8729419555614948247808, 4528601131501926302656, -62452721547110221565216]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_64 : V := ![863300656797686841718864, 447850840687868581060832, 232330370459290047713124, 120525728608468531937068, 62525138379200099547904, 32436247331195949934848, 16827032191656977539840, 8729419555614948247808, -120376841962718514827776]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_65 : V := ![1664148592048263463872512, 863300656797686841718864, 447850840687868581060832, 232330370459290047713124, 120525728608468531937068, 62525138379200099547904, 32436247331195949934848, 16827032191656977539840, -232024264369822081407744]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_66 : V := ![3207920342133808412917248, 1664148592048263463872512, 863300656797686841718864, 447850840687868581060832, 232330370459290047713124, 120525728608468531937068, 62525138379200099547904, 32436247331195949934848, -447221496547987185275648]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_67 : V := ![6183816419897794744426752, 3207920342133808412917248, 1664148592048263463872512, 863300656797686841718864, 447850840687868581060832, 232330370459290047713124, 120525728608468531937068, 62525138379200099547904, -862006745764778420616448]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_68 : V := ![11920411343247602303577856, 6183816419897794744426752, 3207920342133808412917248, 1664148592048263463872512, 863300656797686841718864, 447850840687868581060832, 232330370459290047713124, 120525728608468531937068, -1661488353150356741684992]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_69 : V := ![22978815940730426186539264, 11920411343247602303577856, 6183816419897794744426752, 3207920342133808412917248, 1664148592048263463872512, 863300656797686841718864, 447850840687868581060832, 232330370459290047713124, -3202450977692244951432916]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_70 : V := ![44296143528310495631393536, 22978815940730426186539264, 11920411343247602303577856, 6183816419897794744426752, 3207920342133808412917248, 1664148592048263463872512, 863300656797686841718864, 447850840687868581060832, -6172571584925199855152708]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_71 : V := ![85389836078928746311354156, 44296143528310495631393536, 22978815940730426186539264, 11920411343247602303577856, 6183816419897794744426752, 3207920342133808412917248, 1664148592048263463872512, 863300656797686841718864, -11897292329162531129244584]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_72 : V := ![164607100572932292767555604, 85389836078928746311354156, 44296143528310495631393536, 22978815940730426186539264, 11920411343247602303577856, 6183816419897794744426752, 3207920342133808412917248, 1664148592048263463872512, -22931284001527375414770304]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_73 : V := ![317316908816702054407866624, 164607100572932292767555604, 85389836078928746311354156, 44296143528310495631393536, 22978815940730426186539264, 11920411343247602303577856, 6183816419897794744426752, 3207920342133808412917248, -44198419411006487365668096]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_74 : V := ![611702533631876733400962944, 317316908816702054407866624, 164607100572932292767555604, 85389836078928746311354156, 44296143528310495631393536, 22978815940730426186539264, 11920411343247602303577856, 6183816419897794744426752, -85188918479879166318418944]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_75 : V := ![1179206647852746979436257792, 611702533631876733400962944, 317316908816702054407866624, 164607100572932292767555604, 85389836078928746311354156, 44296143528310495631393536, 22978815940730426186539264, 11920411343247602303577856, -164194020539860537892411136]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_76 : V := ![2273224377225614792554096640, 1179206647852746979436257792, 611702533631876733400962944, 317316908816702054407866624, 164607100572932292767555604, 85389836078928746311354156, 44296143528310495631393536, 22978815940730426186539264, -316467629736473473481244416]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_77 : V := ![4382254733911369047215782144, 2273224377225614792554096640, 1179206647852746979436257792, 611702533631876733400962944, 317316908816702054407866624, 164607100572932292767555604, 85389836078928746311354156, 44296143528310495631393536, -609956443532216520775949568]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_78 : V := ![8448041838086264620950319872, 4382254733911369047215782144, 2273224377225614792554096640, 1179206647852746979436257792, 611702533631876733400962944, 317316908816702054407866624, 164607100572932292767555604, 85389836078928746311354156, -1175616743536122545920505600]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_79 : V := ![16286127232640312721124690176, 8448041838086264620950319872, 4382254733911369047215782144, 2273224377225614792554096640, 1179206647852746979436257792, 611702533631876733400962944, 317316908816702054407866624, 164607100572932292767555604, -2265843650993316345529657044]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_80 : V := ![31396637721744502896328874752, 16286127232640312721124690176, 8448041838086264620950319872, 4382254733911369047215782144, 2273224377225614792554096640, 1179206647852746979436257792, 611702533631876733400962944, 317316908816702054407866624, -4367080201413700398289758484]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_81 : V := ![60527431792495689447130092460, 31396637721744502896328874752, 16286127232640312721124690176, 8448041838086264620950319872, 4382254733911369047215782144, 2273224377225614792554096640, 1179206647852746979436257792, 611702533631876733400962944, -8416843494010698742171650344]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_82 : V := ![116687783383577678495970426436, 60527431792495689447130092460, 31396637721744502896328874752, 16286127232640312721124690176, 8448041838086264620950319872, 4382254733911369047215782144, 2273224377225614792554096640, 1179206647852746979436257792, -16221984454389520750942337744]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_83 : V := ![224958723273144658249769202528, 116687783383577678495970426436, 60527431792495689447130092460, 31396637721744502896328874752, 16286127232640312721124690176, 8448041838086264620950319872, 4382254733911369047215782144, 2273224377225614792554096640, -31264762260926294522448417696]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_84 : V := ![433695462091899795748596067312, 224958723273144658249769202528, 116687783383577678495970426436, 60527431792495689447130092460, 31396637721744502896328874752, 16286127232640312721124690176, 8448041838086264620950319872, 4382254733911369047215782144, -60256300144626974252342738752]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_85 : V := ![836126161922873296974743716928, 433695462091899795748596067312, 224958723273144658249769202528, 116687783383577678495970426436, 60527431792495689447130092460, 31396637721744502896328874752, 16286127232640312721124690176, 8448041838086264620950319872, -116130345555342579457469695360]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_86 : V := ![1611996023701119619697144695104, 836126161922873296974743716928, 433695462091899795748596067312, 224958723273144658249769202528, 116687783383577678495970426436, 60527431792495689447130092460, 31396637721744502896328874752, 16286127232640312721124690176, -223812649272598894293989070848]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_87 : V := ![3107861701846896659936819694848, 1611996023701119619697144695104, 836126161922873296974743716928, 433695462091899795748596067312, 224958723273144658249769202528, 116687783383577678495970426436, 60527431792495689447130092460, 31396637721744502896328874752, -431339171312557475866853451520]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_88 : V := ![5991910754421194425579650318848, 3107861701846896659936819694848, 1611996023701119619697144695104, 836126161922873296974743716928, 433695462091899795748596067312, 224958723273144658249769202528, 116687783383577678495970426436, 60527431792495689447130092460, -831281704903370448837376028288]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_89 : V := ![11552482337529831375292449186176, 5991910754421194425579650318848, 3107861701846896659936819694848, 1611996023701119619697144695104, 836126161922873296974743716928, 433695462091899795748596067312, 224958723273144658249769202528, 116687783383577678495970426436, -1602035978014245208227621964116]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_90 : V := ![22273682970156292301747522344064, 11552482337529831375292449186176, 5991910754421194425579650318848, 3107861701846896659936819694848, 1611996023701119619697144695104, 836126161922873296974743716928, 433695462091899795748596067312, 224958723273144658249769202528, -3087384172644912737959273501796]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_91 : V := ![42945329962298339395267422724012, 22273682970156292301747522344064, 11552482337529831375292449186176, 5991910754421194425579650318848, 3107861701846896659936819694848, 1611996023701119619697144695104, 836126161922873296974743716928, 433695462091899795748596067312, -5949809622016680817668777801064]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_92 : V := ![82803275751951766052575571946228, 42945329962298339395267422724012, 22273682970156292301747522344064, 11552482337529831375292449186176, 5991910754421194425579650318848, 3107861701846896659936819694848, 1611996023701119619697144695104, 836126161922873296974743716928, -11465923781941461839588959534816]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_93 : V := ![159656741881886851287482366091392, 82803275751951766052575571946228, 42945329962298339395267422724012, 22273682970156292301747522344064, 11552482337529831375292449186176, 5991910754421194425579650318848, 3107861701846896659936819694848, 1611996023701119619697144695104, -22095721401960050382203175352704]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_94 : V := ![307847559981832240735375772647968, 159656741881886851287482366091392, 82803275751951766052575571946228, 42945329962298339395267422724012, 22273682970156292301747522344064, 11552482337529831375292449186176, 5991910754421194425579650318848, 3107861701846896659936819694848, -42579446780218981144709206010304]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_95 : V := ![593599398561704431088548369943232, 307847559981832240735375772647968, 159656741881886851287482366091392, 82803275751951766052575571946228, 42945329962298339395267422724012, 22273682970156292301747522344064, 11552482337529831375292449186176, 5991910754421194425579650318848, -82051031858591065629481592325760]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_96 : V := ![1144619350343189881032387533876160, 593599398561704431088548369943232, 307847559981832240735375772647968, 159656741881886851287482366091392, 82803275751951766052575571946228, 42945329962298339395267422724012, 22273682970156292301747522344064, 11552482337529831375292449186176, -158110152962760936833383532332672]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_97 : V := ![2207187668827788696435293477426560, 1144619350343189881032387533876160, 593599398561704431088548369943232, 307847559981832240735375772647968, 159656741881886851287482366091392, 82803275751951766052575571946228, 42945329962298339395267422724012, 22273682970156292301747522344064, -304667823587992042291474615479168]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_98 : V := ![4256265184692816456037203422520448, 2207187668827788696435293477426560, 1144619350343189881032387533876160, 593599398561704431088548369943232, 307847559981832240735375772647968, 159656741881886851287482366091392, 82803275751951766052575571946228, 42945329962298339395267422724012, -587061964205827792281201708614272]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_99 : V := ![8207862545797640869782932229561728, 4256265184692816456037203422520448, 2207187668827788696435293477426560, 1144619350343189881032387533876160, 593599398561704431088548369943232, 307847559981832240735375772647968, 159656741881886851287482366091392, 82803275751951766052575571946228, -1131178598449357245167135994504532]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_100 : V := ![15828663127389453947284662750509184, 8207862545797640869782932229561728, 4256265184692816456037203422520448, 2207187668827788696435293477426560, 1144619350343189881032387533876160, 593599398561704431088548369943232, 307847559981832240735375772647968, 159656741881886851287482366091392, -2179553921146762724281696417062836]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_101 : V := ![30526147656329550649402189506513836, 15828663127389453947284662750509184, 8207862545797640869782932229561728, 4256265184692816456037203422520448, 2207187668827788696435293477426560, 1144619350343189881032387533876160, 593599398561704431088548369943232, 307847559981832240735375772647968, -4199451100411638597275910468034280]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_102 : V := ![58872741391512338574522682595964836, 30526147656329550649402189506513836, 15828663127389453947284662750509184, 8207862545797640869782932229561728, 4256265184692816456037203422520448, 2207187668827788696435293477426560, 1144619350343189881032387533876160, 593599398561704431088548369943232, -8091054640841444953816445163420592]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_103 : V := ![113546031682613038551769454723895392, 58872741391512338574522682595964836, 30526147656329550649402189506513836, 15828663127389453947284662750509184, 8207862545797640869782932229561728, 4256265184692816456037203422520448, 2207187668827788696435293477426560, 1144619350343189881032387533876160, -15588509883121185476544341956897952]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_104 : V := ![219001008724384632149722464284370192, 113546031682613038551769454723895392, 58872741391512338574522682595964836, 30526147656329550649402189506513836, 15828663127389453947284662750509184, 8207862545797640869782932229561728, 4256265184692816456037203422520448, 2207187668827788696435293477426560, -30032400415899181072056296377919744]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_105 : V := ![422413507565648078822900586613842432, 219001008724384632149722464284370192, 113546031682613038551769454723895392, 58872741391512338574522682595964836, 30526147656329550649402189506513836, 15828663127389453947284662750509184, 8207862545797640869782932229561728, 4256265184692816456037203422520448, -57857613162970573447677299278412928]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_106 : V := ![814794614715396976573744876849765120, 422413507565648078822900586613842432, 219001008724384632149722464284370192, 113546031682613038551769454723895392, 58872741391512338574522682595964836, 30526147656329550649402189506513836, 15828663127389453947284662750509184, 8207862545797640869782932229561728, -111458961141248330439317395134305408]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_107 : V := ![1571731616267823379699812454421117312, 814794614715396976573744876849765120, 422413507565648078822900586613842432, 219001008724384632149722464284370192, 113546031682613038551769454723895392, 58872741391512338574522682595964836, 30526147656329550649402189506513836, 15828663127389453947284662750509184, -214710059736699020008851858039049088]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_108 : V := ![3032004271394398428960307513707929216, 1571731616267823379699812454421117312, 814794614715396976573744876849765120, 422413507565648078822900586613842432, 219001008724384632149722464284370192, 113546031682613038551769454723895392, 58872741391512338574522682595964836, 30526147656329550649402189506513836, -413591456346008586070419053327588992]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_109 : V := ![5849298483052097837911763169376809344, 3032004271394398428960307513707929216, 1571731616267823379699812454421117312, 814794614715396976573744876849765120, 422413507565648078822900586613842432, 219001008724384632149722464284370192, 113546031682613038551769454723895392, 58872741391512338574522682595964836, -796656765035687621491435917148664148]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_110 : V := ![11285005509758187089753107285426029696, 5849298483052097837911763169376809344, 3032004271394398428960307513707929216, 1571731616267823379699812454421117312, 814794614715396976573744876849765120, 422413507565648078822900586613842432, 219001008724384632149722464284370192, 113546031682613038551769454723895392, -1534440788679862904408349151701363460]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_111 : V := ![21773354254480686558014778653703395244, 11285005509758187089753107285426029696, 5849298483052097837911763169376809344, 3032004271394398428960307513707929216, 1571731616267823379699812454421117312, 814794614715396976573744876849765120, 422413507565648078822900586613842432, 219001008724384632149722464284370192, -2955335545677112770264928848678831528]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_112 : V := ![42012267720281510211621208155705427028, 21773354254480686558014778653703395244, 11285005509758187089753107285426029696, 5849298483052097837911763169376809344, 3032004271394398428960307513707929216, 1571731616267823379699812454421117312, 814794614715396976573744876849765120, 422413507565648078822900586613842432, -5691670082629840908380135233071292864]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_113 : V := ![81069199894885907652977487462734022528, 42012267720281510211621208155705427028, 21773354254480686558014778653703395244, 11285005509758187089753107285426029696, 5849298483052097837911763169376809344, 3032004271394398428960307513707929216, 1571731616267823379699812454421117312, 814794614715396976573744876849765120, -10960926657694033737937369879528743296]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_114 : V := ![156446729707141974397574839692396752192, 81069199894885907652977487462734022528, 42012267720281510211621208155705427028, 21773354254480686558014778653703395244, 11285005509758187089753107285426029696, 5849298483052097837911763169376809344, 3032004271394398428960307513707929216, 1571731616267823379699812454421117312, -21107058700672670499300994882207721472]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_115 : V := ![301932532756589915057212309505264761088, 156446729707141974397574839692396752192, 81069199894885907652977487462734022528, 42012267720281510211621208155705427028, 21773354254480686558014778653703395244, 11285005509758187089753107285426029696, 5849298483052097837911763169376809344, 3032004271394398428960307513707929216, -40642385785077517618902177309994325632]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_116 : V := ![582758006812507159615123624128321800704, 301932532756589915057212309505264761088, 156446729707141974397574839692396752192, 81069199894885907652977487462734022528, 42012267720281510211621208155705427028, 21773354254480686558014778653703395244, 11285005509758187089753107285426029696, 5849298483052097837911763169376809344, -78252767298760636808844047106280722048]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_117 : V := ![1124873627839936801611345070946649275776, 582758006812507159615123624128321800704, 301932532756589915057212309505264761088, 156446729707141974397574839692396752192, 81069199894885907652977487462734022528, 42012267720281510211621208155705427028, 21773354254480686558014778653703395244, 11285005509758187089753107285426029696, -150656236114469175779776331043184634752]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_118 : V := ![2171494488381112966413846094787017829504, 1124873627839936801611345070946649275776, 582758006812507159615123624128321800704, 301932532756589915057212309505264761088, 156446729707141974397574839692396752192, 81069199894885907652977487462734022528, 42012267720281510211621208155705427028, 21773354254480686558014778653703395244, -290027466719180164469799554800943239808]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_119 : V := ![4192332740647756757047915858530851024256, 2171494488381112966413846094787017829504, 1124873627839936801611345070946649275776, 582758006812507159615123624128321800704, 301932532756589915057212309505264761088, 156446729707141974397574839692396752192, 81069199894885907652977487462734022528, 42012267720281510211621208155705427028, -558281579183879642381584330948183084372]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_120 : V := ![8094638014576333349626032162260758808704, 4192332740647756757047915858530851024256, 2171494488381112966413846094787017829504, 1124873627839936801611345070946649275776, 582758006812507159615123624128321800704, 301932532756589915057212309505264761088, 156446729707141974397574839692396752192, 81069199894885907652977487462734022528, -1074550890647477774551547453740658741716]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_121 : V := ![15630994449968787056870479993573336533036, 8094638014576333349626032162260758808704, 4192332740647756757047915858530851024256, 2171494488381112966413846094787017829504, 1124873627839936801611345070946649275776, 582758006812507159615123624128321800704, 301932532756589915057212309505264761088, 156446729707141974397574839692396752192, -2068032581400069641450117420018583460904]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_122 : V := ![30187438009290096339189412533406014324356, 15630994449968787056870479993573336533036, 8094638014576333349626032162260758808704, 4192332740647756757047915858530851024256, 2171494488381112966413846094787017829504, 1124873627839936801611345070946649275776, 582758006812507159615123624128321800704, 301932532756589915057212309505264761088, -3979618433092997308502660000344770169616]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_123 : V := ![58306843437180123036928707646793445187808, 30187438009290096339189412533406014324356, 15630994449968787056870479993573336533036, 8094638014576333349626032162260758808704, 4192332740647756757047915858530851024256, 2171494488381112966413846094787017829504, 1124873627839936801611345070946649275776, 582758006812507159615123624128321800704, -7657304333429404701948107691184275578144]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_124 : V := ![112634068441267248765354755293242120206000, 58306843437180123036928707646793445187808, 30187438009290096339189412533406014324356, 15630994449968787056870479993573336533036, 8094638014576333349626032162260758808704, 4192332740647756757047915858530851024256, 2171494488381112966413846094787017829504, 1124873627839936801611345070946649275776, -14731850660046302244281091758240229355584]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_125 : V := ![217610832549105092828761402895299964833856, 112634068441267248765354755293242120206000, 58306843437180123036928707646793445187808, 30187438009290096339189412533406014324356, 15630994449968787056870479993573336533036, 8094638014576333349626032162260758808704, 4192332740647756757047915858530851024256, 2171494488381112966413846094787017829504, -28338827692252667686950838445533809435392]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_126 : V := ![420489814438163883413241714032359700312128, 217610832549105092828761402895299964833856, 112634068441267248765354755293242120206000, 58306843437180123036928707646793445187808, 30187438009290096339189412533406014324356, 15630994449968787056870479993573336533036, 8094638014576333349626032162260758808704, 4192332740647756757047915858530851024256, -54506160896124222407487830796280601041280]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_127 : V := ![812640801184075099139532589619185591188864, 420489814438163883413241714032359700312128, 217610832549105092828761402895299964833856, 112634068441267248765354755293242120206000, 58306843437180123036928707646793445187808, 30187438009290096339189412533406014324356, 15630994449968787056870479993573336533036, 8094638014576333349626032162260758808704, -104819989051600688057927745734030351058304]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_128 : V := ![1570775441472025975871577348442090581336448, 812640801184075099139532589619185591188864, 420489814438163883413241714032359700312128, 217610832549105092828761402895299964833856, 112634068441267248765354755293242120206000, 58306843437180123036928707646793445187808, 30187438009290096339189412533406014324356, 15630994449968787056870479993573336533036, -201545340088625042766229459305799941307904]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_129 : V := ![3036730893892451263685226951150150813614592, 1570775441472025975871577348442090581336448, 812640801184075099139532589619185591188864, 420489814438163883413241714032359700312128, 217610832549105092828761402895299964833856, 112634068441267248765354755293242120206000, 58306843437180123036928707646793445187808, 30187438009290096339189412533406014324356, -387459685727281298475588438618026546082772]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_130 : V := ![5871916447696277484604224442994501685921280, 3036730893892451263685226951150150813614592, 1570775441472025975871577348442090581336448, 812640801184075099139532589619185591188864, 420489814438163883413241714032359700312128, 217610832549105092828761402895299964833856, 112634068441267248765354755293242120206000, 58306843437180123036928707646793445187808, -744731933445272500611987464702647077841188]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_131 : V := ![11356373209665273670732860447370976825759788, 5871916447696277484604224442994501685921280, 3036730893892451263685226951150150813614592, 1570775441472025975871577348442090581336448, 812640801184075099139532589619185591188864, 420489814438163883413241714032359700312128, 217610832549105092828761402895299964833856, 112634068441267248765354755293242120206000, -1431157023453364878187046221758500710494568]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_132 : V := ![21968014485885274840853733430039306573678388, 11356373209665273670732860447370976825759788, 5871916447696277484604224442994501685921280, 3036730893892451263685226951150150813614592, 1570775441472025975871577348442090581336448, 812640801184075099139532589619185591188864, 420489814438163883413241714032359700312128, 217610832549105092828761402895299964833856, -2749679978465462507608737688223759300783136]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_133 : V := ![42504871948317184803520420638320112436862208, 21968014485885274840853733430039306573678388, 11356373209665273670732860447370976825759788, 5871916447696277484604224442994501685921280, 3036730893892451263685226951150150813614592, 1570775441472025975871577348442090581336448, 812640801184075099139532589619185591188864, 420489814438163883413241714032359700312128, -5281749124381819922388713973552218636732416]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_134 : V := ![82260063918168907099432103588416465572941280, 42504871948317184803520420638320112436862208, 21968014485885274840853733430039306573678388, 11356373209665273670732860447370976825759788, 5871916447696277484604224442994501685921280, 3036730893892451263685226951150150813614592, 1570775441472025975871577348442090581336448, 812640801184075099139532589619185591188864, -10143008434325475961364186233072077573152704]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_135 : V := ![159238378711955994276475493203280712509150144, 82260063918168907099432103588416465572941280, 42504871948317184803520420638320112436862208, 21968014485885274840853733430039306573678388, 11356373209665273670732860447370976825759788, 5871916447696277484604224442994501685921280, 3036730893892451263685226951150150813614592, 1570775441472025975871577348442090581336448, -19473376067466876823588839876524969555116544]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_136 : V := ![308333748989586512591586800173489347445147584, 159238378711955994276475493203280712509150144, 82260063918168907099432103588416465572941280, 42504871948317184803520420638320112436862208, 21968014485885274840853733430039306573678388, 11356373209665273670732860447370976825759788, 5871916447696277484604224442994501685921280, 3036730893892451263685226951150150813614592, -37375976693461727671306102404607848526896640]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_137 : V := ![597194121911706148359584760470453725337178624, 308333748989586512591586800173489347445147584, 159238378711955994276475493203280712509150144, 82260063918168907099432103588416465572941280, 42504871948317184803520420638320112436862208, 21968014485885274840853733430039306573678388, 11356373209665273670732860447370976825759788, 5871916447696277484604224442994501685921280, -71715222493031004078926977858065546240178688]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_138 : V := ![1157012267129950569047863418536299602147460608, 597194121911706148359584760470453725337178624, 308333748989586512591586800173489347445147584, 159238378711955994276475493203280712509150144, 82260063918168907099432103588416465572941280, 42504871948317184803520420638320112436862208, 21968014485885274840853733430039306573678388, 11356373209665273670732860447370976825759788, -137558528538365730673249731273136590794436096]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_139 : V := ![2242309311766870134016799859214533658054742528, 1157012267129950569047863418536299602147460608, 597194121911706148359584760470453725337178624, 308333748989586512591586800173489347445147584, 159238378711955994276475493203280712509150144, 82260063918168907099432103588416465572941280, 42504871948317184803520420638320112436862208, 21968014485885274840853733430039306573678388, -263760683867066187675766602098902204763112404]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_140 : V := ![4347060094995374537360349987155930725315048960, 2242309311766870134016799859214533658054742528, 1157012267129950569047863418536299602147460608, 597194121911706148359584760470453725337178624, 308333748989586512591586800173489347445147584, 159238378711955994276475493203280712509150144, 82260063918168907099432103588416465572941280, 42504871948317184803520420638320112436862208, -505553353248247100510679470767765102952546420]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_141 : V := ![8430359506123682887044933372212959245866985516, 4347060094995374537360349987155930725315048960, 2242309311766870134016799859214533658054742528, 1157012267129950569047863418536299602147460608, 597194121911706148359584760470453725337178624, 308333748989586512591586800173489347445147584, 159238378711955994276475493203280712509150144, 82260063918168907099432103588416465572941280, -968601834548177016217838520897210093468230632]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_142 : V := ![16355165658999118673579187273658153388781424612, 8430359506123682887044933372212959245866985516, 4347060094995374537360349987155930725315048960, 2242309311766870134016799859214533658054742528, 1157012267129950569047863418536299602147460608, 597194121911706148359584760470453725337178624, 308333748989586512591586800173489347445147584, 159238378711955994276475493203280712509150144, -1854943605178185125336244938206003721363519984]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_143 : V := ![31741729483450060330940536026419096684094618592, 16355165658999118673579187273658153388781424612, 8430359506123682887044933372212959245866985516, 4347060094995374537360349987155930725315048960, 2242309311766870134016799859214533658054742528, 1157012267129950569047863418536299602147460608, 597194121911706148359584760470453725337178624, 308333748989586512591586800173489347445147584, -3550648831644414256396014383208726730217889824]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_144 : V := ![61628515361721935536544827114632189646825717200, 31741729483450060330940536026419096684094618592, 16355165658999118673579187273658153388781424612, 8430359506123682887044933372212959245866985516, 4347060094995374537360349987155930725315048960, 2242309311766870134016799859214533658054742528, 1157012267129950569047863418536299602147460608, 597194121911706148359584760470453725337178624, -6792963914299242000200441966243964112988632064]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_145 : V := ![119706381891799456816693639846055652563435544576, 61628515361721935536544827114632189646825717200, 31741729483450060330940536026419096684094618592, 16355165658999118673579187273658153388781424612, 8430359506123682887044933372212959245866985516, 4347060094995374537360349987155930725315048960, 2242309311766870134016799859214533658054742528, 1157012267129950569047863418536299602147460608, -12988733706686777852041299172017474500640085504]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_146 : V := ![232619799869299671633186837725867341013882457088, 119706381891799456816693639846055652563435544576, 61628515361721935536544827114632189646825717200, 31741729483450060330940536026419096684094618592, 16355165658999118673579187273658153388781424612, 8430359506123682887044933372212959245866985516, 4347060094995374537360349987155930725315048960, 2242309311766870134016799859214533658054742528, -24820455146243605135034734925498649399132710400]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_147 : V := ![452250866031912565414332376279717207527124828672, 232619799869299671633186837725867341013882457088, 119706381891799456816693639846055652563435544576, 61628515361721935536544827114632189646825717200, 31741729483450060330940536026419096684094618592, 16355165658999118673579187273658153388781424612, 8430359506123682887044933372212959245866985516, 4347060094995374537360349987155930725315048960, -47398600980720340136052669991782765140210678272]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_148 : V := ![879681276917581525693630017633935765655116946944, 452250866031912565414332376279717207527124828672, 232619799869299671633186837725867341013882457088, 119706381891799456816693639846055652563435544576, 61628515361721935536544827114632189646825717200, 31741729483450060330940536026419096684094618592, 16355165658999118673579187273658153388781424612, 8430359506123682887044933372212959245866985516, -90450141866445305734744989996409599555106307584]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_149 : V := ![1711963952854442711251207365276088766170023215616, 879681276917581525693630017633935765655116946944, 452250866031912565414332376279717207527124828672, 232619799869299671633186837725867341013882457088, 119706381891799456816693639846055652563435544576, 61628515361721935536544827114632189646825717200, 31741729483450060330940536026419096684094618592, 16355165658999118673579187273658153388781424612, -172469924226766928582445046620606239864345629652]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_150 : V := ![3333477763842440116767669740555767932784940123648, 1711963952854442711251207365276088766170023215616, 879681276917581525693630017633935765655116946944, 452250866031912565414332376279717207527124828672, 232619799869299671633186837725867341013882457088, 119706381891799456816693639846055652563435544576, 61628515361721935536544827114632189646825717200, 31741729483450060330940536026419096684094618592, -328584682794534738491310905967554326339909834692]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_151 : V := ![6494485603458113304952894434490929625705534617644, 3333477763842440116767669740555767932784940123648, 1711963952854442711251207365276088766170023215616, 879681276917581525693630017633935765655116946944, 452250866031912565414332376279717207527124828672, 232619799869299671633186837725867341013882457088, 119706381891799456816693639846055652563435544576, 61628515361721935536544827114632189646825717200, -625427636105619416651681275908689555995725050792]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_152 : V := ![12660386524121691871414477963014304925071159400596, 6494485603458113304952894434490929625705534617644, 3333477763842440116767669740555767932784940123648, 1711963952854442711251207365276088766170023215616, 879681276917581525693630017633935765655116946944, 452250866031912565414332376279717207527124828672, 232619799869299671633186837725867341013882457088, 119706381891799456816693639846055652563435544576, -1189226756849516897766817724702746922344622384384]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_153 : V := ![24695345412137764326177274650119920294146595750400, 12660386524121691871414477963014304925071159400596, 6494485603458113304952894434490929625705534617644, 3333477763842440116767669740555767932784940123648, 1711963952854442711251207365276088766170023215616, 879681276917581525693630017633935765655116946944, 452250866031912565414332376279717207527124828672, 232619799869299671633186837725867341013882457088, -2258747131807234338716941809559438192125809224192]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_154 : V := ![48201464067426011754587731575537093665948569116416, 24695345412137764326177274650119920294146595750400, 12660386524121691871414477963014304925071159400596, 6494485603458113304952894434490929625705534617644, 3333477763842440116767669740555767932784940123648, 1711963952854442711251207365276088766170023215616, 879681276917581525693630017633935765655116946944, 452250866031912565414332376279717207527124828672, -4284874463745169005800696781393009043237735991296]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_155 : V := ![94144181003044789170458521341514749139771329008640, 48201464067426011754587731575537093665948569116416, 24695345412137764326177274650119920294146595750400, 12660386524121691871414477963014304925071159400596, 6494485603458113304952894434490929625705534617644, 3333477763842440116767669740555767932784940123648, 1711963952854442711251207365276088766170023215616, 879681276917581525693630017633935765655116946944, -8117498061458425446187061186506300878948347153920]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_156 : V := ![184003487542344409335116345901636489236304922025984, 94144181003044789170458521341514749139771329008640, 48201464067426011754587731575537093665948569116416, 24695345412137764326177274650119920294146595750400, 12660386524121691871414477963014304925071159400596, 6494485603458113304952894434490929625705534617644, 3333477763842440116767669740555767932784940123648, 1711963952854442711251207365276088766170023215616, -15355314845999269366680492355378665992241577360896]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_157 : V := ![359889477023230393224045630616766677593661496898048, 184003487542344409335116345901636489236304922025984, 94144181003044789170458521341514749139771329008640, 48201464067426011754587731575537093665948569116416, 24695345412137764326177274650119920294146595750400, 12660386524121691871414477963014304925071159400596, 6494485603458113304952894434490929625705534617644, 3333477763842440116767669740555767932784940123648, -28998665739144096022109777345481243218313131506176]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_158 : V := ![704423639200461517081410768878154689195081416435200, 359889477023230393224045630616766677593661496898048, 184003487542344409335116345901636489236304922025984, 94144181003044789170458521341514749139771329008640, 48201464067426011754587731575537093665948569116416, 24695345412137764326177274650119920294146595750400, 12660386524121691871414477963014304925071159400596, 6494485603458113304952894434490929625705534617644, -54663853714445751927451884950406718503841322888704]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_159 : V := ![1379848612661778938140711760410828135171849701364224, 704423639200461517081410768878154689195081416435200, 359889477023230393224045630616766677593661496898048, 184003487542344409335116345901636489236304922025984, 94144181003044789170458521341514749139771329008640, 48201464067426011754587731575537093665948569116416, 24695345412137764326177274650119920294146595750400, 12660386524121691871414477963014304925071159400596, -102833221825433390549950875466322507381977111159764]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_160 : V := ![2705033371609112124353971635871249551839858079839744, 1379848612661778938140711760410828135171849701364224, 704423639200461517081410768878154689195081416435200, 359889477023230393224045630616766677593661496898048, 184003487542344409335116345901636489236304922025984, 94144181003044789170458521341514749139771329008640, 48201464067426011754587731575537093665948569116416, 24695345412137764326177274650119920294146595750400, -193006057126745089228487272969630709838883060918932]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_161 : V := ![5307233521392790858157992396276176596297739050519724, 2705033371609112124353971635871249551839858079839744, 1379848612661778938140711760410828135171849701364224, 704423639200461517081410768878154689195081416435200, 359889477023230393224045630616766677593661496898048, 184003487542344409335116345901636489236304922025984, 94144181003044789170458521341514749139771329008640, 48201464067426011754587731575537093665948569116416, -361316768841352414130797271289141499383619526087464]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_162 : V := ![10421460985658836627087497519582722482756595040120516, 5307233521392790858157992396276176596297739050519724, 2705033371609112124353971635871249551839858079839744, 1379848612661778938140711760410828135171849701364224, 704423639200461517081410768878154689195081416435200, 359889477023230393224045630616766677593661496898048, 184003487542344409335116345901636489236304922025984, 94144181003044789170458521341514749139771329008640, -674432073615278816507006811002745905101290483058512]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_163 : V := ![20481605202476320840044197767876303466129570554153568, 10421460985658836627087497519582722482756595040120516, 5307233521392790858157992396276176596297739050519724, 2705033371609112124353971635871249551839858079839744, 1379848612661778938140711760410828135171849701364224, 704423639200461517081410768878154689195081416435200, 359889477023230393224045630616766677593661496898048, 184003487542344409335116345901636489236304922025984, -1254719966227512843843555100663977061062809637108384]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_164 : V := ![40288778331337362863581388724749861027157850625248624, 20481605202476320840044197767876303466129570554153568, 10421460985658836627087497519582722482756595040120516, 5307233521392790858157992396276176596297739050519724, 2705033371609112124353971635871249551839858079839744, 1379848612661778938140711760410828135171849701364224, 704423639200461517081410768878154689195081416435200, 359889477023230393224045630616766677593661496898048, -2325436444912681278351993855426317632889314352190784]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_165 : V := ![79322836696447212883319222348835744993252891613388864, 40288778331337362863581388724749861027157850625248624, 20481605202476320840044197767876303466129570554153568, 10421460985658836627087497519582722482756595040120516, 5307233521392790858157992396276176596297739050519724, 2705033371609112124353971635871249551839858079839744, 1379848612661778938140711760410828135171849701364224, 704423639200461517081410768878154689195081416435200, -4290983412802132163479942080235868588184967207483520]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_166 : V := ![156320236947981744488286450842245172353616468874586944, 79322836696447212883319222348835744993252891613388864, 40288778331337362863581388724749861027157850625248624, 20481605202476320840044197767876303466129570554153568, 10421460985658836627087497519582722482756595040120516, 5307233521392790858157992396276176596297739050519724, 2705033371609112124353971635871249551839858079839744, 1379848612661778938140711760410828135171849701364224, -7877543186403802809878473391593582487174852998531840]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_167 : V := ![308349490483161356813092959604254476119047970541690368, 156320236947981744488286450842245172353616468874586944, 79322836696447212883319222348835744993252891613388864, 40288778331337362863581388724749861027157850625248624, 20481605202476320840044197767876303466129570554153568, 10421460985658836627087497519582722482756595040120516, 5307233521392790858157992396276176596297739050519724, 2705033371609112124353971635871249551839858079839744, -14375237760145826681616235022776336839177856295699456]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_168 : V := ![608821437779918910816307445816915369750921088084848896, 308349490483161356813092959604254476119047970541690368, 156320236947981744488286450842245172353616468874586944, 79322836696447212883319222348835744993252891613388864, 40288778331337362863581388724749861027157850625248624, 20481605202476320840044197767876303466129570554153568, 10421460985658836627087497519582722482756595040120516, 5307233521392790858157992396276176596297739050519724, -26045442148682541238878498409681424126515854509559168]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_169 : V := ![1203267637799691994950998656611054402662664319875998336, 608821437779918910816307445816915369750921088084848896, 308349490483161356813092959604254476119047970541690368, 156320236947981744488286450842245172353616468874586944, 79322836696447212883319222348835744993252891613388864, 40288778331337362863581388724749861027157850625248624, 20481605202476320840044197767876303466129570554153568, 10421460985658836627087497519582722482756595040120516, -46783650775972291619599004423086671656733969968598612]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_170 : V := ![2380489833450701448663118814812427381198812785242437504, 1203267637799691994950998656611054402662664319875998336, 608821437779918910816307445816915369750921088084848896, 308349490483161356813092959604254476119047970541690368, 156320236947981744488286450842245172353616468874586944, 79322836696447212883319222348835744993252891613388864, 40288778331337362863581388724749861027157850625248624, 20481605202476320840044197767876303466129570554153568, -83145840566285746612110511326590620830711344897076708]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_171 : V := ![4714196016125430605706638625201768090740891600516276396, 2380489833450701448663118814812427381198812785242437504, 1203267637799691994950998656611054402662664319875998336, 608821437779918910816307445816915369750921088084848896, 308349490483161356813092959604254476119047970541690368, 156320236947981744488286450842245172353616468874586944, 79322836696447212883319222348835744993252891613388864, 40288778331337362863581388724749861027157850625248624, -145810075930095172384176824885304938195293119239999848]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_172 : V := ![9345246191684575464801166739076945560651071856135476084, 4714196016125430605706638625201768090740891600516276396, 2380489833450701448663118814812427381198812785242437504, 1203267637799691994950998656611054402662664319875998336, 608821437779918910816307445816915369750921088084848896, 308349490483161356813092959604254476119047970541690368, 156320236947981744488286450842245172353616468874586944, 79322836696447212883319222348835744993252891613388864, -251331373528852981904772261045860015363428387854751072]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_173 : V := ![18544682307439055757218156653268586183106850593030952320, 9345246191684575464801166739076945560651071856135476084, 4714196016125430605706638625201768090740891600516276396, 2380489833450701448663118814812427381198812785242437504, 1203267637799691994950998656611054402662664319875998336, 608821437779918910816307445816915369750921088084848896, 308349490483161356813092959604254476119047970541690368, 156320236947981744488286450842245172353616468874586944, -423339910361258750926225299742884285733603884096113280]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_174 : V := ![36838033241349258532531541045491312350850272798207153568, 18544682307439055757218156653268586183106850593030952320, 9345246191684575464801166739076945560651071856135476084, 4714196016125430605706638625201768090740891600516276396, 2380489833450701448663118814812427381198812785242437504, 1203267637799691994950998656611054402662664319875998336, 608821437779918910816307445816915369750921088084848896, 308349490483161356813092959604254476119047970541690368, -690359583774535757364164148643523399113591299317639616]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_175 : V := ![73252726572337258314136856791239740415966941712318193856, 36838033241349258532531541045491312350850272798207153568, 18544682307439055757218156653268586183106850593030952320, 9345246191684575464801166739076945560651071856135476084, 4714196016125430605706638625201768090740891600516276396, 2380489833450701448663118814812427381198812785242437504, 1203267637799691994950998656611054402662664319875998336, 608821437779918910816307445816915369750921088084848896, -1072369677065910157915235337682792322108134628093588864]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_176 : V := ![145815093560899980870909549433835957432820292125318748096, 73252726572337258314136856791239740415966941712318193856, 36838033241349258532531541045491312350850272798207153568, 18544682307439055757218156653268586183106850593030952320, 9345246191684575464801166739076945560651071856135476084, 4714196016125430605706638625201768090740891600516276396, 2380489833450701448663118814812427381198812785242437504, 1203267637799691994950998656611054402662664319875998336, -1535917916351901405014163229548669274465348168100328832]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_177 : V := ![290557817444734051583903863529989122543532449622545907328, 145815093560899980870909549433835957432820292125318748096, 73252726572337258314136856791239740415966941712318193856, 36838033241349258532531541045491312350850272798207153568, 18544682307439055757218156653268586183106850593030952320, 9345246191684575464801166739076945560651071856135476084, 4714196016125430605706638625201768090740891600516276396, 2380489833450701448663118814812427381198812785242437504, -1868568194904110815077327802486284146268032016324659328]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_178 : V := ![579579716973116201762793563830429575812599551076991485824, 290557817444734051583903863529989122543532449622545907328, 145815093560899980870909549433835957432820292125318748096, 73252726572337258314136856791239740415966941712318193856, 36838033241349258532531541045491312350850272798207153568, 18544682307439055757218156653268586183106850593030952320, 9345246191684575464801166739076945560651071856135476084, 4714196016125430605706638625201768090740891600516276396, -1356646556357520181491536790160140911337251247406881152]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private def row_179 : V := ![1157290865751328292710509799858372867478931070137658312320, 579579716973116201762793563830429575812599551076991485824, 290557817444734051583903863529989122543532449622545907328, 145815093560899980870909549433835957432820292125318748096, 73252726572337258314136856791239740415966941712318193856, 36838033241349258532531541045491312350850272798207153568, 18544682307439055757218156653268586183106850593030952320, 9345246191684575464801166739076945560651071856135476084, 2000902903410390242723565044881486268066389105702514092]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def tableData : Array V := #[row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18, row_19, row_20, row_21, row_22, row_23, row_24, row_25, row_26, row_27, row_28, row_29, row_30, row_31, row_32, row_33, row_34, row_35, row_36, row_37, row_38, row_39, row_40, row_41, row_42, row_43, row_44, row_45, row_46, row_47, row_48, row_49, row_50, row_51, row_52, row_53, row_54, row_55, row_56, row_57, row_58, row_59, row_60, row_61, row_62, row_63, row_64, row_65, row_66, row_67, row_68, row_69, row_70, row_71, row_72, row_73, row_74, row_75, row_76, row_77, row_78, row_79, row_80, row_81, row_82, row_83, row_84, row_85, row_86, row_87, row_88, row_89, row_90, row_91, row_92, row_93, row_94, row_95, row_96, row_97, row_98, row_99, row_100, row_101, row_102, row_103, row_104, row_105, row_106, row_107, row_108, row_109, row_110, row_111, row_112, row_113, row_114, row_115, row_116, row_117, row_118, row_119, row_120, row_121, row_122, row_123, row_124, row_125, row_126, row_127, row_128, row_129, row_130, row_131, row_132, row_133, row_134, row_135, row_136, row_137, row_138, row_139, row_140, row_141, row_142, row_143, row_144, row_145, row_146, row_147, row_148, row_149, row_150, row_151, row_152, row_153, row_154, row_155, row_156, row_157, row_158, row_159, row_160, row_161, row_162, row_163, row_164, row_165, row_166, row_167, row_168, row_169, row_170, row_171, row_172, row_173, row_174, row_175, row_176, row_177, row_178, row_179]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def table (i : Fin 180) : V := tableData[i.val]'(by change i.val < 180; exact i.isLt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem step_chunk_0 : ∀ n : Fin 30, ∀ i : Fin 9, table ⟨n.val+0+1,by omega⟩ i = (M (table ⟨n.val+0,by omega⟩)+cost (n.val+0)) i := by decide +kernel
private theorem d6sync635 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem step_chunk_30 : ∀ n : Fin 30, ∀ i : Fin 9, table ⟨n.val+30+1,by omega⟩ i = (M (table ⟨n.val+30,by omega⟩)+cost (n.val+30)) i := by decide +kernel
private theorem d6sync636 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem step_chunk_60 : ∀ n : Fin 30, ∀ i : Fin 9, table ⟨n.val+60+1,by omega⟩ i = (M (table ⟨n.val+60,by omega⟩)+cost (n.val+60)) i := by decide +kernel
private theorem d6sync637 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem step_chunk_90 : ∀ n : Fin 30, ∀ i : Fin 9, table ⟨n.val+90+1,by omega⟩ i = (M (table ⟨n.val+90,by omega⟩)+cost (n.val+90)) i := by decide +kernel
private theorem d6sync638 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem step_chunk_120 : ∀ n : Fin 30, ∀ i : Fin 9, table ⟨n.val+120+1,by omega⟩ i = (M (table ⟨n.val+120,by omega⟩)+cost (n.val+120)) i := by decide +kernel
private theorem d6sync639 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
private theorem step_chunk_150 : ∀ n : Fin 29, ∀ i : Fin 9, table ⟨n.val+150+1,by omega⟩ i = (M (table ⟨n.val+150,by omega⟩)+cost (n.val+150)) i := by decide +kernel
private theorem d6sync640 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem table_start : table 0 = q 0 := by decide +kernel
private theorem d6sync641 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem table_step (n : Fin 179) :
    table n.succ = M (table n.castSucc)+cost n.val := by
  funext i
  have hs : n.succ = (⟨n.val+1,by omega⟩ : Fin 180) := by apply Fin.ext; rfl
  have hc : n.castSucc = (⟨n.val,by omega⟩ : Fin 180) := by apply Fin.ext; rfl
  rw [hs,hc]
  by_cases h0 : n.val < 30
  · simpa only [Fin.val_mk,Nat.add_zero] using step_chunk_0 ⟨n.val,h0⟩ i
  by_cases h1 : n.val < 60
  · have hn : n.val-30+30 = n.val := by omega
    simpa only [Fin.val_mk,hn] using step_chunk_30 ⟨n.val-30,by omega⟩ i
  by_cases h2 : n.val < 90
  · have hn : n.val-60+60 = n.val := by omega
    simpa only [Fin.val_mk,hn] using step_chunk_60 ⟨n.val-60,by omega⟩ i
  by_cases h3 : n.val < 120
  · have hn : n.val-90+90 = n.val := by omega
    simpa only [Fin.val_mk,hn] using step_chunk_90 ⟨n.val-90,by omega⟩ i
  by_cases h4 : n.val < 150
  · have hn : n.val-120+120 = n.val := by omega
    simpa only [Fin.val_mk,hn] using step_chunk_120 ⟨n.val-120,by omega⟩ i
  · have hn : n.val-150+150 = n.val := by omega
    simpa only [Fin.val_mk,hn] using step_chunk_150 ⟨n.val-150,by omega⟩ i
private theorem d6sync642 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem table_last : ∀ i : Fin 9, 0 ≤ table (Fin.last 179) i := by decide +kernel
private theorem d6sync643 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem table_agrees : ∀ n (hn : n ≤ 179), q n = table ⟨n,by omega⟩ := by
  intro n
  induction n with
  | zero => intro hn; exact table_start.symm
  | succ n ih =>
    intro hn
    rw [q,ih (by omega)]
    exact (table_step ⟨n,by omega⟩).symm
private theorem d6sync644 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem positive_tail : ∀ k : ℕ, (fun _ => 0) ≤ q (179+k) := by
  intro k
  induction k with
  | zero =>
    rw [Nat.add_zero,table_agrees 179 (by omega)]
    exact table_last
  | succ k ih =>
    change (fun _ => 0) ≤ q ((179+k)+1)
    rw [q]
    exact positive_step _ _ ih
private theorem d6sync645 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem count_identity (P R : ℕ → V)
    (h0 : q 0 = fun i => 1000000*P 0 i-1059284*R 0 i)
    (hP : ∀ n, P (n+1) = M (P n)+![1,0,0,0,0,0,0,0,if n%8=7 then 2 else 0])
    (hR : ∀ n, R (n+1) = M (R n)) :
    ∀ n, q n = fun i => 1000000*P n i-1059284*R n i := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [q,ih,hP,hR]
    funext i
    fin_cases i <;> simp [M,cost,Pi.add_apply] <;> (try split_ifs) <;> ring
private theorem d6sync646 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem count_tail (P R : ℕ → V)
    (h0 : q 0 = fun i => 1000000*P 0 i-1059284*R 0 i)
    (hP : ∀ n, P (n+1) = M (P n)+![1,0,0,0,0,0,0,0,if n%8=7 then 2 else 0])
    (hR : ∀ n, R (n+1) = M (R n)) :
    ∀ k i, 1059284*R (179+k) i ≤ 1000000*P (179+k) i := by
  intro k i
  have h := positive_tail k i
  rw [count_identity P R h0 hP hR] at h
  dsimp at h
  omega
private theorem d6sync647 : True := True.intro
end

end D6.RichLower


namespace D6.RichRootDefs

noncomputable abbrev factor := @_root_.OMA.S_arxiv_2611_13676.factor
noncomputable abbrev palindromicFactors := @_root_.OMA.S_arxiv_2611_13676.palindromicFactors
noncomputable abbrev IsRich := @_root_.OMA.S_arxiv_2611_13676.IsRich
noncomputable abbrev Exponents := @_root_.OMA.S_arxiv_2611_13676.Exponents
noncomputable abbrev criticalExponent := @_root_.OMA.S_arxiv_2611_13676.criticalExponent
noncomputable abbrev asymptoticExponent := @_root_.OMA.S_arxiv_2611_13676.asymptoticExponent
noncomputable abbrev repetitionThreshold := @_root_.OMA.S_arxiv_2611_13676.repetitionThreshold
noncomputable abbrev substitution := @_root_.OMA.S_arxiv_2611_13676.substitution
noncomputable abbrev iterateFromZero := @_root_.OMA.S_arxiv_2611_13676.iterateFromZero
noncomputable abbrev IsSubstitutionWord := @_root_.OMA.S_arxiv_2611_13676.IsSubstitutionWord

end D6.RichRootDefs

namespace D6.RichLowerPeriod
open List
variable {α β : Type*}
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Periodic (w : List α) (p : ℕ) : Prop := ∀ i : ℕ, i+p<w.length → w[i]?=w[i+p]?

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem of_return {p C : List α} (hpre : p <+: C) (hsuf : p <:+ C) :
    Periodic C (C.length-p.length) := by
  obtain ⟨R,hR⟩ := hpre
  obtain ⟨U,hU⟩ := hsuf
  have hle : p.length≤C.length := by
    have hh := congrArg List.length hR
    simp only [List.length_append] at hh
    omega
  let q := C.length-p.length
  have hUl : U.length=q := by
    have hh := congrArg List.length hU
    simp only [List.length_append] at hh
    dsimp [q]
    omega
  change Periodic C q
  intro i hi
  have hip : i<p.length := by dsimp [q] at hi; omega
  calc
    C[i]?=p[i]? := by rw [←hR,List.getElem?_append_left hip]
    _ = C[i+q]? := by
      have hidx : U.length ≤ i + q := by omega
      rw [←hU,List.getElem?_append_right hidx]
      congr 1
      omega
private theorem d6sync648 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem map (f : α → β) {w : List α} {p : ℕ} (hw : Periodic w p) : Periodic (w.map f) p := by
  intro i hi
  have h := congrArg (Option.map f) (hw i (by simpa using hi))
  simpa only [List.getElem?_map] using h
private theorem d6sync649 : True := True.intro
end

end D6.RichLowerPeriod

namespace D6.RichActualLower
open List D6.RichLowerWords

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem counts_length (v : List (Fin 9)) : ∑ i : Fin 9, counts v i=(v.length : ℤ) := by
  induction v with
  | nil => simp [counts]
  | cons a v ih =>
    rw [counts_cons]
    simp [Pi.add_apply,Finset.sum_add_distrib,unit,eq_comm,ih,add_comm]
private theorem d6sync650 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Pvec (n : ℕ) : Fin 9 → ℤ := counts (poly n)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
def Rvec (n : ℕ) : Fin 9 → ℤ := counts (ret n)-counts (poly n)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem numeric_start : D6.RichLower.q 0 = fun i => 1000000*Pvec 0 i-1059284*Rvec 0 i := by
  funext i
  fin_cases i <;> decide +kernel
private theorem d6sync651 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem numeric_poly (n : ℕ) : Pvec (n+1)=D6.RichLower.M (Pvec n)+
    ![1,0,0,0,0,0,0,0,if n%8=7 then 2 else 0] := counts_poly n
private theorem d6sync652 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem numeric_ret (n : ℕ) : Rvec (n+1)=D6.RichLower.M (Rvec n) := counts_period n
private theorem d6sync653 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ratio_integer (k : ℕ) :
    2059284*((ret (179+k)).length-(poly (179+k)).length)≤1000000*(ret (179+k)).length := by
  have hh := D6.RichLower.count_tail Pvec Rvec numeric_start numeric_poly numeric_ret k
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i hi => hh i)
  simp only [Pvec,Rvec,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,
    ←Finset.mul_sum,counts_length] at hs
  obtain ⟨R,hR⟩ := ret_prefix (179+k)
  have hlen : (poly (179+k)).length≤(ret (179+k)).length := by
    rw [hR]
    simp
  have hc : (((ret (179+k)).length-(poly (179+k)).length : ℕ) : ℤ)=
      ((ret (179+k)).length : ℤ)-(poly (179+k)).length := by omega
  have hNat : (2059284 : ℤ)*((ret (179+k)).length-(poly (179+k)).length : ℕ)≤
      1000000*((ret (179+k)).length : ℤ) := by omega
  exact_mod_cast hNat
private theorem d6sync654 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem unbounded_repetitions (u : ℕ → ℕ)
    (hu : ∀ k, List.ofFn (fun j : Fin (D6.RichSubstitution.iterateFromZero 9 k).length => u j.val)=
      D6.RichSubstitution.iterateFromZero 9 k) :
    ∀ N : ℕ, ∃ i len p : ℕ, 0<len ∧ 0<p ∧ N≤p ∧
      (∀ j : ℕ, j+p<len → u (i+j)=u (i+j+p)) ∧ 2059284*p≤1000000*len := by
  intro N
  let n := 179+N
  let p := (ret n).length-(poly n).length
  have hp : 0<p := by have hh := period_length n; dsimp [p]; omega
  have hN : N≤p := by have hh := period_length n; dsimp [p,n] at hh ⊢; omega
  have hlen : 0<(ret n).length := by dsimp [p] at hp; omega
  obtain ⟨R,hR⟩ := ret_prefix n
  have hpre : poly n <+: ret n := ⟨8::R,hR.symm⟩
  have hper : D6.RichLowerPeriod.Periodic (ret n) p := D6.RichLowerPeriod.of_return hpre (ret_suffix n)
  have hmap := D6.RichLowerPeriod.map Fin.val hper
  obtain ⟨i,hi⟩ := D6.RichEmbedding.actual_factor u hu (ret n) (ret_member n)
  refine ⟨i,(ret n).length,p,hlen,hp,hN,?_,ratio_integer N⟩
  intro j hj
  have hh := hmap j (by simpa using hj)
  rw [←hi] at hh
  have hj0 : j<(ret n).length := by omega
  simp only [List.getElem?_ofFn,dif_pos hj0,dif_pos hj] at hh
  have he := Option.some.inj hh
  simpa only [Nat.add_assoc] using he
private theorem d6sync655 : True := True.intro
end

end D6.RichActualLower

namespace D6.RichExactLower
open scoped ENNReal
open D6.RichRootDefs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
noncomputable def lower : ℝ≥0∞ := 2059284/1000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ratio_lower (len p : ℕ) (hp : 0<p) (hi : 2059284*p≤1000000*len) :
    lower≤(len : ℝ≥0∞)/p := by
  unfold lower
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast Nat.ne_of_gt hp)) (Or.inl (by simp))).mpr
  have he : ((2059284 : ℝ≥0∞)/1000000)*p=(2059284*p)/1000000 := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [he]
  apply (ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  have hh : (2059284 : ℝ≥0∞)*p≤1000000*len := by exact_mod_cast hi
  simpa [mul_comm] using hh
private theorem d6sync656 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem target_iterate_eq (k : ℕ) : OMA.S_arxiv_2611_13676.iterateFromZero 9 k=D6.RichSubstitution.iterateFromZero 9 k := by
  have hsub : OMA.S_arxiv_2611_13676.substitution 9 = D6.RichSubstitution.substitution 9 := by
    funext i
    rfl
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [OMA.S_arxiv_2611_13676.iterateFromZero.eq_def,D6.RichSubstitution.iterateFromZero]
    simpa only [Nat.add_one,ih,hsub]
private theorem d6sync657 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem asymptotic_lower (u : ℕ → ℕ) (hu : IsSubstitutionWord 9 u) :
    lower≤asymptoticExponent u := by
  have hu' : ∀ k, List.ofFn (fun j : Fin (D6.RichSubstitution.iterateFromZero 9 k).length => u j.val)=
      D6.RichSubstitution.iterateFromZero 9 k := by
    intro k
    simpa only [factor,OMA.S_arxiv_2611_13676.factor,Nat.zero_add,target_iterate_eq,Fin.val_cast] using hu k
  classical
  unfold asymptoticExponent OMA.S_arxiv_2611_13676.asymptoticExponent
  split_ifs
  · exact le_top
  · apply le_iInf
    intro N
    obtain ⟨i,len,p,hlen,hp,hN,hper,hineq⟩ := D6.RichActualLower.unbounded_repetitions u hu' N
    have hm : (len : ℝ≥0∞)/p ∈ Exponents u N := ⟨i,len,p,hlen,hp,hN,hper,rfl⟩
    exact (ratio_lower len p hp hineq).trans (le_sSup hm)
private theorem d6sync658 : True := True.intro
end

end D6.RichExactLower


namespace D6.RichRootFinish
open D6.RichRootDefs
open scoped ENNReal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
noncomputable def upper : ℝ≥0∞ := 1320/641

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ratio_upper (len p : ℕ) (hp : 0<p) (hineq : 641*len≤1320*p) :
    (len : ℝ≥0∞)/p≤upper := by
  apply (ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast Nat.ne_of_gt hp))
    (Or.inl (by simp))).mpr
  have he : upper*p=(1320*p)/641 := by
    unfold upper
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [he]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  have hh : (641 : ℝ≥0∞)*len≤1320*p := by exact_mod_cast hineq
  simpa only [mul_comm] using hh
private theorem d6sync659 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem critical_upper {α : Type} (w : ℕ → α)
    (hperiod : ∀ i len p : ℕ, 0<p →
      (∀ j : ℕ, j+p<len → w (i+j)=w (i+j+p)) → 641*len≤1320*p) :
    criticalExponent w≤upper := by
  apply sSup_le
  rintro e ⟨i,len,p,hlen,hp,hN,hper,rfl⟩
  exact ratio_upper len p hp (hperiod i len p hp hper)
private theorem d6sync660 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem strict_gap : upper<D6.RichExactLower.lower := by
  unfold upper D6.RichExactLower.lower
  apply (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  have he : (2059284 : ℝ≥0∞)/1000000*641=(2059284*641)/1000000 := by
    simp only [div_eq_mul_inv]
    ac_rfl
  rw [he]
  apply (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr
  exact_mod_cast (by norm_num : (1320 : ℕ)*1000000<2059284*641)
private theorem d6sync661 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem refutation_of_candidate (w : ℕ → Fin 5) (hrich : IsRich w)
    (hperiod : ∀ i len p : ℕ, 0<p →
      (∀ j : ℕ, j+p<len → w (i+j)=w (i+j+p)) → 641*len≤1320*p) :
    ¬(∀ d : ℕ, 2≤d → ∃ u : ℕ → ℕ, IsSubstitutionWord (2*d-1) u ∧
      repetitionThreshold d=asymptoticExponent u) := by
  intro hroot
  obtain ⟨u,hu,he⟩ := hroot 5 (by omega)
  have hlu : D6.RichExactLower.lower≤asymptoticExponent u :=
    D6.RichExactLower.asymptotic_lower u hu
  have hrw : repetitionThreshold 5≤criticalExponent w :=
    sInf_le ⟨w,hrich,rfl⟩
  have huw := critical_upper w hperiod
  rw [←he] at hlu
  exact (not_le_of_gt strict_gap) (hlu.trans (hrw.trans huw))
private theorem d6sync662 : True := True.intro
end

end D6.RichRootFinish


namespace D6.RichCandidateFinish
open List D6.RichRootDefs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem ofFn_periodic {α : Type} (w : ℕ → α) (i len p : ℕ)
    (hper : ∀ j : ℕ, j+p<len → w (i+j)=w (i+j+p)) :
    D6.RichPeriodic.Periodic (List.ofFn (fun j : Fin len => w (i+j.val))) p := by
  intro j hj
  simp only [List.length_ofFn] at hj
  have hj₁ : j<len := by omega
  simp only [List.getElem?_ofFn,dif_pos hj₁,dif_pos hj]
  simpa only [Nat.add_assoc] using congrArg some (hper j hj)
private theorem d6sync663 : True := True.intro
end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
mutual
theorem candidate_refutes :
    ¬(∀ d : ℕ, 2≤d → ∃ u : ℕ → ℕ, IsSubstitutionWord (2*d-1) u ∧
      repetitionThreshold d=asymptoticExponent u) := by
  obtain ⟨w,hrich,hfac⟩ := D6.RichCandidateWord.candidate D6.RichCodedRich.language_rich
  apply D6.RichRootFinish.refutation_of_candidate w
  · intro i n
    change (D6.RichPalindromes.palindromicFactors
      (List.ofFn (fun j : Fin n => w (i+j.val)))).card=n+1
    exact hrich i n
  · intro i len p hp hper
    have hW := hfac i len
    have hper' := ofFn_periodic (fun j => (w j).val) i len p
      (by intro j hj; exact congrArg Fin.val (hper j hj))
    have hmap : (List.ofFn (fun j : Fin len => w (i+j.val))).map Fin.val=
        List.ofFn (fun j : Fin len => (w (i+j.val)).val) := by simp only [List.map_ofFn,Function.comp_def]
    rw [hmap] at hW
    have hh := D6.RichAllUpper.language_period_bound _ hW p hp hper'
    simpa only [List.length_ofFn] using hh
private theorem d6sync664 : True := True.intro
end

end D6.RichCandidateFinish

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_13676.main) := by
  change ¬ (∀ d : ℕ, 2≤d → ∃ u : ℕ → ℕ,
    D6.RichRootDefs.IsSubstitutionWord (2*d-1) u ∧
      D6.RichRootDefs.repetitionThreshold d=D6.RichRootDefs.asymptoticExponent u)
  exact D6.RichCandidateFinish.candidate_refutes

/- Uses: #53911 (@mjkang-estrella), generic marker/context parsing. Full credits in the PR body. -/
