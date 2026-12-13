import OMAStatements.S_arxiv_1806_05271



/-!
A counterexample to Conjecture 1.5 of DeBiasio, Krueger and Sarkozy,
Large monochromatic components in multicolored bipartite graphs,
Journal of Graph Theory 94 (2020), 117-130, DOI 10.1002/jgt.22510.

There are 40 vertices on each side and three colors. Vertices carry one
component label per color. Cross edges join pairs sharing at least one label;
choose any such color for each edge. The two minimum degrees are at least
31 and 32, hence strictly exceed 3*40/4. Every color class preserves its label
along walks, and every label fiber has at most 26 vertices. Thus every
monochromatic component has at most 26 vertices, below 80/3.

The explicit data uses eight left types and nine right types. All degree and
fiber bounds are kernel computations. The witness was independently found
by perturbing the paper's extremal construction and taking a twofold blow-up
with one vertex transferred between two right types.

Credit: @MattGaiser. Statement formalization: @SudharsanAnimations, PR #71824.
-/

namespace D6Bip
open Finset
open OMA.S_arxiv_1806_05271

abbrev V := Fin 40 ⊕ Fin 40

def leftCodes : Array ℕ := #[2, 52, 35, 53, 44, 29, 26, 50]

def leftType (v : Fin 40) : Fin 8 :=
  if v.val < 2 then 0
  else if v.val < 6 then 1
  else if v.val < 14 then 2
  else if v.val < 22 then 3
  else if v.val < 26 then 4
  else if v.val < 34 then 5
  else if v.val < 38 then 6
  else 7

def rightCodes : Array ℕ := #[62, 38, 16, 37, 23, 33, 17, 63, 41]

def rightType (v : Fin 40) : Fin 9 :=
  if v.val < 8 then 0
  else if v.val < 17 then 1
  else if v.val < 25 then 2
  else if v.val < 26 then 3
  else if v.val < 28 then 4
  else if v.val < 30 then 5
  else if v.val < 34 then 6
  else if v.val < 38 then 7
  else 8

def code : V → ℕ
  | Sum.inl v => leftCodes[(leftType v).val]!
  | Sum.inr v => rightCodes[(rightType v).val]!

def labelCode (a : ℕ) (c : Fin 3) : Fin 4 :=
  ⟨(a / 4 ^ c.val) % 4,Nat.mod_lt _ (by decide)⟩

def label (v : V) (c : Fin 3) : Fin 4 := labelCode (code v) c

def compatible (u v : V) : Prop := ∃ c : Fin 3, label u c = label v c

instance : DecidableRel compatible := fun u v =>
  inferInstanceAs (Decidable (∃ c : Fin 3, label u c = label v c))

def G : SimpleGraph V where
  Adj u v := match u,v with
    | Sum.inl _, Sum.inr _ => compatible u v
    | Sum.inr _, Sum.inl _ => compatible u v
    | _,_ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact h.elim
    · obtain ⟨c,hc⟩ := h; exact ⟨c,hc.symm⟩
    · obtain ⟨c,hc⟩ := h; exact ⟨c,hc.symm⟩
    · exact h.elim⟩
  loopless := ⟨by intro v; cases v <;> simp⟩

instance : DecidableRel G.Adj := fun u v => by
  cases u <;> cases v <;> dsimp [G] <;> infer_instance

theorem bipartite : IsXYBipartite G := by
  constructor <;> intro x y h <;> exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem left_type_count : ∀ a : Fin 8,
    31 ≤ (univ.filter (fun j : Fin 40 =>
      ∃ c : Fin 3, labelCode leftCodes[a.val]! c = label (Sum.inr j) c)).card := by
  decide +kernel

theorem left_count (i : Fin 40) :
    31 ≤ (univ.filter (fun j : Fin 40 => compatible (Sum.inl i) (Sum.inr j))).card :=
  left_type_count (leftType i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem right_type_count : ∀ a : Fin 9,
    32 ≤ (univ.filter (fun i : Fin 40 =>
      ∃ c : Fin 3, labelCode rightCodes[a.val]! c = label (Sum.inl i) c)).card := by
  decide +kernel

theorem right_count (j : Fin 40) :
    32 ≤ (univ.filter (fun i : Fin 40 => compatible (Sum.inr j) (Sum.inl i))).card :=
  right_type_count (rightType j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem fiber_count : ∀ (c : Fin 3) (a : Fin 4),
    (univ.filter (fun v : V => label v c = a)).card ≤ 26 := by
  decide +kernel


theorem ncard_pred {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    {a | P a}.ncard = (univ.filter P).card := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  congr 1
  ext a
  simp

theorem left_degrees : ∀ i : Fin 40, 3 * 40 < 4 * degXY G i := by
  intro i
  have h := left_count i
  have he : degXY G i =
      (univ.filter (fun j : Fin 40 => compatible (Sum.inl i) (Sum.inr j))).card :=
    ncard_pred (fun j => G.Adj (Sum.inl i) (Sum.inr j))
  rw [he]
  omega

theorem right_degrees : ∀ j : Fin 40, 3 * 40 < 4 * degYX G j := by
  intro j
  have h := right_count j
  have he : degYX G j =
      (univ.filter (fun i : Fin 40 => compatible (Sum.inr j) (Sum.inl i))).card := by
    rw [degYX,ncard_pred]
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.choose,h.choose_spec.symm⟩,
      fun h => ⟨h.choose,h.choose_spec.symm⟩⟩
  rw [he]
  omega

def Fits (i : Fin 3) (e : Sym2 V) : Prop :=
  ∀ u v, e = s(u,v) → label u i = label v i

theorem edge_fits (e : Sym2 V) : e ∈ G.edgeSet → ∃ i, Fits i e := by
  refine Sym2.inductionOn e ?_
  intro u v he
  have ha : G.Adj u v := by simpa using he
  have hh : compatible u v := by
    cases u <;> cases v
    · exact ha.elim
    · exact ha
    · exact ha
    · exact ha.elim
  obtain ⟨i,hi⟩ := hh
  refine ⟨i,?_⟩
  intro a b hab
  simp only [Sym2.eq,Sym2.rel_iff',Prod.mk.injEq,Prod.swap_prod_mk] at hab
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hi
  · exact hi.symm

noncomputable def coloring (e : G.edgeSet) : Fin 3 :=
  Classical.choose (edge_fits e.val e.property)

theorem coloring_fits (e : G.edgeSet) : Fits (coloring e) e.val :=
  Classical.choose_spec (edge_fits e.val e.property)

theorem colored_label {i : Fin 3} {u v : V}
    (h : (colorGraph G coloring i).Adj u v) : label u i = label v i := by
  rw [colorGraph,SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨he,hi⟩ := h.1
  have hf := coloring_fits ⟨s(u,v),he⟩ u v rfl
  simpa only [hi] using hf

theorem reachable_label {i : Fin 3} {u v : V}
    (h : (colorGraph G coloring i).Reachable u v) : label u i = label v i := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (colored_label h).trans ih

theorem component_bound (i : Fin 3) (C : (colorGraph G coloring i).ConnectedComponent) :
    C.supp.ncard ≤ 26 := by
  classical
  obtain ⟨u,hu⟩ := C.nonempty_supp
  have hs : C.supp ⊆ {v | label v i = label u i} := by
    intro v hv
    exact reachable_label (C.reachable_of_mem_supp hv hu)
  calc
    C.supp.ncard ≤ {v | label v i = label u i}.ncard := Set.ncard_le_ncard hs
    _ = (univ.filter (fun v : V => label v i = label u i)).card := ncard_pred _
    _ ≤ 26 := fiber_count i (label u i)


theorem root_disproof : ¬ (
    ∀ (r m n : ℕ) (H : SimpleGraph (Fin m ⊕ Fin n)), 3 ≤ r → 0 < m + n →
      IsXYBipartite H →
      (∀ x : Fin m, r * n < (r + 1) * degXY H x) →
      (∀ y : Fin n, r * m < (r + 1) * degYX H y) →
      ∀ c : H.edgeSet → Fin r, ∃ (i : Fin r) (C : (colorGraph H c i).ConnectedComponent),
        m + n ≤ r * C.supp.ncard) := by
  intro hall
  obtain ⟨i,C,hC⟩ := hall 3 40 40 G (by omega) (by omega) bipartite
    left_degrees right_degrees coloring
  have hb := component_bound i C
  omega

end D6Bip

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1806_05271.main) :=
  D6Bip.root_disproof
