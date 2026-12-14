import OMAStatements.S_arxiv_2207_01224

open OMA.S_arxiv_2207_01224 Filter
open scoped BigOperators Topology

namespace VoterPair

/- Both graphs have a universal root. Removing it leaves two disjoint triangles
in G and a six-cycle in H. Flip exchanges corresponding vertices of the triangles. -/
private def edge (cross : Bool) (i j : Fin 7) : Bool := decide (i ≠ j ∧
  (i = 0 ∨ j = 0 ∨ ((i.val-1)%3 ≠ (j.val-1)%3 ∧
    (decide ((i.val-1)/3 ≠ (j.val-1)/3) = cross))))

private def graph (cross : Bool) : SimpleGraph (Fin 7) where
  Adj i j := edge cross i j = true
  symm := ⟨by cases cross <;> decide +kernel⟩
  loopless := ⟨by cases cross <;> decide +kernel⟩

private def flip : Fin 7 → Fin 7 := ![0,4,5,6,1,2,3]
private lemma invol : ∀ i, flip (flip i) = i := by decide +kernel
private def perm : Equiv.Perm (Fin 7) := ⟨flip,flip,invol,invol⟩

private def rename (a : Config 7) : Config 7 := fun i => a (flip i)
private lemma rename_twice (a : Config 7) : rename (rename a) = a := by
  funext i
  simp [rename,invol]
private def configs : Equiv.Perm (Config 7) := ⟨rename,rename,rename_twice,rename_twice⟩

private lemma adjLeft : ∀ i j, (graph true).Adj (flip i) j ↔ (graph false).Adj i j := by
  change ∀ i j, edge true (flip i) j = true ↔ edge false i j = true
  decide +kernel

private lemma adjRight : ∀ i j, (graph true).Adj i j ↔ (graph false).Adj i (flip j) := by
  change ∀ i j, edge true i j = true ↔ edge false i (flip j) = true
  decide +kernel

private lemma rowLeft (ε : ℝ) (a : Config 7) (i : Fin 7) (v : Bool) :
    row (graph true) ε a (flip i) v = row (graph false) ε a i v := by
  have he : (graph true).Adj (flip i) = (graph false).Adj i :=
    funext (fun j => propext (adjLeft i j))
  classical
  exact congrArg (fun p : Fin 7 → Prop => ε/2 + (1-ε) *
    (∑ j, if p j ∧ a j = v then (1:ℝ) else 0) / (∑ j, if p j then (1:ℝ) else 0)) he

private lemma rowRight (ε : ℝ) (a : Config 7) (i : Fin 7) (v : Bool) :
    row (graph true) ε (rename a) i v = row (graph false) ε a i v := by
  classical
  let f := fun j => if (graph false).Adj i j ∧ a j = v then (1:ℝ) else 0
  let g := fun j => if (graph false).Adj i j then (1:ℝ) else 0
  unfold row
  simp_rw [adjRight]
  unfold rename
  change ε/2+(1-ε)*(∑ j, f (perm j))/(∑ j, g (perm j)) =
    ε/2+(1-ε)*(∑ j, f j)/(∑ j, g j)
  rw [Equiv.sum_comp perm f, Equiv.sum_comp perm g]

private lemma kernelLeft (ε : ℝ) (a b : Config 7) :
    kernel (graph true) ε a (rename b) = kernel (graph false) ε a b := by
  unfold kernel
  rw [← Equiv.prod_comp perm (fun i => row (graph true) ε a i (rename b i))]
  simp only [perm, Equiv.coe_fn_mk, rename, invol, rowLeft]

private lemma kernelRight (ε : ℝ) (a b : Config 7) :
    kernel (graph true) ε (rename a) b = kernel (graph false) ε a b := by
  simp only [kernel, rowRight]

/- At each step exchange the two relabelings. Both fix the observed root. -/
private lemma histories (ε : ℝ) (s : List Bool) :
    (∀ a, observe (graph true) 0 ε s a = observe (graph false) 0 ε s a) ∧
    (∀ a, observe (graph true) 0 ε s (rename a) = observe (graph false) 0 ε s a) := by
  induction s with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons b s ih =>
    constructor <;> intro a
    · simp only [observe]
      split
      · rw [← Equiv.sum_comp configs (fun c => kernel (graph true) ε a c *
          observe (graph true) 0 ε s c)]
        simp only [configs, Equiv.coe_fn_mk, kernelLeft, ih.2]
      · rfl
    · simp only [observe, show rename a 0 = a 0 from rfl, kernelRight, ih.1]

private lemma connected (b : Bool) : (graph b).Connected := by
  refine ((graph b).connected_iff_exists_forall_reachable).2 ⟨0,?_⟩
  intro i
  by_cases h : i = 0
  · subst i; exact .rfl
  · apply SimpleGraph.Adj.reachable
    change edge b 0 i = true
    simp [edge,h,Ne.symm h]

private lemma noIso : ¬ ∃ e : graph false ≃g graph true, e 0 = 0 := by
  rintro ⟨e,_⟩
  have no : ∀ a b c d : Fin 7, ¬ (edge true a b ∧ edge true a c ∧ edge true a d ∧
      edge true b c ∧ edge true b d ∧ edge true c d) := by decide +kernel
  apply no (e 0) (e 1) (e 2) (e 3)
  repeat' first | constructor | apply e.map_rel_iff.mpr

private lemma notStar : ¬ Star (graph false) := by
  change ¬ ∃ c : Fin 7, ∀ i j, edge false i j = true ↔ i ≠ j ∧ (i = c ∨ j = c)
  decide +kernel

theorem refutation : ¬ (type_of% @OMA.S_arxiv_2207_01224.main) := by
  intro h
  obtain ⟨test,h1,h0⟩ := h 7 7 (by decide) (by decide) (graph false) (graph true) 0 0
    (connected false) (connected true) noIso (fun hs => notStar hs.1) (1/2)
    (by norm_num) (by norm_num)
  have he (T : ℕ) : accept (graph true) 0 (1/2) (test T) =
      accept (graph false) 0 (1/2) (test T) := by
    simp only [accept, (histories _ _).1]
  simp_rw [he] at h0
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end VoterPair

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2207_01224.main) := VoterPair.refutation
