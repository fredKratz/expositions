import OMAStatements.S_arxiv_2308_01821

namespace OrientationCuts
open OMA.S_arxiv_2308_01821
variable {n : ℕ}

private theorem count_le (G : Digraph n) (i : Fin n) (S : Finset (Fin n)) :
    childrenIn G i S ≤ childrenIn G i Finset.univ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)

private theorem saturated (G : Digraph n) (i : Fin n) (S : Finset (Fin n)) :
    childrenIn G i S = childrenIn G i Finset.univ ↔ ∀ j, G.arc i j = true → j ∈ S := by
  constructor
  · intro h j hj
    by_contra hnot
    have he := Finset.sum_sdiff (f := fun k => (G.arc i k).toNat) (Finset.subset_univ S)
    have hz : ∑ k ∈ Finset.univ \ S, (G.arc i k).toNat = 0 := by unfold childrenIn at h; omega
    have := (Finset.sum_eq_zero_iff.mp hz) j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    simp [hj] at this
  · intro h
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    cases e : G.arc i j <;> simp_all

private theorem other_arc {G H : Digraph n}
    (hd : ∀ i, childrenIn G i Finset.univ = childrenIn H i Finset.univ) (hw : ¬ witness G H)
    (i j : Fin n) (hij : H.arc i j = true) : j ∈ neighbors G i := by
  have full := (saturated G i (neighbors G i)).mpr (by intro k hk; simp [neighbors,hk])
  have hle : childrenIn G i (neighbors G i) ≤ childrenIn H i (neighbors G i) := by
    by_contra! hf
    exact hw ⟨i, neighbors G i, Finset.Subset.rfl, (by intros; assumption), hf⟩
  have htot := count_le H i (neighbors G i)
  rw [full, hd i] at hle
  exact (saturated H i _).mp (Nat.le_antisymm htot hle) j hij

private theorem twice_internal (G : Digraph n) (S : Finset (Fin n)) :
    (∑ i ∈ S, ∑ j ∈ S, ((G.arc i j).toNat + (G.arc j i).toNat)) =
    (∑ i ∈ S, childrenIn G i S) + ∑ i ∈ S, childrenIn G i S := by
  simp only [Finset.sum_add_distrib, childrenIn]
  congr 1
  exact Finset.sum_comm

private theorem closed_transfer {G H : Digraph n}
    (hd : ∀ i, childrenIn G i Finset.univ = childrenIn H i Finset.univ)
    (hin : ∀ S, (∑ i ∈ S, childrenIn G i S) = ∑ i ∈ S, childrenIn H i S)
    (S : Finset (Fin n)) (hS : forwardClosed G S) : forwardClosed H S := by
  have eq : (∑ i ∈ S, childrenIn H i S) = ∑ i ∈ S, childrenIn H i Finset.univ := by
    rw [← hin]
    apply Finset.sum_congr rfl
    intro i hi
    exact ((saturated G i S).mpr (hS i hi)).trans (hd i)
  have hp := (Finset.sum_eq_sum_iff_of_le (fun i (_ : i ∈ S) => count_le H i S)).mp eq
  exact fun i hi => (saturated H i S).mp (hp i hi)

private theorem reach_transfer {G H : Digraph n}
    (hc : ∀ S, forwardClosed H S → forwardClosed G S) {a b : Fin n}
    (h : Relation.ReflTransGen (fun u v => G.arc u v = true) a b) :
    Relation.ReflTransGen (fun u v => H.arc u v = true) a b := by
  classical
  let S := Finset.univ.filter fun x => Relation.ReflTransGen (fun u v => H.arc u v = true) a x
  have mem (x) : x ∈ S ↔ Relation.ReflTransGen (fun u v => H.arc u v = true) a x := by simp [S]
  have hS : forwardClosed H S := fun i hi j hj => (mem j).mpr (((mem i).mp hi).tail hj)
  have hg := hc S hS
  induction h with
  | refl => exact .refl
  | tail hp edge ih => exact (mem _).mp (hg _ ((mem _).mpr ih) _ edge)

theorem result : type_of% @OMA.S_arxiv_2308_01821.main := by
  intro n G H _ _ hd hcomp
  by_contra! hw
  have ha := other_arc hd hw.1
  have hb := other_arc (fun i => (hd i).symm) hw.2
  have coeff (i j : Fin n) : (G.arc i j).toNat + (G.arc j i).toNat =
      (H.arc i j).toNat + (H.arc j i).toNat := by
    have a := ha i j
    have b := hb i j
    have c := ha j i
    have d := hb j i
    have e := G.asymm i j
    have f := H.asymm i j
    cases hi : G.arc i j <;> cases hj : G.arc j i <;> cases hk : H.arc i j <;>
      cases hl : H.arc j i <;> simp_all [neighbors]
  have hin (S) : (∑ i ∈ S, childrenIn G i S) = ∑ i ∈ S, childrenIn H i S := by
    have hg := twice_internal G S
    simp_rw [coeff] at hg
    have hh := twice_internal H S
    omega
  have gh := closed_transfer hd hin
  have hg := closed_transfer (fun i => (hd i).symm) (fun S => (hin S).symm)
  exact hcomp (fun i j => ⟨fun h => ⟨reach_transfer hg h.1, reach_transfer hg h.2⟩,
    fun h => ⟨reach_transfer gh h.1, reach_transfer gh h.2⟩⟩)

end OrientationCuts

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_01821.main := OrientationCuts.result

