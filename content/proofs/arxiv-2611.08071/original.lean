import OMAStatements.S_arxiv_2611_08071

-- Disproof of OMA.S_arxiv_2611_08071.main (Conjecture 7.1 of arXiv:2611.08071).
-- Explicit counterexample with m = 30, r = 3, N = 28 (29 layers > 30 - 3 + 1 = 28):
-- four core classes of size 6 and six pair-label vertices, with 216 facets
-- {X_i, Y_j, x_XY} placed in layer b_XY + i + j for (b_AB, b_AC, b_AD, b_BC, b_BD, b_CD)
-- = (0, 6, 12, 12, 6, 18).

namespace OMA.Arxiv261108071Disproof

open OMA.S_arxiv_2611_08071

inductive PT
  | AB | AC | AD | BC | BD | CD
  deriving DecidableEq

def PT.c1 : PT → Fin 4
  | .AB => 0
  | .AC => 0
  | .AD => 0
  | .BC => 1
  | .BD => 1
  | .CD => 2

def PT.c2 : PT → Fin 4
  | .AB => 1
  | .AC => 2
  | .AD => 3
  | .BC => 2
  | .BD => 3
  | .CD => 3

def PT.lbl : PT → Fin 30
  | .AB => ⟨24, by omega⟩
  | .AC => ⟨25, by omega⟩
  | .AD => ⟨26, by omega⟩
  | .BC => ⟨27, by omega⟩
  | .BD => ⟨28, by omega⟩
  | .CD => ⟨29, by omega⟩

def PT.base : PT → ℕ
  | .AB => 0
  | .AC => 6
  | .AD => 12
  | .BC => 12
  | .BD => 6
  | .CD => 18

def core (c : Fin 4) (i : Fin 6) : Fin 30 :=
  ⟨6 * c.val + i.val, by omega⟩

def facet (p : PT) (i j : Fin 6) : Finset (Fin 30) :=
  {core p.c1 i, core p.c2 j, p.lbl}

def layerVal (p : PT) (i j : Fin 6) : ℕ :=
  p.base + i.val + j.val

def allPT : Finset PT := {.AB, .AC, .AD, .BC, .BD, .CD}

def allTriples : Finset (PT × Fin 6 × Fin 6) :=
  allPT ×ˢ (Finset.univ ×ˢ Finset.univ)

def counterL : Layers 30 28 := fun t =>
  (allTriples.filter (fun x => layerVal x.1 x.2.1 x.2.2 = t.val)).image
    (fun x => facet x.1 x.2.1 x.2.2)

lemma PT.mem_allPT (p : PT) : p ∈ allPT := by
  cases p <;> simp [allPT]

lemma mem_counterL_iff (t : Fin 29) (F : Finset (Fin 30)) :
    F ∈ counterL t ↔ ∃ p : PT, ∃ i j : Fin 6, layerVal p i j = t.val ∧ F = facet p i j := by
  constructor
  · intro h
    simp only [counterL, Finset.mem_image, Finset.mem_filter, allTriples, Finset.mem_product,
      Finset.mem_univ, and_true] at h
    rcases h with ⟨⟨p, i, j⟩, ⟨_, hlv⟩, rfl⟩
    exact ⟨p, i, j, hlv, rfl⟩
  · rintro ⟨p, i, j, hlv, rfl⟩
    simp only [counterL, Finset.mem_image, Finset.mem_filter, allTriples, Finset.mem_product,
      Finset.mem_univ, and_true]
    exact ⟨(p, i, j), ⟨p.mem_allPT, hlv⟩, rfl⟩

lemma PT.c1_lt_c2 (p : PT) : p.c1.val < p.c2.val := by
  cases p <;> decide

lemma PT.c1_ne_c2 (p : PT) : p.c1 ≠ p.c2 := by
  intro h
  have hlt := p.c1_lt_c2
  rw [h] at hlt
  exact lt_irrefl _ hlt

lemma PT.lbl_ge (p : PT) : 24 ≤ p.lbl.val := by
  cases p <;> decide

lemma PT.lbl_inj {p q : PT} (h : p.lbl = q.lbl) : p = q := by
  cases p <;> cases q <;> first | rfl | (exfalso; simp [PT.lbl] at h)

lemma PT.classes_inj {p q : PT} (h1 : p.c1 = q.c1) (h2 : p.c2 = q.c2) : p = q := by
  cases p <;> cases q <;> first | rfl | (exfalso; simp [PT.c1, PT.c2] at h1 h2)

lemma core_lt (c : Fin 4) (i : Fin 6) : (core c i).val < 24 := by
  simp [core]
  omega

lemma core_ne_lbl (c : Fin 4) (i : Fin 6) (p : PT) : core c i ≠ p.lbl := by
  intro h
  have h1 := core_lt c i
  have h2 := p.lbl_ge
  rw [h] at h1
  omega

lemma core_inj {c1 c2 : Fin 4} {i1 i2 : Fin 6} (h : core c1 i1 = core c2 i2) :
    c1 = c2 ∧ i1 = i2 := by
  have hv : 6 * c1.val + i1.val = 6 * c2.val + i2.val := congrArg Fin.val h
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

lemma facet_card (p : PT) (i j : Fin 6) : (facet p i j).card = 3 := by
  have h12 : core p.c1 i ≠ core p.c2 j := fun h => p.c1_ne_c2 (core_inj h).1
  have h13 : core p.c1 i ≠ p.lbl := core_ne_lbl _ _ _
  have h23 : core p.c2 j ≠ p.lbl := core_ne_lbl _ _ _
  simp [facet, h12, h13, h23]

lemma mem_facet_iff (p : PT) (i j : Fin 6) (x : Fin 30) :
    x ∈ facet p i j ↔ x = core p.c1 i ∨ x = core p.c2 j ∨ x = p.lbl := by
  simp [facet]

lemma lbl_mem_facet_eq {p q : PT} {i j : Fin 6} (h : p.lbl ∈ facet q i j) : p = q := by
  rw [mem_facet_iff] at h
  rcases h with h | h | h
  · exact False.elim (core_ne_lbl _ _ _ h.symm)
  · exact False.elim (core_ne_lbl _ _ _ h.symm)
  · exact PT.lbl_inj h

lemma facet_inj {p q : PT} {i j i' j' : Fin 6} (h : facet p i j = facet q i' j') :
    p = q ∧ i = i' ∧ j = j' := by
  have hp : p = q := by
    apply lbl_mem_facet_eq (i := i') (j := j')
    rw [← h, mem_facet_iff]
    exact Or.inr (Or.inr rfl)
  subst hp
  have hi : i = i' := by
    have hm : core p.c1 i ∈ facet p i' j' := by
      rw [← h, mem_facet_iff]
      exact Or.inl rfl
    rw [mem_facet_iff] at hm
    rcases hm with hm | hm | hm
    · exact (core_inj hm).2
    · exact False.elim (p.c1_ne_c2 (core_inj hm).1)
    · exact False.elim (core_ne_lbl _ _ _ hm)
  have hj : j = j' := by
    have hm : core p.c2 j ∈ facet p i' j' := by
      rw [← h, mem_facet_iff]
      exact Or.inr (Or.inl rfl)
    rw [mem_facet_iff] at hm
    rcases hm with hm | hm | hm
    · exact False.elim (p.c1_ne_c2 (core_inj hm).1.symm)
    · exact (core_inj hm).2
    · exact False.elim (core_ne_lbl _ _ _ hm)
  exact ⟨rfl, hi, hj⟩

lemma exists_add_fin6 {s : ℕ} (hs : s ≤ 10) : ∃ i j : Fin 6, i.val + j.val = s := by
  by_cases h : s ≤ 5
  · exact ⟨⟨s, by omega⟩, ⟨0, by omega⟩, by simp⟩
  · exact ⟨⟨5, by omega⟩, ⟨s - 5, by omega⟩, by simp; omega⟩

lemma counterL_nonempty (t : Fin 29) : (counterL t).Nonempty := by
  by_cases h1 : t.val ≤ 10
  · obtain ⟨i, j, hij⟩ := exists_add_fin6 h1
    exact ⟨facet .AB i j, (mem_counterL_iff t _).2 ⟨.AB, i, j, by simp [layerVal, PT.base, hij], rfl⟩⟩
  · by_cases h2 : t.val ≤ 16
    · obtain ⟨i, j, hij⟩ := exists_add_fin6 (s := t.val - 6) (by omega)
      exact ⟨facet .AC i j, (mem_counterL_iff t _).2 ⟨.AC, i, j, by simp [layerVal, PT.base]; omega, rfl⟩⟩
    · by_cases h3 : t.val ≤ 22
      · obtain ⟨i, j, hij⟩ := exists_add_fin6 (s := t.val - 12) (by omega)
        exact ⟨facet .AD i j, (mem_counterL_iff t _).2 ⟨.AD, i, j, by simp [layerVal, PT.base]; omega, rfl⟩⟩
      · obtain ⟨i, j, hij⟩ := exists_add_fin6 (s := t.val - 18) (by omega)
        exact ⟨facet .CD i j, (mem_counterL_iff t _).2 ⟨.CD, i, j, by simp [layerVal, PT.base]; omega, rfl⟩⟩

lemma counterL_card (t : Fin 29) (F : Finset (Fin 30)) (hF : F ∈ counterL t) : F.card = 3 := by
  obtain ⟨p, i, j, _, rfl⟩ := (mem_counterL_iff t F).1 hF
  exact facet_card p i j

lemma counterL_pairwise_disjoint : Pairwise (fun t1 t2 => Disjoint (counterL t1) (counterL t2)) := by
  intro t1 t2 hne
  rw [Finset.disjoint_left]
  intro F h1 h2
  obtain ⟨p1, i1, j1, hlv1, rfl⟩ := (mem_counterL_iff t1 F).1 h1
  obtain ⟨p2, i2, j2, hlv2, heq⟩ := (mem_counterL_iff t2 _).1 h2
  obtain ⟨rfl, rfl, rfl⟩ := facet_inj heq
  apply hne
  exact Fin.ext (by omega)

def coreLo (c : Fin 4) : ℕ :=
  if c.val < 2 then 0 else 6

lemma core_mem_facet_bounds {c : Fin 4} {i : Fin 6} {p : PT} {a b : Fin 6}
    (h : core c i ∈ facet p a b) :
    coreLo c + i.val ≤ layerVal p a b ∧ layerVal p a b ≤ coreLo c + i.val + 17 := by
  rw [mem_facet_iff] at h
  rcases h with h | h | h
  · obtain ⟨hc, hi⟩ := core_inj h
    subst hc; subst hi
    cases p <;> simp [coreLo, PT.c1, layerVal, PT.base] <;> omega
  · obtain ⟨hc, hi⟩ := core_inj h
    subst hc; subst hi
    cases p <;> simp [coreLo, PT.c2, layerVal, PT.base] <;> omega
  · exact False.elim (core_ne_lbl _ _ _ h)

lemma core_seen_of_bounds (c : Fin 4) (i : Fin 6) (t : Fin 29)
    (hlo : coreLo c + i.val ≤ t.val) (hhi : t.val ≤ coreLo c + i.val + 17) :
    Seen counterL {core c i} t := by
  have make : ∀ p : PT, ∀ a b : Fin 6, layerVal p a b = t.val → core c i ∈ facet p a b →
      Seen counterL {core c i} t := by
    intro p a b hlv hmem
    refine ⟨facet p a b, (mem_counterL_iff t _).2 ⟨p, a, b, hlv, rfl⟩, ?_⟩
    exact Finset.singleton_subset_iff.2 hmem
  fin_cases c
  · simp [coreLo] at hlo hhi
    by_cases h1 : t.val ≤ i.val + 5
    · exact make .AB i ⟨t.val - i.val, by omega⟩ (by simp [layerVal, PT.base]; omega)
        ((mem_facet_iff _ _ _ _).2 (Or.inl rfl))
    · by_cases h2 : t.val ≤ i.val + 11
      · exact make .AC i ⟨t.val - 6 - i.val, by omega⟩ (by simp [layerVal, PT.base]; omega)
          ((mem_facet_iff _ _ _ _).2 (Or.inl rfl))
      · exact make .AD i ⟨t.val - 12 - i.val, by omega⟩ (by simp [layerVal, PT.base]; omega)
          ((mem_facet_iff _ _ _ _).2 (Or.inl rfl))
  · simp [coreLo] at hlo hhi
    by_cases h1 : t.val ≤ i.val + 5
    · exact make .AB ⟨t.val - i.val, by omega⟩ i (by simp [layerVal, PT.base]; omega)
        ((mem_facet_iff _ _ _ _).2 (Or.inr (Or.inl rfl)))
    · by_cases h2 : t.val ≤ i.val + 11
      · exact make .BD i ⟨t.val - 6 - i.val, by omega⟩ (by simp [layerVal, PT.base]; omega)
          ((mem_facet_iff _ _ _ _).2 (Or.inl rfl))
      · exact make .BC i ⟨t.val - 12 - i.val, by omega⟩ (by simp [layerVal, PT.base]; omega)
          ((mem_facet_iff _ _ _ _).2 (Or.inl rfl))
  · simp [coreLo] at hlo hhi
    by_cases h1 : t.val ≤ i.val + 11
    · exact make .AC ⟨t.val - 6 - i.val, by omega⟩ i (by simp [layerVal, PT.base]; omega)
        ((mem_facet_iff _ _ _ _).2 (Or.inr (Or.inl rfl)))
    · by_cases h2 : t.val ≤ i.val + 17
      · exact make .BC ⟨t.val - 12 - i.val, by omega⟩ i (by simp [layerVal, PT.base]; omega)
          ((mem_facet_iff _ _ _ _).2 (Or.inr (Or.inl rfl)))
      · exact make .CD i ⟨t.val - 18 - i.val, by omega⟩ (by simp [layerVal, PT.base]; omega)
          ((mem_facet_iff _ _ _ _).2 (Or.inl rfl))
  · simp [coreLo] at hlo hhi
    by_cases h1 : t.val ≤ i.val + 11
    · exact make .BD ⟨t.val - 6 - i.val, by omega⟩ i (by simp [layerVal, PT.base]; omega)
        ((mem_facet_iff _ _ _ _).2 (Or.inr (Or.inl rfl)))
    · by_cases h2 : t.val ≤ i.val + 17
      · exact make .AD ⟨t.val - 12 - i.val, by omega⟩ i (by simp [layerVal, PT.base]; omega)
          ((mem_facet_iff _ _ _ _).2 (Or.inr (Or.inl rfl)))
      · exact make .CD ⟨t.val - 18 - i.val, by omega⟩ i (by simp [layerVal, PT.base]; omega)
          ((mem_facet_iff _ _ _ _).2 (Or.inr (Or.inl rfl)))

lemma pair_lbl_core_interval (p : PT) (x : Fin 30) (t1 t2 t3 : Fin 29)
    (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    {i1 j1 i3 j3 : Fin 6}
    (hlv1 : layerVal p i1 j1 = t1.val) (hlv3 : layerVal p i3 j3 = t3.val)
    (hx1 : x ∈ facet p i1 j1) (hx3 : x ∈ facet p i3 j3) (hxl : x ≠ p.lbl) :
    Seen counterL {x, p.lbl} t2 := by
  have h12' : t1.val ≤ t2.val := h12
  have h23' : t2.val ≤ t3.val := h23
  rw [mem_facet_iff] at hx1 hx3
  rcases hx1 with rfl | rfl | hx1
  · rcases hx3 with h | h | h
    · obtain ⟨_, hi⟩ := core_inj h
      subst hi
      let j2 : Fin 6 := ⟨t2.val - p.base - i1.val, by simp [layerVal] at hlv1 hlv3; omega⟩
      refine ⟨facet p i1 j2, (mem_counterL_iff t2 _).2 ⟨p, i1, j2, ?_, rfl⟩, ?_⟩
      · simp [layerVal, j2] at hlv1 hlv3 ⊢; omega
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_facet_iff _ _ _ _).2 (Or.inl rfl)
        · exact (mem_facet_iff _ _ _ _).2 (Or.inr (Or.inr rfl))
    · exact False.elim (p.c1_ne_c2 (core_inj h).1)
    · exact False.elim (core_ne_lbl _ _ _ h)
  · rcases hx3 with h | h | h
    · exact False.elim (p.c1_ne_c2 (core_inj h).1.symm)
    · obtain ⟨_, hj⟩ := core_inj h
      subst hj
      let i2 : Fin 6 := ⟨t2.val - p.base - j1.val, by simp [layerVal] at hlv1 hlv3; omega⟩
      refine ⟨facet p i2 j1, (mem_counterL_iff t2 _).2 ⟨p, i2, j1, ?_, rfl⟩, ?_⟩
      · simp [layerVal, i2] at hlv1 hlv3 ⊢; omega
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_facet_iff _ _ _ _).2 (Or.inr (Or.inl rfl))
        · exact (mem_facet_iff _ _ _ _).2 (Or.inr (Or.inr rfl))
    · exact False.elim (core_ne_lbl _ _ _ h)
  · exact False.elim (hxl hx1)

lemma counterL_interval :
    ∀ S : Finset (Fin 30), S.Nonempty →
      ∀ t1 t2 t3, t1 ≤ t2 → t2 ≤ t3 → Seen counterL S t1 → Seen counterL S t3 → Seen counterL S t2 := by
  intro S hSne t1 t2 t3 h12 h23 ⟨F1, hF1, hS1⟩ ⟨F3, hF3, hS3⟩
  obtain ⟨p1, i1, j1, hlv1, rfl⟩ := (mem_counterL_iff t1 F1).1 hF1
  obtain ⟨p3, i3, j3, hlv3, rfl⟩ := (mem_counterL_iff t3 F3).1 hF3
  have h12' : t1.val ≤ t2.val := h12
  have h23' : t2.val ≤ t3.val := h23
  have hcard_le : S.card ≤ 3 := by
    calc S.card ≤ (facet p1 i1 j1).card := Finset.card_le_card hS1
    _ = 3 := facet_card p1 i1 j1
  have hcard_pos : 1 ≤ S.card := Finset.card_pos.2 hSne
  by_cases hc1 : S.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hc1
    have hx1 : x ∈ facet p1 i1 j1 := hS1 (Finset.mem_singleton_self x)
    have hx3 : x ∈ facet p3 i3 j3 := hS3 (Finset.mem_singleton_self x)
    rw [mem_facet_iff] at hx1
    rcases hx1 with rfl | rfl | rfl
    · have hb1 := core_mem_facet_bounds (c := p1.c1) (i := i1) ((mem_facet_iff p1 i1 j1 _).2 (Or.inl rfl))
      have hb3 := core_mem_facet_bounds hx3
      exact core_seen_of_bounds p1.c1 i1 t2 (by omega) (by omega)
    · have hb1 := core_mem_facet_bounds (c := p1.c2) (i := j1) ((mem_facet_iff p1 i1 j1 _).2 (Or.inr (Or.inl rfl)))
      have hb3 := core_mem_facet_bounds hx3
      exact core_seen_of_bounds p1.c2 j1 t2 (by omega) (by omega)
    · have hp : p1 = p3 := lbl_mem_facet_eq hx3
      subst hp
      have hs : t2.val - p1.base ≤ 10 := by
        simp [layerVal] at hlv1 hlv3
        omega
      have hge : p1.base ≤ t2.val := by
        simp [layerVal] at hlv1
        omega
      obtain ⟨i2, j2, hij⟩ := exists_add_fin6 hs
      refine ⟨facet p1 i2 j2, (mem_counterL_iff t2 _).2 ⟨p1, i2, j2, ?_, rfl⟩, ?_⟩
      · simp [layerVal]; omega
      · exact Finset.singleton_subset_iff.2 ((mem_facet_iff _ _ _ _).2 (Or.inr (Or.inr rfl)))
  · by_cases hc2 : S.card = 2
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hc2
      have hx1 : x ∈ facet p1 i1 j1 := hS1 (by simp)
      have hy1 : y ∈ facet p1 i1 j1 := hS1 (by simp)
      have hx3 : x ∈ facet p3 i3 j3 := hS3 (by simp)
      have hy3 : y ∈ facet p3 i3 j3 := hS3 (by simp)
      by_cases hxl : x = p1.lbl
      · subst hxl
        have hp : p1 = p3 := lbl_mem_facet_eq hx3
        subst hp
        have hseen := pair_lbl_core_interval p1 y t1 t2 t3 h12 h23 hlv1 hlv3 hy1 hy3 hxy.symm
        simpa [Finset.pair_comm] using hseen
      · by_cases hyl : y = p1.lbl
        · subst hyl
          have hp : p1 = p3 := lbl_mem_facet_eq hy3
          subst hp
          exact pair_lbl_core_interval p1 x t1 t2 t3 h12 h23 hlv1 hlv3 hx1 hx3 hxl
        · -- Both x and y are the two core vertices of facet p1 i1 j1.
          have hpair : ({x, y} : Finset (Fin 30)) = {core p1.c1 i1, core p1.c2 j1} := by
            rw [mem_facet_iff] at hx1 hy1
            rcases hx1 with rfl | rfl | hx1
            · rcases hy1 with hy1 | rfl | hy1
              · exact False.elim (hxy hy1.symm)
              · rfl
              · exact False.elim (hyl hy1)
            · rcases hy1 with rfl | hy1 | hy1
              · exact Finset.pair_comm _ _
              · exact False.elim (hxy hy1.symm)
              · exact False.elim (hyl hy1)
            · exact False.elim (hxl hx1)
          have hm1 : core p1.c1 i1 ∈ facet p3 i3 j3 := by
            have : core p1.c1 i1 ∈ ({x, y} : Finset (Fin 30)) := by rw [hpair]; simp
            exact hS3 this
          have hm2 : core p1.c2 j1 ∈ facet p3 i3 j3 := by
            have : core p1.c2 j1 ∈ ({x, y} : Finset (Fin 30)) := by rw [hpair]; simp
            exact hS3 this
          rw [mem_facet_iff] at hm1 hm2
          have hpeq : p1 = p3 ∧ i1 = i3 ∧ j1 = j3 := by
            rcases hm1 with hm1 | hm1 | hm1
            · obtain ⟨hc1', hi1'⟩ := core_inj hm1
              rcases hm2 with hm2 | hm2 | hm2
              · obtain ⟨hc2', _⟩ := core_inj hm2
                exact False.elim (p1.c1_ne_c2 (hc1'.trans hc2'.symm))
              · obtain ⟨hc2', hj1'⟩ := core_inj hm2
                exact ⟨PT.classes_inj hc1' hc2', hi1', hj1'⟩
              · exact False.elim (core_ne_lbl _ _ _ hm2)
            · obtain ⟨hc1', _⟩ := core_inj hm1
              rcases hm2 with hm2 | hm2 | hm2
              · obtain ⟨hc2', _⟩ := core_inj hm2
                have hlt1 := p1.c1_lt_c2
                have hlt3 := p3.c1_lt_c2
                rw [hc1', hc2'] at hlt1
                omega
              · obtain ⟨hc2', _⟩ := core_inj hm2
                exact False.elim (p1.c1_ne_c2 (hc1'.trans hc2'.symm))
              · exact False.elim (core_ne_lbl _ _ _ hm2)
            · exact False.elim (core_ne_lbl _ _ _ hm1)
          obtain ⟨rfl, rfl, rfl⟩ := hpeq
          have ht : t2 = t1 := Fin.ext (by omega)
          subst ht
          exact ⟨facet p1 i1 j1, (mem_counterL_iff t2 _).2 ⟨p1, i1, j1, hlv1, rfl⟩, hS1⟩
    · have hc3 : S.card = 3 := by omega
      have hSF1 : S = facet p1 i1 j1 :=
        Finset.eq_of_subset_of_card_le hS1 (by rw [facet_card, hc3])
      have hSF3 : S = facet p3 i3 j3 :=
        Finset.eq_of_subset_of_card_le hS3 (by rw [facet_card, hc3])
      obtain ⟨rfl, rfl, rfl⟩ := facet_inj (hSF1.symm.trans hSF3)
      have ht : t2 = t1 := Fin.ext (by omega)
      subst ht
      exact ⟨facet p1 i1 j1, (mem_counterL_iff t2 _).2 ⟨p1, i1, j1, hlv1, rfl⟩, hS1⟩

lemma counterL_isOneLayered : IsOneLayered 3 counterL :=
  ⟨counterL_nonempty, counterL_card, counterL_pairwise_disjoint, counterL_interval⟩

lemma no_two_same_class_in_facet {c : Fin 4} {i i' : Fin 6} {p : PT} {a b : Fin 6}
    (h1 : core c i ∈ facet p a b) (h2 : core c i' ∈ facet p a b) : i = i' := by
  rw [mem_facet_iff] at h1 h2
  rcases h1 with h1 | h1 | h1
  · obtain ⟨hc1, hi1⟩ := core_inj h1
    rcases h2 with h2 | h2 | h2
    · exact hi1.trans (core_inj h2).2.symm
    · exact False.elim (p.c1_ne_c2 (hc1.symm.trans (core_inj h2).1))
    · exact False.elim (core_ne_lbl _ _ _ h2)
  · obtain ⟨hc1, hi1⟩ := core_inj h1
    rcases h2 with h2 | h2 | h2
    · exact False.elim (p.c1_ne_c2 ((core_inj h2).1.symm.trans hc1))
    · exact hi1.trans (core_inj h2).2.symm
    · exact False.elim (core_ne_lbl _ _ _ h2)
  · exact False.elim (core_ne_lbl _ _ _ h1)

lemma counterL_isFlagFamily : IsFlagFamily 3 counterL := by
  intro t F hF C hCcard hFC hClique
  obtain ⟨p, i, j, _, rfl⟩ := (mem_counterL_iff t F).1 hF
  have hdiff : (C \ facet p i j).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [hCcard, facet_card] at hle
    omega
  obtain ⟨z, hz⟩ := hdiff
  rw [Finset.mem_sdiff] at hz
  rcases hz with ⟨hzC, hzF⟩
  have hlblF : p.lbl ∈ facet p i j := (mem_facet_iff _ _ _ _).2 (Or.inr (Or.inr rfl))
  have hz_ne_lbl : z ≠ p.lbl := fun h => hzF (h ▸ hlblF)
  obtain ⟨t1, G1, hG1, hzG1, hlblG1⟩ := hClique z hzC p.lbl (hFC hlblF) hz_ne_lbl
  obtain ⟨q, i', j', _, rfl⟩ := (mem_counterL_iff t1 G1).1 hG1
  have hq : p = q := lbl_mem_facet_eq hlblG1
  subst hq
  rw [mem_facet_iff] at hzG1
  rcases hzG1 with rfl | rfl | hzl
  · have h1F : core p.c1 i ∈ facet p i j := (mem_facet_iff _ _ _ _).2 (Or.inl rfl)
    have hne : core p.c1 i' ≠ core p.c1 i := fun h => hzF (h ▸ h1F)
    obtain ⟨t2, G2, hG2, h1G2, h2G2⟩ := hClique (core p.c1 i') hzC (core p.c1 i) (hFC h1F) hne
    obtain ⟨r, a, b, _, rfl⟩ := (mem_counterL_iff t2 G2).1 hG2
    exact hne (congrArg (core p.c1) (no_two_same_class_in_facet h1G2 h2G2))
  · have h2F : core p.c2 j ∈ facet p i j := (mem_facet_iff _ _ _ _).2 (Or.inr (Or.inl rfl))
    have hne : core p.c2 j' ≠ core p.c2 j := fun h => hzF (h ▸ h2F)
    obtain ⟨t2, G2, hG2, h1G2, h2G2⟩ := hClique (core p.c2 j') hzC (core p.c2 j) (hFC h2F) hne
    obtain ⟨r, a, b, _, rfl⟩ := (mem_counterL_iff t2 G2).1 hG2
    exact hne (congrArg (core p.c2) (no_two_same_class_in_facet h1G2 h2G2))
  · exact hz_ne_lbl hzl

end OMA.Arxiv261108071Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2611_08071.main) := by
  intro h
  have hbound := h 30 3 28 (by omega) (by omega)
    OMA.Arxiv261108071Disproof.counterL
    OMA.Arxiv261108071Disproof.counterL_isOneLayered
    OMA.Arxiv261108071Disproof.counterL_isFlagFamily
  omega
