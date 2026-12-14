import OMAStatements.S_arxiv_2210_14762

-- Problem: On word-representability of simplified de Bruijn graphs
-- Upstream: formal-conjectures statements/arxiv-2210.14762.lean:0 (declaration OMA.S_arxiv_2210_14762.main)
-- Credit: @agi2029
-- Disproof: S(4,3) has a proper 3-colouring (81-entry table, checked over all 243 shifts by decide),
-- and every finite 3-colourable graph is word-representable (explicit word, proved below).

open OMA.S_arxiv_2210_14762

section ThreeColorWordRep

private inductive IsUVRep {V : Type*} (u v : V) : List V → Prop
  | nil : IsUVRep u v []
  | cons {l : List V} : IsUVRep u v l → IsUVRep u v (u :: v :: l)

private lemma isUVRep_single {V : Type*} (u v : V) : IsUVRep u v [u, v] :=
  IsUVRep.cons IsUVRep.nil

private lemma isUVRep_double {V : Type*} (u v : V) : IsUVRep u v [u, v, u, v] :=
  IsUVRep.cons (IsUVRep.cons IsUVRep.nil)

private lemma isUVRep_append {V : Type*} {u v : V} {l₁ l₂ : List V}
    (h₁ : IsUVRep u v l₁) (h₂ : IsUVRep u v l₂) : IsUVRep u v (l₁ ++ l₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons _ ih => exact IsUVRep.cons ih

private lemma isUVRep_flatten {V : Type*} {u v : V} {bs : List (List V)}
    (hbs : ∀ b ∈ bs, IsUVRep u v b) : IsUVRep u v bs.flatten := by
  induction bs with
  | nil => exact IsUVRep.nil
  | cons b bs ih =>
    simp only [List.flatten_cons]
    exact isUVRep_append (hbs b (List.mem_cons_self))
      (ih (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb')))

private lemma isUVRep_filter_flatten_map {V : Type*} {u v : V} (P : V → Bool)
    (X : V → List V) (C : List V) (h : ∀ a ∈ C, IsUVRep u v ((X a).filter P)) :
    IsUVRep u v ((C.map X).flatten.filter P) := by
  rw [List.filter_flatten, List.map_map]
  exact isUVRep_flatten (fun b hb => by
    rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact h a ha)

private lemma isUVRep_no_adj_eq {V : Type*} {u v : V} (huv : u ≠ v) {l : List V}
    (hl : IsUVRep u v l) :
    ∀ (d : V) (i : ℕ), i + 1 < l.length → l.getD i d ≠ l.getD (i + 1) d := by
  induction hl with
  | nil =>
    intro d i hi
    simp at hi
  | @cons l' hl' ih =>
    intro d i hi
    match i with
    | 0 =>
      simpa using huv
    | 1 =>
      cases hl' with
      | nil =>
        simp at hi
      | cons _ =>
        simpa using huv.symm
    | k + 2 =>
      have hk : k + 1 < l'.length := by
        simp at hi
        omega
      simpa using ih d k hk

private lemma isUVRep_ends_with_v {V : Type*} {u v : V} {l : List V}
    (hl : IsUVRep u v l) (hne : l ≠ []) : ∃ p : List V, l = p ++ [v] := by
  induction hl with
  | nil => exact absurd rfl hne
  | @cons l' hl' ih =>
    cases l' with
    | nil => exact ⟨[u], rfl⟩
    | cons a t =>
      rcases ih (List.cons_ne_nil a t) with ⟨p, hp⟩
      exact ⟨u :: v :: p, by simp [hp]⟩

private lemma not_alternate_of_adj_eq {V : Type*} [DecidableEq V]
    {w : List V} {x y : V}
    (h : ∃ (a : V) (l₁ l₂ : List V),
      w.filter (fun z => decide (z = x ∨ z = y)) = l₁ ++ a :: a :: l₂) :
    ¬ Alternate w x y := by
  intro halt
  rcases h with ⟨a, l₁, l₂, hl⟩
  have hlt : l₁.length + 1 < (w.filter (fun z => decide (z = x ∨ z = y))).length := by
    rw [hl]
    simp
  have hne := halt l₁.length hlt
  rw [hl] at hne
  have h1 : (l₁ ++ a :: a :: l₂).getD l₁.length x = a := by
    simp [List.getD_eq_getElem?_getD]
  have h2 : (l₁ ++ a :: a :: l₂).getD (l₁.length + 1) x = a := by
    simp [List.getD_eq_getElem?_getD]
  exact hne (h1.trans h2.symm)

private lemma filter_eq_singleton_of_nodup {V : Type*} {l : List V} (hnd : l.Nodup)
    (P : V → Bool) {v : V} (hv : v ∈ l) (hPv : P v = true)
    (huniq : ∀ z ∈ l, P z = true → z = v) : l.filter P = [v] := by
  induction l with
  | nil => simp at hv
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    rcases List.mem_cons.mp hv with rfl | hvt
    · simp only [hPv, ↓reduceIte]
      have hnil : t.filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz hPz
        have hza : z = v := huniq z (List.mem_cons_of_mem _ hz) hPz
        exact hnd.1 (hza ▸ hz)
      rw [hnil]
    · have hPa : P a = false := by
        cases hpa : P a
        · rfl
        · exfalso
          have hav : a = v := huniq a (List.mem_cons_self) hpa
          exact hnd.1 (hav ▸ hvt)
      simp only [hPa, Bool.false_eq_true, ↓reduceIte]
      exact ih hnd.2 hvt (fun z hz hPz => huniq z (List.mem_cons_of_mem _ hz) hPz)

private lemma filter_pair_of_nodup {V : Type*} [DecidableEq V] {l : List V} (hnd : l.Nodup)
    {x y : V} (hxy : x ≠ y) (hx : x ∈ l) (hy : y ∈ l) :
    l.filter (fun z => decide (z = x ∨ z = y)) = [x, y] ∨
    l.filter (fun z => decide (z = x ∨ z = y)) = [y, x] := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons]
    by_cases hax : a = x
    · subst hax
      have hyt : y ∈ t := (List.mem_cons.mp hy).resolve_left hxy.symm
      left
      simp only [true_or, decide_true, ↓reduceIte]
      congr 1
      exact filter_eq_singleton_of_nodup hnd.2 _ hyt (by simp) (by
        intro z hz hPz
        simp only [decide_eq_true_eq] at hPz
        rcases hPz with rfl | rfl
        · exact absurd hz hnd.1
        · rfl)
    · by_cases hay : a = y
      · subst hay
        have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left hxy
        right
        simp only [or_true, decide_true, ↓reduceIte]
        congr 1
        exact filter_eq_singleton_of_nodup hnd.2 _ hxt (by simp) (by
          intro z hz hPz
          simp only [decide_eq_true_eq] at hPz
          rcases hPz with rfl | rfl
          · rfl
          · exact absurd hz hnd.1)
      · have hxt : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
        have hyt : y ∈ t := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        have hf : decide (a = x ∨ a = y) = false := by
          simp [hax, hay]
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact ih hnd.2 hxt hyt

private lemma filter_comm_eq {V : Type*} [DecidableEq V] (w : List V) (x y : V) :
    w.filter (fun z => decide (z = x ∨ z = y)) =
    w.filter (fun z => decide (z = y ∨ z = x)) := by
  congr 1
  funext z
  simp [or_comm]

private lemma getD_default_irrel {V : Type*} (l : List V) (i : ℕ) (d e : V)
    (hi : i < l.length) : l.getD i d = l.getD i e := by
  rw [List.getD_eq_getElem l d hi, List.getD_eq_getElem l e hi]

private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
  decide

private lemma wordRepresentable_of_three_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin 3) (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    WordRepresentable G := by
  let allV : List V := (Finset.univ : Finset V).toList
  have hallV_nd : allV.Nodup := Finset.nodup_toList _
  have hallV_mem : ∀ v : V, v ∈ allV := fun v => Finset.mem_toList.mpr (Finset.mem_univ v)
  let C0 : List V := allV.filter (fun v => decide (c v = 0))
  let C1 : List V := allV.filter (fun v => decide (c v = 1))
  let C2 : List V := allV.filter (fun v => decide (c v = 2))
  have hC0_nd : C0.Nodup := hallV_nd.filter _
  have hC1_nd : C1.Nodup := hallV_nd.filter _
  have hC2_nd : C2.Nodup := hallV_nd.filter _
  have hC0_mem : ∀ v, v ∈ C0 ↔ c v = 0 := fun v => by simp [C0, hallV_mem]
  have hC1_mem : ∀ v, v ∈ C1 ↔ c v = 1 := fun v => by simp [C1, hallV_mem]
  have hC2_mem : ∀ v, v ∈ C2 ↔ c v = 2 := fun v => by simp [C2, hallV_mem]
  let Binit : List V := C2 ++ C0 ++ C1
  let Brev : List V := C2.reverse ++ C0.reverse ++ C1.reverse
  let Q : V → List V := fun a =>
    C2.filter (fun z => decide (G.Adj a z)) ++ [a] ++
      C2.filter (fun z => decide (¬ G.Adj a z)) ++
      C0.filter (fun z => decide (z ≠ a)) ++ C1
  let R : V → List V := fun a =>
    C2 ++ C0.filter (fun z => decide (z ≠ a)) ++
      C1.filter (fun z => decide (¬ G.Adj a z)) ++ [a] ++
      C1.filter (fun z => decide (G.Adj a z))
  let W : V → List V := fun b =>
    C2 ++ C0 ++ C1.filter (fun z => decide (z ≠ b)) ++
      C2.filter (fun z => decide (¬ G.Adj b z)) ++ [b] ++
      C2.filter (fun z => decide (G.Adj b z)) ++ C0 ++ C1
  let Qlist : List (List V) := C0.map Q
  let Rlist : List (List V) := C0.map R
  let Wlist : List (List V) := C1.map W
  let w : List V := Binit ++ Brev ++ Qlist.flatten ++ Rlist.flatten ++ Wlist.flatten
  have hmem_w : ∀ v : V, v ∈ w := by
    intro v
    have hB : v ∈ Binit := by
      simp only [Binit, List.mem_append, hC0_mem, hC1_mem, hC2_mem]
      rcases fin3_cases (c v) with h | h | h <;> simp [h]
    simp only [w, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl hB)))
  -- Helper: filtering any list whose elements all avoid {x, y} gives []
  have hfilt_nil : ∀ (L : List V) (x y : V),
      (∀ z ∈ L, z ≠ x ∧ z ≠ y) → L.filter (fun z => decide (z = x ∨ z = y)) = [] := by
    intro L x y hL
    rw [List.filter_eq_nil_iff]
    intro z hz hP
    simp only [decide_eq_true_eq] at hP
    rcases hP with rfl | rfl
    · exact (hL z hz).1 rfl
    · exact (hL z hz).2 rfl
  -- Helper: filtering a nodup list containing u and not v gives [u]
  have hfilt_one : ∀ (L : List V) (_hnd : L.Nodup) (u v : V),
      u ∈ L → v ∉ L → L.filter (fun z => decide (z = u ∨ z = v)) = [u] := by
    intro L hnd u v hu hv
    exact filter_eq_singleton_of_nodup hnd _ hu (by simp) (by
      intro z hz hP
      simp only [decide_eq_true_eq] at hP
      rcases hP with rfl | rfl
      · rfl
      · exact absurd hz hv)
  have hfilt_one_r : ∀ (L : List V) (_hnd : L.Nodup) (u v : V),
      u ∉ L → v ∈ L → L.filter (fun z => decide (z = u ∨ z = v)) = [v] := by
    intro L hnd u v hu hv
    rw [filter_comm_eq]
    exact hfilt_one L hnd v u hv hu
  -- Evaluate each block on cross-color pairs (u, v) in rank order C2 < C0 < C1
  have hBinit_20 : ∀ u v, c u = 2 → c v = 0 →
      Binit.filter (fun z => decide (z = u ∨ z = v)) = [u, v] := by
    intro u v hu hv
    have h2 : C2.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C2 hC2_nd u v ((hC2_mem u).mpr hu) (by simp [hC2_mem, hv])
    have h0 : C0.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C0 hC0_nd u v (by simp [hC0_mem, hu]) ((hC0_mem v).mpr hv)
    have h1 : C1.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C1 u v (fun z hz => by
        have hcz := (hC1_mem z).mp hz
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    simp only [Binit, List.filter_append, h2, h0, h1] <;> simp
  have hBrev_20 : ∀ u v, c u = 2 → c v = 0 →
      Brev.filter (fun z => decide (z = u ∨ z = v)) = [u, v] := by
    intro u v hu hv
    have h2 : C2.reverse.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C2.reverse (List.nodup_reverse.mpr hC2_nd) u v
        (List.mem_reverse.mpr ((hC2_mem u).mpr hu)) (by simp [hC2_mem, hv])
    have h0 : C0.reverse.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C0.reverse (List.nodup_reverse.mpr hC0_nd) u v
        (by simp [hC0_mem, hu]) (List.mem_reverse.mpr ((hC0_mem v).mpr hv))
    have h1 : C1.reverse.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C1.reverse u v (fun z hz => by
        have hcz := (hC1_mem z).mp (List.mem_reverse.mp hz)
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    simp only [Brev, List.filter_append, h2, h0, h1] <;> simp
  have hBinit_01 : ∀ u v, c u = 0 → c v = 1 →
      Binit.filter (fun z => decide (z = u ∨ z = v)) = [u, v] := by
    intro u v hu hv
    have h2 : C2.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C2 u v (fun z hz => by
        have hcz := (hC2_mem z).mp hz
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h0 : C0.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C0 hC0_nd u v ((hC0_mem u).mpr hu) (by simp [hC0_mem, hv])
    have h1 : C1.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C1 hC1_nd u v (by simp [hC1_mem, hu]) ((hC1_mem v).mpr hv)
    simp only [Binit, List.filter_append, h2, h0, h1] <;> simp
  have hBrev_01 : ∀ u v, c u = 0 → c v = 1 →
      Brev.filter (fun z => decide (z = u ∨ z = v)) = [u, v] := by
    intro u v hu hv
    have h2 : C2.reverse.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C2.reverse u v (fun z hz => by
        have hcz := (hC2_mem z).mp (List.mem_reverse.mp hz)
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h0 : C0.reverse.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C0.reverse (List.nodup_reverse.mpr hC0_nd) u v
        (List.mem_reverse.mpr ((hC0_mem u).mpr hu)) (by simp [hC0_mem, hv])
    have h1 : C1.reverse.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C1.reverse (List.nodup_reverse.mpr hC1_nd) u v
        (by simp [hC1_mem, hu]) (List.mem_reverse.mpr ((hC1_mem v).mpr hv))
    simp only [Brev, List.filter_append, h2, h0, h1] <;> simp
  have hBinit_21 : ∀ u v, c u = 2 → c v = 1 →
      Binit.filter (fun z => decide (z = u ∨ z = v)) = [u, v] := by
    intro u v hu hv
    have h2 : C2.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C2 hC2_nd u v ((hC2_mem u).mpr hu) (by simp [hC2_mem, hv])
    have h0 : C0.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C0 u v (fun z hz => by
        have hcz := (hC0_mem z).mp hz
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h1 : C1.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C1 hC1_nd u v (by simp [hC1_mem, hu]) ((hC1_mem v).mpr hv)
    simp only [Binit, List.filter_append, h2, h0, h1] <;> simp
  have hBrev_21 : ∀ u v, c u = 2 → c v = 1 →
      Brev.filter (fun z => decide (z = u ∨ z = v)) = [u, v] := by
    intro u v hu hv
    have h2 : C2.reverse.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C2.reverse (List.nodup_reverse.mpr hC2_nd) u v
        (List.mem_reverse.mpr ((hC2_mem u).mpr hu)) (by simp [hC2_mem, hv])
    have h0 : C0.reverse.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C0.reverse u v (fun z hz => by
        have hcz := (hC0_mem z).mp (List.mem_reverse.mp hz)
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h1 : C1.reverse.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C1.reverse (List.nodup_reverse.mpr hC1_nd) u v
        (by simp [hC1_mem, hu]) (List.mem_reverse.mpr ((hC1_mem v).mpr hv))
    simp only [Brev, List.filter_append, h2, h0, h1] <;> simp
  -- Q(a) evaluations for a ∈ C0
  have hQ_20 : ∀ a u v, c a = 0 → c u = 2 → c v = 0 →
      (Q a).filter (fun z => decide (z = u ∨ z = v)) =
        if a = v ∧ ¬ G.Adj v u then [v, u] else [u, v] := by
    intro a u v ha hu hv
    have hau : a ≠ u := fun h => by subst h; omega
    have h1 : C1.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C1 u v (fun z hz => by
        have hcz := (hC1_mem z).mp hz
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    by_cases hav : a = v
    · subst hav
      have hC0f : (C0.filter (fun z => decide (z ≠ a))).filter
          (fun z => decide (z = u ∨ z = a)) = [] :=
        hfilt_nil _ u a (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC0_mem z).mp hz.1
          exact ⟨fun h => by subst h; omega, hz.2⟩)
      by_cases hadj : G.Adj a u
      · have h2a : (C2.filter (fun z => decide (G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = a)) = [u] :=
          hfilt_one _ (hC2_nd.filter _) u a
            (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
            (by simp [hC2_mem, ha])
        have h2b : (C2.filter (fun z => decide (¬ G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = a)) = [] :=
          hfilt_nil _ u a (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC2_mem z).mp hz.1
            exact ⟨fun h => by subst h; exact hz.2 hadj, fun h => by subst h; omega⟩)
        simp only [Q, List.filter_append, h2a, h2b, hC0f, h1] <;> simp [hadj]
      · have h2a : (C2.filter (fun z => decide (G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = a)) = [] :=
          hfilt_nil _ u a (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC2_mem z).mp hz.1
            exact ⟨fun h => by subst h; exact hadj hz.2, fun h => by subst h; omega⟩)
        have h2b : (C2.filter (fun z => decide (¬ G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = a)) = [u] :=
          hfilt_one _ (hC2_nd.filter _) u a
            (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
            (by simp [hC2_mem, ha])
        simp only [Q, List.filter_append, h2a, h2b, hC0f, h1] <;> simp [hadj]
    · have hC0f : (C0.filter (fun z => decide (z ≠ a))).filter
          (fun z => decide (z = u ∨ z = v)) = [v] :=
        hfilt_one_r _ (hC0_nd.filter _) u v
          (by simp [hC0_mem, hu])
          (List.mem_filter.mpr ⟨(hC0_mem v).mpr hv, decide_eq_true (Ne.symm hav)⟩)
      have hsing : ([a] : List V).filter (fun z => decide (z = u ∨ z = v)) = [] := by
        simp [hau, hav]
      by_cases hadj : G.Adj a u
      · have h2a : (C2.filter (fun z => decide (G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = v)) = [u] :=
          hfilt_one _ (hC2_nd.filter _) u v
            (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
            (by simp [hC2_mem, hv])
        have h2b : (C2.filter (fun z => decide (¬ G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = v)) = [] :=
          hfilt_nil _ u v (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC2_mem z).mp hz.1
            exact ⟨fun h => by subst h; exact hz.2 hadj, fun h => by subst h; omega⟩)
        simp only [Q, List.filter_append, h2a, h2b, hsing, hC0f, h1] <;> simp [hav]
      · have h2a : (C2.filter (fun z => decide (G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = v)) = [] :=
          hfilt_nil _ u v (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC2_mem z).mp hz.1
            exact ⟨fun h => by subst h; exact hadj hz.2, fun h => by subst h; omega⟩)
        have h2b : (C2.filter (fun z => decide (¬ G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = v)) = [u] :=
          hfilt_one _ (hC2_nd.filter _) u v
            (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
            (by simp [hC2_mem, hv])
        simp only [Q, List.filter_append, h2a, h2b, hsing, hC0f, h1] <;> simp [hav]
  have hQ_01 : ∀ a u v, c a = 0 → c u = 0 → c v = 1 →
      (Q a).filter (fun z => decide (z = u ∨ z = v)) = [u, v] := by
    intro a u v ha hu hv
    have hav : a ≠ v := fun h => by subst h; omega
    have h2a : (C2.filter (fun z => decide (G.Adj a z))).filter
        (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil _ u v (fun z hz => by
        have hcz := (hC2_mem z).mp (List.mem_filter.mp hz).1
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h2b : (C2.filter (fun z => decide (¬ G.Adj a z))).filter
        (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil _ u v (fun z hz => by
        have hcz := (hC2_mem z).mp (List.mem_filter.mp hz).1
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h1 : C1.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C1 hC1_nd u v (by simp [hC1_mem, hu]) ((hC1_mem v).mpr hv)
    by_cases hau : a = u
    · subst hau
      have hC0f : (C0.filter (fun z => decide (z ≠ a))).filter
          (fun z => decide (z = a ∨ z = v)) = [] :=
        hfilt_nil _ a v (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC0_mem z).mp hz.1
          exact ⟨hz.2, fun h => by subst h; omega⟩)
      simp only [Q, List.filter_append, h2a, h2b, hC0f, h1] <;> simp
    · have hsing : ([a] : List V).filter (fun z => decide (z = u ∨ z = v)) = [] := by
        simp [hau, hav]
      have hC0f : (C0.filter (fun z => decide (z ≠ a))).filter
          (fun z => decide (z = u ∨ z = v)) = [u] :=
        hfilt_one _ (hC0_nd.filter _) u v
          (List.mem_filter.mpr ⟨(hC0_mem u).mpr hu, decide_eq_true (Ne.symm hau)⟩)
          (by simp [hC0_mem, hv])
      simp only [Q, List.filter_append, h2a, h2b, hsing, hC0f, h1] <;> simp
  have hQ_21 : ∀ a u v, c a = 0 → c u = 2 → c v = 1 →
      (Q a).filter (fun z => decide (z = u ∨ z = v)) = [u, v] := by
    intro a u v ha hu hv
    have hau : a ≠ u := fun h => by subst h; omega
    have hav : a ≠ v := fun h => by subst h; omega
    have hsing : ([a] : List V).filter (fun z => decide (z = u ∨ z = v)) = [] := by
      simp [hau, hav]
    have hC0f : (C0.filter (fun z => decide (z ≠ a))).filter
        (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil _ u v (fun z hz => by
        have hcz := (hC0_mem z).mp (List.mem_filter.mp hz).1
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h1 : C1.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C1 hC1_nd u v (by simp [hC1_mem, hu]) ((hC1_mem v).mpr hv)
    by_cases hadj : G.Adj a u
    · have h2a : (C2.filter (fun z => decide (G.Adj a z))).filter
          (fun z => decide (z = u ∨ z = v)) = [u] :=
        hfilt_one _ (hC2_nd.filter _) u v
          (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
          (by simp [hC2_mem, hv])
      have h2b : (C2.filter (fun z => decide (¬ G.Adj a z))).filter
          (fun z => decide (z = u ∨ z = v)) = [] :=
        hfilt_nil _ u v (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC2_mem z).mp hz.1
          exact ⟨fun h => by subst h; exact hz.2 hadj, fun h => by subst h; omega⟩)
      simp only [Q, List.filter_append, h2a, h2b, hsing, hC0f, h1] <;> simp
    · have h2a : (C2.filter (fun z => decide (G.Adj a z))).filter
          (fun z => decide (z = u ∨ z = v)) = [] :=
        hfilt_nil _ u v (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC2_mem z).mp hz.1
          exact ⟨fun h => by subst h; exact hadj hz.2, fun h => by subst h; omega⟩)
      have h2b : (C2.filter (fun z => decide (¬ G.Adj a z))).filter
          (fun z => decide (z = u ∨ z = v)) = [u] :=
        hfilt_one _ (hC2_nd.filter _) u v
          (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
          (by simp [hC2_mem, hv])
      simp only [Q, List.filter_append, h2a, h2b, hsing, hC0f, h1] <;> simp
  -- R(a) evaluations for a ∈ C0
  have hR_20 : ∀ a u v, c a = 0 → c u = 2 → c v = 0 →
      (R a).filter (fun z => decide (z = u ∨ z = v)) = [u, v] := by
    intro a u v ha hu hv
    have hau : a ≠ u := fun h => by subst h; omega
    have h2 : C2.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C2 hC2_nd u v ((hC2_mem u).mpr hu) (by simp [hC2_mem, hv])
    have h1a : (C1.filter (fun z => decide (¬ G.Adj a z))).filter
        (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil _ u v (fun z hz => by
        have hcz := (hC1_mem z).mp (List.mem_filter.mp hz).1
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h1b : (C1.filter (fun z => decide (G.Adj a z))).filter
        (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil _ u v (fun z hz => by
        have hcz := (hC1_mem z).mp (List.mem_filter.mp hz).1
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    by_cases hav : a = v
    · subst hav
      have hC0f : (C0.filter (fun z => decide (z ≠ a))).filter
          (fun z => decide (z = u ∨ z = a)) = [] :=
        hfilt_nil _ u a (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC0_mem z).mp hz.1
          exact ⟨fun h => by subst h; omega, hz.2⟩)
      simp only [R, List.filter_append, h2, hC0f, h1a, h1b] <;> simp
    · have hsing : ([a] : List V).filter (fun z => decide (z = u ∨ z = v)) = [] := by
        simp [hau, hav]
      have hC0f : (C0.filter (fun z => decide (z ≠ a))).filter
          (fun z => decide (z = u ∨ z = v)) = [v] :=
        hfilt_one_r _ (hC0_nd.filter _) u v
          (by simp [hC0_mem, hu])
          (List.mem_filter.mpr ⟨(hC0_mem v).mpr hv, decide_eq_true (Ne.symm hav)⟩)
      simp only [R, List.filter_append, h2, hC0f, h1a, hsing, h1b] <;> simp
  have hR_01 : ∀ a u v, c a = 0 → c u = 0 → c v = 1 →
      (R a).filter (fun z => decide (z = u ∨ z = v)) =
        if a = u ∧ ¬ G.Adj u v then [v, u] else [u, v] := by
    intro a u v ha hu hv
    have hav : a ≠ v := fun h => by subst h; omega
    have h2 : C2.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C2 u v (fun z hz => by
        have hcz := (hC2_mem z).mp hz
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    by_cases hau : a = u
    · subst hau
      have hC0f : (C0.filter (fun z => decide (z ≠ a))).filter
          (fun z => decide (z = a ∨ z = v)) = [] :=
        hfilt_nil _ a v (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC0_mem z).mp hz.1
          exact ⟨hz.2, fun h => by subst h; omega⟩)
      by_cases hadj : G.Adj a v
      · have h1a : (C1.filter (fun z => decide (¬ G.Adj a z))).filter
            (fun z => decide (z = a ∨ z = v)) = [] :=
          hfilt_nil _ a v (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC1_mem z).mp hz.1
            exact ⟨fun h => by subst h; omega, fun h => by subst h; exact hz.2 hadj⟩)
        have h1b : (C1.filter (fun z => decide (G.Adj a z))).filter
            (fun z => decide (z = a ∨ z = v)) = [v] :=
          hfilt_one_r _ (hC1_nd.filter _) a v
            (by simp [hC1_mem, ha])
            (List.mem_filter.mpr ⟨(hC1_mem v).mpr hv, decide_eq_true hadj⟩)
        simp only [R, List.filter_append, h2, hC0f, h1a, h1b] <;> simp [hadj]
      · have h1a : (C1.filter (fun z => decide (¬ G.Adj a z))).filter
            (fun z => decide (z = a ∨ z = v)) = [v] :=
          hfilt_one_r _ (hC1_nd.filter _) a v
            (by simp [hC1_mem, ha])
            (List.mem_filter.mpr ⟨(hC1_mem v).mpr hv, decide_eq_true hadj⟩)
        have h1b : (C1.filter (fun z => decide (G.Adj a z))).filter
            (fun z => decide (z = a ∨ z = v)) = [] :=
          hfilt_nil _ a v (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC1_mem z).mp hz.1
            exact ⟨fun h => by subst h; omega, fun h => by subst h; exact hadj hz.2⟩)
        simp only [R, List.filter_append, h2, hC0f, h1a, h1b] <;> simp [hadj]
    · have hsing : ([a] : List V).filter (fun z => decide (z = u ∨ z = v)) = [] := by
        simp [hau, hav]
      have hC0f : (C0.filter (fun z => decide (z ≠ a))).filter
          (fun z => decide (z = u ∨ z = v)) = [u] :=
        hfilt_one _ (hC0_nd.filter _) u v
          (List.mem_filter.mpr ⟨(hC0_mem u).mpr hu, decide_eq_true (Ne.symm hau)⟩)
          (by simp [hC0_mem, hv])
      by_cases hadj : G.Adj a v
      · have h1a : (C1.filter (fun z => decide (¬ G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = v)) = [] :=
          hfilt_nil _ u v (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC1_mem z).mp hz.1
            exact ⟨fun h => by subst h; omega, fun h => by subst h; exact hz.2 hadj⟩)
        have h1b : (C1.filter (fun z => decide (G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = v)) = [v] :=
          hfilt_one_r _ (hC1_nd.filter _) u v
            (by simp [hC1_mem, hu])
            (List.mem_filter.mpr ⟨(hC1_mem v).mpr hv, decide_eq_true hadj⟩)
        simp only [R, List.filter_append, h2, hC0f, h1a, hsing, h1b] <;> simp [hau]
      · have h1a : (C1.filter (fun z => decide (¬ G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = v)) = [v] :=
          hfilt_one_r _ (hC1_nd.filter _) u v
            (by simp [hC1_mem, hu])
            (List.mem_filter.mpr ⟨(hC1_mem v).mpr hv, decide_eq_true hadj⟩)
        have h1b : (C1.filter (fun z => decide (G.Adj a z))).filter
            (fun z => decide (z = u ∨ z = v)) = [] :=
          hfilt_nil _ u v (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC1_mem z).mp hz.1
            exact ⟨fun h => by subst h; omega, fun h => by subst h; exact hadj hz.2⟩)
        simp only [R, List.filter_append, h2, hC0f, h1a, hsing, h1b] <;> simp [hau]
  have hR_21 : ∀ a u v, c a = 0 → c u = 2 → c v = 1 →
      (R a).filter (fun z => decide (z = u ∨ z = v)) = [u, v] := by
    intro a u v ha hu hv
    have hau : a ≠ u := fun h => by subst h; omega
    have hav : a ≠ v := fun h => by subst h; omega
    have h2 : C2.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C2 hC2_nd u v ((hC2_mem u).mpr hu) (by simp [hC2_mem, hv])
    have hsing : ([a] : List V).filter (fun z => decide (z = u ∨ z = v)) = [] := by
      simp [hau, hav]
    have hC0f : (C0.filter (fun z => decide (z ≠ a))).filter
        (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil _ u v (fun z hz => by
        have hcz := (hC0_mem z).mp (List.mem_filter.mp hz).1
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    by_cases hadj : G.Adj a v
    · have h1a : (C1.filter (fun z => decide (¬ G.Adj a z))).filter
          (fun z => decide (z = u ∨ z = v)) = [] :=
        hfilt_nil _ u v (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC1_mem z).mp hz.1
          exact ⟨fun h => by subst h; omega, fun h => by subst h; exact hz.2 hadj⟩)
      have h1b : (C1.filter (fun z => decide (G.Adj a z))).filter
          (fun z => decide (z = u ∨ z = v)) = [v] :=
        hfilt_one_r _ (hC1_nd.filter _) u v
          (by simp [hC1_mem, hu])
          (List.mem_filter.mpr ⟨(hC1_mem v).mpr hv, decide_eq_true hadj⟩)
      simp only [R, List.filter_append, h2, hC0f, h1a, hsing, h1b] <;> simp
    · have h1a : (C1.filter (fun z => decide (¬ G.Adj a z))).filter
          (fun z => decide (z = u ∨ z = v)) = [v] :=
        hfilt_one_r _ (hC1_nd.filter _) u v
          (by simp [hC1_mem, hu])
          (List.mem_filter.mpr ⟨(hC1_mem v).mpr hv, decide_eq_true hadj⟩)
      have h1b : (C1.filter (fun z => decide (G.Adj a z))).filter
          (fun z => decide (z = u ∨ z = v)) = [] :=
        hfilt_nil _ u v (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC1_mem z).mp hz.1
          exact ⟨fun h => by subst h; omega, fun h => by subst h; exact hadj hz.2⟩)
      simp only [R, List.filter_append, h2, hC0f, h1a, hsing, h1b] <;> simp
  -- W(b) evaluations for b ∈ C1
  have hW_20 : ∀ b u v, c b = 1 → c u = 2 → c v = 0 →
      (W b).filter (fun z => decide (z = u ∨ z = v)) = [u, v, u, v] := by
    intro b u v hb hu hv
    have hbu : b ≠ u := fun h => by subst h; omega
    have hbv : b ≠ v := fun h => by subst h; omega
    have h2 : C2.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C2 hC2_nd u v ((hC2_mem u).mpr hu) (by simp [hC2_mem, hv])
    have h0 : C0.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C0 hC0_nd u v (by simp [hC0_mem, hu]) ((hC0_mem v).mpr hv)
    have h1 : C1.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C1 u v (fun z hz => by
        have hcz := (hC1_mem z).mp hz
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h1f : (C1.filter (fun z => decide (z ≠ b))).filter
        (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil _ u v (fun z hz => by
        have hcz := (hC1_mem z).mp (List.mem_filter.mp hz).1
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have hsing : ([b] : List V).filter (fun z => decide (z = u ∨ z = v)) = [] := by
      simp [hbu, hbv]
    by_cases hadj : G.Adj b u
    · have h2a : (C2.filter (fun z => decide (¬ G.Adj b z))).filter
          (fun z => decide (z = u ∨ z = v)) = [] :=
        hfilt_nil _ u v (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC2_mem z).mp hz.1
          exact ⟨fun h => by subst h; exact hz.2 hadj, fun h => by subst h; omega⟩)
      have h2b : (C2.filter (fun z => decide (G.Adj b z))).filter
          (fun z => decide (z = u ∨ z = v)) = [u] :=
        hfilt_one _ (hC2_nd.filter _) u v
          (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
          (by simp [hC2_mem, hv])
      simp only [W, List.filter_append, h2, h0, h1f, h2a, hsing, h2b, h1] <;> simp
    · have h2a : (C2.filter (fun z => decide (¬ G.Adj b z))).filter
          (fun z => decide (z = u ∨ z = v)) = [u] :=
        hfilt_one _ (hC2_nd.filter _) u v
          (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
          (by simp [hC2_mem, hv])
      have h2b : (C2.filter (fun z => decide (G.Adj b z))).filter
          (fun z => decide (z = u ∨ z = v)) = [] :=
        hfilt_nil _ u v (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC2_mem z).mp hz.1
          exact ⟨fun h => by subst h; exact hadj hz.2, fun h => by subst h; omega⟩)
      simp only [W, List.filter_append, h2, h0, h1f, h2a, hsing, h2b, h1] <;> simp
  have hW_01 : ∀ b u v, c b = 1 → c u = 0 → c v = 1 →
      (W b).filter (fun z => decide (z = u ∨ z = v)) = [u, v, u, v] := by
    intro b u v hb hu hv
    have hbu : b ≠ u := fun h => by subst h; omega
    have h2 : C2.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C2 u v (fun z hz => by
        have hcz := (hC2_mem z).mp hz
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h2a : (C2.filter (fun z => decide (¬ G.Adj b z))).filter
        (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil _ u v (fun z hz => by
        have hcz := (hC2_mem z).mp (List.mem_filter.mp hz).1
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h2b : (C2.filter (fun z => decide (G.Adj b z))).filter
        (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil _ u v (fun z hz => by
        have hcz := (hC2_mem z).mp (List.mem_filter.mp hz).1
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h0 : C0.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C0 hC0_nd u v ((hC0_mem u).mpr hu) (by simp [hC0_mem, hv])
    have h1 : C1.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C1 hC1_nd u v (by simp [hC1_mem, hu]) ((hC1_mem v).mpr hv)
    by_cases hbv : b = v
    · subst hbv
      have h1f : (C1.filter (fun z => decide (z ≠ b))).filter
          (fun z => decide (z = u ∨ z = b)) = [] :=
        hfilt_nil _ u b (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC1_mem z).mp hz.1
          exact ⟨fun h => by subst h; omega, hz.2⟩)
      simp only [W, List.filter_append, h2, h0, h1f, h2a, h2b, h1] <;> simp
    · have hsing : ([b] : List V).filter (fun z => decide (z = u ∨ z = v)) = [] := by
        simp [hbu, hbv]
      have h1f : (C1.filter (fun z => decide (z ≠ b))).filter
          (fun z => decide (z = u ∨ z = v)) = [v] :=
        hfilt_one_r _ (hC1_nd.filter _) u v
          (by simp [hC1_mem, hu])
          (List.mem_filter.mpr ⟨(hC1_mem v).mpr hv, decide_eq_true (Ne.symm hbv)⟩)
      simp only [W, List.filter_append, h2, h0, h1f, h2a, hsing, h2b, h1] <;> simp
  have hW_21 : ∀ b u v, c b = 1 → c u = 2 → c v = 1 →
      (W b).filter (fun z => decide (z = u ∨ z = v)) =
        if b = v ∧ ¬ G.Adj v u then [u, u, v, v] else [u, v, u, v] := by
    intro b u v hb hu hv
    have hbu : b ≠ u := fun h => by subst h; omega
    have h2 : C2.filter (fun z => decide (z = u ∨ z = v)) = [u] :=
      hfilt_one C2 hC2_nd u v ((hC2_mem u).mpr hu) (by simp [hC2_mem, hv])
    have h0 : C0.filter (fun z => decide (z = u ∨ z = v)) = [] :=
      hfilt_nil C0 u v (fun z hz => by
        have hcz := (hC0_mem z).mp hz
        exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
    have h1 : C1.filter (fun z => decide (z = u ∨ z = v)) = [v] :=
      hfilt_one_r C1 hC1_nd u v (by simp [hC1_mem, hu]) ((hC1_mem v).mpr hv)
    by_cases hbv : b = v
    · subst hbv
      have h1f : (C1.filter (fun z => decide (z ≠ b))).filter
          (fun z => decide (z = u ∨ z = b)) = [] :=
        hfilt_nil _ u b (fun z hz => by
          simp only [List.mem_filter, decide_eq_true_eq] at hz
          have hcz := (hC1_mem z).mp hz.1
          exact ⟨fun h => by subst h; omega, hz.2⟩)
      by_cases hadj : G.Adj b u
      · have h2a : (C2.filter (fun z => decide (¬ G.Adj b z))).filter
            (fun z => decide (z = u ∨ z = b)) = [] :=
          hfilt_nil _ u b (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC2_mem z).mp hz.1
            exact ⟨fun h => by subst h; exact hz.2 hadj, fun h => by subst h; omega⟩)
        have h2b : (C2.filter (fun z => decide (G.Adj b z))).filter
            (fun z => decide (z = u ∨ z = b)) = [u] :=
          hfilt_one _ (hC2_nd.filter _) u b
            (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
            (by simp [hC2_mem, hb])
        simp only [W, List.filter_append, h2, h0, h1f, h2a, h2b, h1] <;> simp [hadj]
      · have h2a : (C2.filter (fun z => decide (¬ G.Adj b z))).filter
            (fun z => decide (z = u ∨ z = b)) = [u] :=
          hfilt_one _ (hC2_nd.filter _) u b
            (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
            (by simp [hC2_mem, hb])
        have h2b : (C2.filter (fun z => decide (G.Adj b z))).filter
            (fun z => decide (z = u ∨ z = b)) = [] :=
          hfilt_nil _ u b (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC2_mem z).mp hz.1
            exact ⟨fun h => by subst h; exact hadj hz.2, fun h => by subst h; omega⟩)
        simp only [W, List.filter_append, h2, h0, h1f, h2a, h2b, h1] <;> simp [hadj]
    · have hsing : ([b] : List V).filter (fun z => decide (z = u ∨ z = v)) = [] := by
        simp [hbu, hbv]
      have h1f : (C1.filter (fun z => decide (z ≠ b))).filter
          (fun z => decide (z = u ∨ z = v)) = [v] :=
        hfilt_one_r _ (hC1_nd.filter _) u v
          (by simp [hC1_mem, hu])
          (List.mem_filter.mpr ⟨(hC1_mem v).mpr hv, decide_eq_true (Ne.symm hbv)⟩)
      by_cases hadj : G.Adj b u
      · have h2a : (C2.filter (fun z => decide (¬ G.Adj b z))).filter
            (fun z => decide (z = u ∨ z = v)) = [] :=
          hfilt_nil _ u v (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC2_mem z).mp hz.1
            exact ⟨fun h => by subst h; exact hz.2 hadj, fun h => by subst h; omega⟩)
        have h2b : (C2.filter (fun z => decide (G.Adj b z))).filter
            (fun z => decide (z = u ∨ z = v)) = [u] :=
          hfilt_one _ (hC2_nd.filter _) u v
            (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
            (by simp [hC2_mem, hv])
        simp only [W, List.filter_append, h2, h0, h1f, h2a, hsing, h2b, h1] <;> simp [hbv]
      · have h2a : (C2.filter (fun z => decide (¬ G.Adj b z))).filter
            (fun z => decide (z = u ∨ z = v)) = [u] :=
          hfilt_one _ (hC2_nd.filter _) u v
            (List.mem_filter.mpr ⟨(hC2_mem u).mpr hu, decide_eq_true hadj⟩)
            (by simp [hC2_mem, hv])
        have h2b : (C2.filter (fun z => decide (G.Adj b z))).filter
            (fun z => decide (z = u ∨ z = v)) = [] :=
          hfilt_nil _ u v (fun z hz => by
            simp only [List.mem_filter, decide_eq_true_eq] at hz
            have hcz := (hC2_mem z).mp hz.1
            exact ⟨fun h => by subst h; exact hadj hz.2, fun h => by subst h; omega⟩)
        simp only [W, List.filter_append, h2, h0, h1f, h2a, hsing, h2b, h1] <;> simp [hbv]
  -- Assemble the main iff for ordered color pairs
  have hmain_ordered : ∀ u v : V, u ≠ v →
      ((c u = 2 ∧ c v = 0) ∨ (c u = 0 ∧ c v = 1) ∨ (c u = 2 ∧ c v = 1)) →
      (G.Adj u v ↔ Alternate w u v) := by
    intro u v huv hcol
    constructor
    · intro hadj
      have hrep : IsUVRep u v (w.filter (fun z => decide (z = u ∨ z = v))) := by
        simp only [w, Qlist, Rlist, Wlist, List.filter_append]
        rcases hcol with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
        · refine isUVRep_append (isUVRep_append (isUVRep_append (isUVRep_append ?_ ?_) ?_) ?_) ?_
          · rw [hBinit_20 u v hu hv]; exact isUVRep_single u v
          · rw [hBrev_20 u v hu hv]; exact isUVRep_single u v
          · refine isUVRep_filter_flatten_map _ Q C0 (fun a ha => ?_)
            rw [hQ_20 a u v ((hC0_mem a).mp ha) hu hv]
            simp [hadj.symm, isUVRep_single]
          · refine isUVRep_filter_flatten_map _ R C0 (fun a ha => ?_)
            rw [hR_20 a u v ((hC0_mem a).mp ha) hu hv]
            exact isUVRep_single u v
          · refine isUVRep_filter_flatten_map _ W C1 (fun a ha => ?_)
            rw [hW_20 a u v ((hC1_mem a).mp ha) hu hv]
            exact isUVRep_double u v
        · refine isUVRep_append (isUVRep_append (isUVRep_append (isUVRep_append ?_ ?_) ?_) ?_) ?_
          · rw [hBinit_01 u v hu hv]; exact isUVRep_single u v
          · rw [hBrev_01 u v hu hv]; exact isUVRep_single u v
          · refine isUVRep_filter_flatten_map _ Q C0 (fun a ha => ?_)
            rw [hQ_01 a u v ((hC0_mem a).mp ha) hu hv]
            exact isUVRep_single u v
          · refine isUVRep_filter_flatten_map _ R C0 (fun a ha => ?_)
            rw [hR_01 a u v ((hC0_mem a).mp ha) hu hv]
            simp [hadj, isUVRep_single]
          · refine isUVRep_filter_flatten_map _ W C1 (fun a ha => ?_)
            rw [hW_01 a u v ((hC1_mem a).mp ha) hu hv]
            exact isUVRep_double u v
        · refine isUVRep_append (isUVRep_append (isUVRep_append (isUVRep_append ?_ ?_) ?_) ?_) ?_
          · rw [hBinit_21 u v hu hv]; exact isUVRep_single u v
          · rw [hBrev_21 u v hu hv]; exact isUVRep_single u v
          · refine isUVRep_filter_flatten_map _ Q C0 (fun a ha => ?_)
            rw [hQ_21 a u v ((hC0_mem a).mp ha) hu hv]
            exact isUVRep_single u v
          · refine isUVRep_filter_flatten_map _ R C0 (fun a ha => ?_)
            rw [hR_21 a u v ((hC0_mem a).mp ha) hu hv]
            exact isUVRep_single u v
          · refine isUVRep_filter_flatten_map _ W C1 (fun a ha => ?_)
            rw [hW_21 a u v ((hC1_mem a).mp ha) hu hv]
            simp [hadj.symm, isUVRep_double]
      exact isUVRep_no_adj_eq huv hrep u
    · intro halt
      by_contra hnotadj
      refine not_alternate_of_adj_eq ?_ halt
      rcases hcol with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
      · -- Split C0 at v
        rcases List.append_of_mem ((hC0_mem v).mpr hv) with ⟨s₁, s₂, hC0_eq⟩
        have hv_notin_s1 : v ∉ s₁ := by
          have hnd := hC0_nd
          rw [hC0_eq, List.nodup_append] at hnd
          intro hvs1
          exact hnd.2.2 v hvs1 v (List.mem_cons_self) rfl
        have hs1_rep : IsUVRep u v ((s₁.map Q).flatten.filter (fun z => decide (z = u ∨ z = v))) := by
          rw [List.filter_flatten, List.map_map]
          exact isUVRep_flatten (fun b hb => by
            rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
            have haC0 : a ∈ C0 := by rw [hC0_eq]; exact List.mem_append_left _ ha
            have hav : a ≠ v := fun h => hv_notin_s1 (h ▸ ha)
            simp only [Function.comp_apply]
            rw [hQ_20 a u v ((hC0_mem a).mp haC0) hu hv]
            simp [hav, isUVRep_single])
        have hpref_rep : IsUVRep u v
            ((Binit ++ Brev ++ (s₁.map Q).flatten).filter (fun z => decide (z = u ∨ z = v))) := by
          simp only [List.filter_append]
          exact isUVRep_append (isUVRep_append
            (by rw [hBinit_20 u v hu hv]; exact isUVRep_single u v)
            (by rw [hBrev_20 u v hu hv]; exact isUVRep_single u v)) hs1_rep
        have hpref_ne :
            (Binit ++ Brev ++ (s₁.map Q).flatten).filter (fun z => decide (z = u ∨ z = v)) ≠ [] := by
          simp only [List.filter_append, hBinit_20 u v hu hv] <;> simp
        rcases isUVRep_ends_with_v hpref_rep hpref_ne with ⟨p, hp⟩
        have hQv : (Q v).filter (fun z => decide (z = u ∨ z = v)) = [v, u] := by
          rw [hQ_20 v u v hv hu hv]
          have hvu : ¬ G.Adj v u := fun h => hnotadj h.symm
          simp [hvu]
        refine ⟨v, p, u :: ((s₂.map Q).flatten ++ Rlist.flatten ++ Wlist.flatten).filter
            (fun z => decide (z = u ∨ z = v)), ?_⟩
        have hw_eq : w = (Binit ++ Brev ++ (s₁.map Q).flatten) ++ Q v ++
            ((s₂.map Q).flatten ++ Rlist.flatten ++ Wlist.flatten) := by
          simp [w, Qlist, hC0_eq, List.append_assoc]
        rw [hw_eq, List.filter_append, List.filter_append, hp, hQv]
        simp [List.append_assoc]
      · -- Split C0 at u in Rlist
        rcases List.append_of_mem ((hC0_mem u).mpr hu) with ⟨s₁, s₂, hC0_eq⟩
        have hu_notin_s1 : u ∉ s₁ := by
          have hnd := hC0_nd
          rw [hC0_eq, List.nodup_append] at hnd
          intro hus1
          exact hnd.2.2 u hus1 u (List.mem_cons_self) rfl
        have hQ_rep : IsUVRep u v (Qlist.flatten.filter (fun z => decide (z = u ∨ z = v))) := by
          rw [List.filter_flatten, List.map_map]
          exact isUVRep_flatten (fun b hb => by
            rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
            simp only [Function.comp_apply]
            rw [hQ_01 a u v ((hC0_mem a).mp ha) hu hv]
            exact isUVRep_single u v)
        have hs1_rep : IsUVRep u v ((s₁.map R).flatten.filter (fun z => decide (z = u ∨ z = v))) := by
          rw [List.filter_flatten, List.map_map]
          exact isUVRep_flatten (fun b hb => by
            rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
            have haC0 : a ∈ C0 := by rw [hC0_eq]; exact List.mem_append_left _ ha
            have hau : a ≠ u := fun h => hu_notin_s1 (h ▸ ha)
            simp only [Function.comp_apply]
            rw [hR_01 a u v ((hC0_mem a).mp haC0) hu hv]
            simp [hau, isUVRep_single])
        have hpref_rep : IsUVRep u v
            ((Binit ++ Brev ++ Qlist.flatten ++ (s₁.map R).flatten).filter
              (fun z => decide (z = u ∨ z = v))) := by
          simp only [List.filter_append]
          exact isUVRep_append (isUVRep_append (isUVRep_append
            (by rw [hBinit_01 u v hu hv]; exact isUVRep_single u v)
            (by rw [hBrev_01 u v hu hv]; exact isUVRep_single u v)) hQ_rep) hs1_rep
        have hpref_ne :
            (Binit ++ Brev ++ Qlist.flatten ++ (s₁.map R).flatten).filter
              (fun z => decide (z = u ∨ z = v)) ≠ [] := by
          simp only [List.filter_append, hBinit_01 u v hu hv] <;> simp
        rcases isUVRep_ends_with_v hpref_rep hpref_ne with ⟨p, hp⟩
        have hRu : (R u).filter (fun z => decide (z = u ∨ z = v)) = [v, u] := by
          rw [hR_01 u u v hu hu hv]
          simp [hnotadj]
        refine ⟨v, p, u :: ((s₂.map R).flatten ++ Wlist.flatten).filter
            (fun z => decide (z = u ∨ z = v)), ?_⟩
        have hw_eq : w = (Binit ++ Brev ++ Qlist.flatten ++ (s₁.map R).flatten) ++ R u ++
            ((s₂.map R).flatten ++ Wlist.flatten) := by
          simp [w, Rlist, hC0_eq, List.append_assoc]
        rw [hw_eq, List.filter_append, List.filter_append, hp, hRu]
        simp [List.append_assoc]
      · -- Split C1 at v in Wlist: W(v) directly contains [u, u, v, v]!
        rcases List.append_of_mem ((hC1_mem v).mpr hv) with ⟨s₁, s₂, hC1_eq⟩
        have hWv : (W v).filter (fun z => decide (z = u ∨ z = v)) = [u, u, v, v] := by
          rw [hW_21 v u v hv hu hv]
          have hvu : ¬ G.Adj v u := fun h => hnotadj h.symm
          simp [hvu]
        refine ⟨u, (Binit ++ Brev ++ Qlist.flatten ++ Rlist.flatten ++ (s₁.map W).flatten).filter
            (fun z => decide (z = u ∨ z = v)),
          v :: v :: (s₂.map W).flatten.filter (fun z => decide (z = u ∨ z = v)), ?_⟩
        have hw_eq : w = (Binit ++ Brev ++ Qlist.flatten ++ Rlist.flatten ++ (s₁.map W).flatten) ++
            W v ++ (s₂.map W).flatten := by
          simp [w, Wlist, hC1_eq, List.append_assoc]
        rw [hw_eq, List.filter_append, List.filter_append, hWv]
        simp [List.append_assoc]
  -- Helper: symmetry of Alternate
  have halt_symm1 : ∀ x y : V, Alternate w x y → Alternate w y x := by
    intro x y h
    have e : w.filter (fun z => decide (z = y ∨ z = x)) =
        w.filter (fun z => decide (z = x ∨ z = y)) := filter_comm_eq w y x
    show ∀ i : ℕ, i + 1 < (w.filter (fun z => decide (z = y ∨ z = x))).length →
      (w.filter (fun z => decide (z = y ∨ z = x))).getD i y ≠
        (w.filter (fun z => decide (z = y ∨ z = x))).getD (i + 1) y
    intro i hi
    have hi' : i + 1 < (w.filter (fun z => decide (z = x ∨ z = y))).length := by
      rw [← e]; exact hi
    have hne : (w.filter (fun z => decide (z = x ∨ z = y))).getD i x ≠
        (w.filter (fun z => decide (z = x ∨ z = y))).getD (i + 1) x := h i hi'
    have g1 := getD_default_irrel (w.filter (fun z => decide (z = x ∨ z = y))) i y x (by omega)
    have g2 := getD_default_irrel (w.filter (fun z => decide (z = x ∨ z = y))) (i + 1) y x hi'
    rw [e, g1, g2]
    exact hne
  have halt_symm : ∀ x y : V, Alternate w x y ↔ Alternate w y x :=
    fun x y => ⟨halt_symm1 x y, halt_symm1 y x⟩
  refine ⟨w, hmem_w, ?_⟩
  intro x y hxy
  by_cases hceq : c x = c y
  · constructor
    · intro hadj
      exact absurd hceq (hc x y hadj)
    · intro halt
      exfalso
      refine not_alternate_of_adj_eq ?_ halt
      -- Directly dispatch by c x = 0, 1, 2
      rcases fin3_cases (c x) with hcx | hcx | hcx
      · have hcy : c y = 0 := hceq.symm.trans hcx
        have h2 : C2.filter (fun z => decide (z = x ∨ z = y)) = [] :=
          hfilt_nil C2 x y (fun z hz => by
            have hcz := (hC2_mem z).mp hz
            exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
        have h1 : C1.filter (fun z => decide (z = x ∨ z = y)) = [] :=
          hfilt_nil C1 x y (fun z hz => by
            have hcz := (hC1_mem z).mp hz
            exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
        have h2r : C2.reverse.filter (fun z => decide (z = x ∨ z = y)) = [] := by
          rw [List.filter_reverse, h2, List.reverse_nil]
        have h1r : C1.reverse.filter (fun z => decide (z = x ∨ z = y)) = [] := by
          rw [List.filter_reverse, h1, List.reverse_nil]
        rcases filter_pair_of_nodup hC0_nd hxy ((hC0_mem x).mpr hcx) ((hC0_mem y).mpr hcy) with h0 | h0
        · refine ⟨y, [x], x :: (Qlist.flatten ++ Rlist.flatten ++ Wlist.flatten).filter
            (fun z => decide (z = x ∨ z = y)), ?_⟩
          simp only [w, Binit, Brev, List.filter_append, List.filter_reverse, h2, h1, h2r, h1r, h0,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.cons_append,
            List.append_assoc, List.singleton_append]
        · refine ⟨x, [y], y :: (Qlist.flatten ++ Rlist.flatten ++ Wlist.flatten).filter
            (fun z => decide (z = x ∨ z = y)), ?_⟩
          simp only [w, Binit, Brev, List.filter_append, List.filter_reverse, h2, h1, h2r, h1r, h0,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.cons_append,
            List.append_assoc, List.singleton_append]
      · have hcy : c y = 1 := hceq.symm.trans hcx
        have h2 : C2.filter (fun z => decide (z = x ∨ z = y)) = [] :=
          hfilt_nil C2 x y (fun z hz => by
            have hcz := (hC2_mem z).mp hz
            exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
        have h0 : C0.filter (fun z => decide (z = x ∨ z = y)) = [] :=
          hfilt_nil C0 x y (fun z hz => by
            have hcz := (hC0_mem z).mp hz
            exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
        have h2r : C2.reverse.filter (fun z => decide (z = x ∨ z = y)) = [] := by
          rw [List.filter_reverse, h2, List.reverse_nil]
        have h0r : C0.reverse.filter (fun z => decide (z = x ∨ z = y)) = [] := by
          rw [List.filter_reverse, h0, List.reverse_nil]
        rcases filter_pair_of_nodup hC1_nd hxy ((hC1_mem x).mpr hcx) ((hC1_mem y).mpr hcy) with h1 | h1
        · refine ⟨y, [x], x :: (Qlist.flatten ++ Rlist.flatten ++ Wlist.flatten).filter
            (fun z => decide (z = x ∨ z = y)), ?_⟩
          simp only [w, Binit, Brev, List.filter_append, List.filter_reverse, h2, h0, h2r, h0r, h1,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.cons_append,
            List.append_assoc, List.singleton_append]
        · refine ⟨x, [y], y :: (Qlist.flatten ++ Rlist.flatten ++ Wlist.flatten).filter
            (fun z => decide (z = x ∨ z = y)), ?_⟩
          simp only [w, Binit, Brev, List.filter_append, List.filter_reverse, h2, h0, h2r, h0r, h1,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.cons_append,
            List.append_assoc, List.singleton_append]
      · have hcy : c y = 2 := hceq.symm.trans hcx
        have h0 : C0.filter (fun z => decide (z = x ∨ z = y)) = [] :=
          hfilt_nil C0 x y (fun z hz => by
            have hcz := (hC0_mem z).mp hz
            exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
        have h1 : C1.filter (fun z => decide (z = x ∨ z = y)) = [] :=
          hfilt_nil C1 x y (fun z hz => by
            have hcz := (hC1_mem z).mp hz
            exact ⟨fun h => by subst h; omega, fun h => by subst h; omega⟩)
        have h0r : C0.reverse.filter (fun z => decide (z = x ∨ z = y)) = [] := by
          rw [List.filter_reverse, h0, List.reverse_nil]
        have h1r : C1.reverse.filter (fun z => decide (z = x ∨ z = y)) = [] := by
          rw [List.filter_reverse, h1, List.reverse_nil]
        rcases filter_pair_of_nodup hC2_nd hxy ((hC2_mem x).mpr hcx) ((hC2_mem y).mpr hcy) with h2 | h2
        · refine ⟨y, [x], x :: (Qlist.flatten ++ Rlist.flatten ++ Wlist.flatten).filter
            (fun z => decide (z = x ∨ z = y)), ?_⟩
          simp only [w, Binit, Brev, List.filter_append, List.filter_reverse, h0, h1, h0r, h1r, h2,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.cons_append,
            List.append_assoc, List.singleton_append]
        · refine ⟨x, [y], y :: (Qlist.flatten ++ Rlist.flatten ++ Wlist.flatten).filter
            (fun z => decide (z = x ∨ z = y)), ?_⟩
          simp only [w, Binit, Brev, List.filter_append, List.filter_reverse, h0, h1, h0r, h1r, h2,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.append_nil, List.cons_append,
            List.append_assoc, List.singleton_append]
  · rcases fin3_cases (c x) with hcx | hcx | hcx <;>
      rcases fin3_cases (c y) with hcy | hcy | hcy
    · exact absurd (hcx.trans hcy.symm) hceq
    · exact hmain_ordered x y hxy (Or.inr (Or.inl ⟨hcx, hcy⟩))
    · rw [G.adj_comm, halt_symm]
      exact hmain_ordered y x hxy.symm (Or.inl ⟨hcy, hcx⟩)
    · rw [G.adj_comm, halt_symm]
      exact hmain_ordered y x hxy.symm (Or.inr (Or.inl ⟨hcy, hcx⟩))
    · exact absurd (hcx.trans hcy.symm) hceq
    · rw [G.adj_comm, halt_symm]
      exact hmain_ordered y x hxy.symm (Or.inr (Or.inr ⟨hcy, hcx⟩))
    · exact hmain_ordered x y hxy (Or.inl ⟨hcx, hcy⟩)
    · exact hmain_ordered x y hxy (Or.inr (Or.inr ⟨hcx, hcy⟩))
    · exact absurd (hcx.trans hcy.symm) hceq

end ThreeColorWordRep

section DeBruijn43

private def colorTable43 : List (Fin 3) :=
  [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 1, 2,
   2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 2, 0, 1, 1, 1, 0, 2, 2, 0, 2, 0, 0, 0, 2,
   2, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 0, 1]

private def code43 (u : Fin 4 → Fin 3) : ℕ :=
  27 * (u 0).val + 9 * (u 1).val + 3 * (u 2).val + (u 3).val

private def col43 (u : Fin 4 → Fin 3) : Fin 3 :=
  colorTable43.getD (code43 u) 0

private def shiftStep43 (a b c d e : Fin 3) : Bool :=
  let u : ℕ := 27 * a.val + 9 * b.val + 3 * c.val + d.val
  let v : ℕ := 27 * b.val + 9 * c.val + 3 * d.val + e.val
  (u == v) || (colorTable43.getD u 0 != colorTable43.getD v 0)

private lemma shiftStep43_all : ∀ a b c d e : Fin 3, shiftStep43 a b c d e = true := by
  decide

private lemma code43_inj {u v : Fin 4 → Fin 3} (h : code43 u = code43 v) : u = v := by
  funext i
  have h0 := (u 0).isLt; have h1 := (u 1).isLt; have h2 := (u 2).isLt; have h3 := (u 3).isLt
  have g0 := (v 0).isLt; have g1 := (v 1).isLt; have g2 := (v 2).isLt; have g3 := (v 3).isLt
  unfold code43 at h
  have e0 : u 0 = v 0 := Fin.ext (by omega)
  have e1 : u 1 = v 1 := Fin.ext (by omega)
  have e2 : u 2 = v 2 := Fin.ext (by omega)
  have e3 : u 3 = v 3 := Fin.ext (by omega)
  fin_cases i <;> assumption

private lemma col43_of_shift {u v : Fin 4 → Fin 3} (hne : u ≠ v) (hs : Shift 4 3 u v) :
    col43 u ≠ col43 v := by
  have h1 : u 1 = v 0 := hs 0 1 rfl
  have h2 : u 2 = v 1 := hs 1 2 rfl
  have h3 : u 3 = v 2 := hs 2 3 rfl
  have hstep := shiftStep43_all (u 0) (u 1) (u 2) (u 3) (v 3)
  have hcode : code43 u ≠ code43 v := fun hc => hne (code43_inj hc)
  have hv_code : code43 v = 27 * (u 1).val + 9 * (u 2).val + 3 * (u 3).val + (v 3).val := by
    simp [code43, h1, h2, h3]
  unfold shiftStep43 at hstep
  unfold col43
  rw [← hv_code] at hstep
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hstep
  exact hstep.resolve_left hcode

private lemma col43_proper : ∀ u v : Fin 4 → Fin 3, (S 4 3).Adj u v → col43 u ≠ col43 v := by
  intro u v hadj
  rcases hadj with ⟨hne, hs | hs⟩
  · exact col43_of_shift hne hs
  · exact (col43_of_shift hne.symm hs).symm

end DeBruijn43

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_14762.main) := by
  intro hmain
  letI : DecidableRel (S 4 3).Adj := Classical.decRel _
  have hnot := hmain 4 3 (by decide) (by decide)
  exact hnot (wordRepresentable_of_three_coloring (S 4 3) col43 col43_proper)
