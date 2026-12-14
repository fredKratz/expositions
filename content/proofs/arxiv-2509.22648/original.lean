import OMAStatements.S_arxiv_2509_22648

/-
Crux. For every t w : Nat with 4 ≤ w, define
c := (w+1) :: List.replicate (t+1) 4 ++ [1],
ss := 1 :: 1 :: List.replicate (t+1) 2 ++ (w-2) :: List.replicate (t+1) 2 ++ [1,1],
gs := none :: some 0 :: some 1 :: List.replicate t (some 0) ++
  none :: none :: List.replicate t (some 0) ++ [some 0, some 0].
Then countRows c ss gs 0 (List.replicate (t+3) 0) [] = 0.
The two columns force the unique final letter to occur in two different rows.
-/

open OMA.S_arxiv_2509_22648

namespace OMA
namespace Counterexample

private def entry (l : List Nat) (j : Nat) : Nat := l[j]?.getD 0

private def vec (m : Nat) (f : Nat → Nat) : List Nat :=
  List.ofFn fun j : Fin m => f j

@[simp] private theorem vec_length (m : Nat) (f : Nat → Nat) :
    (vec m f).length = m := by simp [vec]

@[simp] private theorem vec_entry {m : Nat} {f : Nat → Nat} {j : Nat} (hj : j < m) :
    entry (vec m f) j = f j := by
  simp [entry, vec, List.getElem?_ofFn, hj]

private theorem entry_eq_get {l : List Nat} {j : Nat} (h : j < l.length) :
    entry l j = l[j] := by simp [entry, List.getElem?_eq_getElem h]

private theorem ext_entry {l r : List Nat} (hlen : l.length = r.length)
    (he : ∀ j < l.length, entry l j = entry r j) : l = r := by
  apply List.ext_getElem hlen
  intro j h₁ h₂
  simpa [entry_eq_get h₁, entry_eq_get h₂] using he j h₁

private theorem entry_zip {l r : List Nat} {j : Nat} (hl : j < l.length)
    (hr : j < r.length) :
    entry (l.zipWith (· + ·) r) j = entry l j + entry r j := by
  simp [entry, List.getElem?_zipWith, List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr]

private theorem choices_mem {bounds : List Nat} {s : Nat} {row : List Nat} :
    row ∈ choices bounds s ↔
      row.length = bounds.length ∧ row.sum = s ∧
        ∀ j < bounds.length, entry row j ≤ entry bounds j := by
  induction bounds generalizing s row with
  | nil =>
      cases row <;> by_cases hs : s = 0 <;> simp_all [choices, eq_comm]
  | cons b bs ih =>
      cases row with
      | nil => simp [choices, List.mem_flatMap]
      | cons k ks =>
          simp only [choices, List.mem_flatMap, List.mem_range, List.mem_map,
            List.cons.injEq, exists_eq_right_right, List.length_cons, Nat.succ.injEq,
            List.sum_cons]
          constructor
          · rintro ⟨hk', hkr⟩
            obtain ⟨hl, hs, hb⟩ := ih.mp hkr
            refine ⟨hl, by omega, ?_⟩
            intro j hj
            cases j with
            | zero => simpa [entry] using (show k ≤ b by omega)
            | succ j =>
                simpa [entry, Nat.succ_eq_add_one] using hb j (by simpa using hj)
          · rintro ⟨hl, hs, hb⟩
            have hk : k ≤ b := by simpa [entry] using hb 0 (by simp)
            refine ⟨by omega, ih.mpr ⟨hl, by omega, ?_⟩⟩
            intro j hj
            simpa [entry, Nat.succ_eq_add_one] using hb (j+1) (by simpa using hj)

private def bounds (content : List Nat) (i : Nat) (used : List Nat) : List Nat :=
  content.mapIdx fun j cap =>
    if i < j then 0 else
    if j = 0 then cap - entry used j
    else min (cap - entry used j) (entry used (j-1) - entry used j)

@[simp] private theorem bounds_length (c : List Nat) (i : Nat) (u : List Nat) :
    (bounds c i u).length = c.length := by simp [bounds]

private theorem bounds_entry {c u : List Nat} {i j : Nat} (hj : j < c.length) :
    entry (bounds c i u) j =
      if i < j then 0 else
      if j = 0 then entry c j - entry u j
      else min (entry c j - entry u j) (entry u (j-1) - entry u j) := by
  rw [entry_eq_get (by simpa using hj), entry_eq_get hj]
  simp [bounds]

private def Gate (c : List Nat) (g : Option (Option Nat)) (prev row : List Nat) : Prop :=
  ∀ gap, g = some (some gap) →
    ∀ j < c.length, frontSum row (j+1) ≤ gap + frontSum prev j

private def Step (c : List Nat) (s : Nat) (g : Option (Option Nat))
    (i : Nat) (u prev row : List Nat) : Prop :=
  row ∈ choices (bounds c i u) s ∧ Gate c g prev row

-- A trace records the rows selected by one successful branch of countRows.
private inductive Trace (c : List Nat) :
    List Nat → List (Option Nat) → Nat → List Nat → List Nat → List (List Nat) → Prop
  | nil {g i u prev} (he : u = c) : Trace c [] g i u prev []
  | cons {s ss g i u prev row rows}
      (step : Step c s g.head? i u prev row)
      (rest : Trace c ss g.tail (i+1) (u.zipWith (· + ·) row) row rows) :
      Trace c (s :: ss) g i u prev (row :: rows)

private theorem sum_pos_iff {l : List Nat} : 0 < l.sum ↔ ∃ x ∈ l, 0 < x := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_pos_iff_pos_or_pos]

private theorem countRows_pos {c ss : List Nat} {g : List (Option Nat)}
    {i : Nat} {u prev : List Nat} :
    0 < countRows c ss g i u prev ↔ ∃ rows, Trace c ss g i u prev rows := by
  induction ss generalizing g i u prev with
  | nil =>
      simp only [countRows]
      constructor
      · intro h
        by_cases hu : u = c
        · exact ⟨[], Trace.nil hu⟩
        · simp [hu] at h
      · rintro ⟨rs, hr⟩
        cases hr with | nil hu => simp [hu]
  | cons s ss ih =>
      change 0 < ((choices (bounds c i u) s).filter _ |>.map _ |>.sum) ↔ _
      have hfilter (row : List Nat) :
          (match g.head? with
          | some (some gap) =>
              (List.range c.length).all fun j => decide
                (frontSum row (j+1) ≤ gap + frontSum prev j)
          | _ => true) = true ↔ Gate c g.head? prev row := by
        unfold Gate
        cases g.head? with
        | none => simp
        | some a =>
            cases a with
            | none => simp
            | some n => simp [List.all_eq_true]
      rw [sum_pos_iff]
      constructor
      · rintro ⟨x, hx, hc⟩
        obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hx
        obtain ⟨hm, hp⟩ := List.mem_filter.mp hm
        obtain ⟨rs, hrs⟩ := ih.mp hc
        exact ⟨row :: rs, Trace.cons ⟨hm, (hfilter row).mp hp⟩ hrs⟩
      · rintro ⟨rs, hr⟩
        cases hr with
        | cons hstep hrest =>
            exact ⟨_, List.mem_map.mpr ⟨_, List.mem_filter.mpr
              ⟨hstep.1, (hfilter _).mpr hstep.2⟩, rfl⟩, ih.mpr ⟨_, hrest⟩⟩

private def atRow (rs : List (List Nat)) (j : Nat) : List Nat := rs[j]?.getD []

private theorem trace_length {c ss g i u prev rs} (h : Trace c ss g i u prev rs) :
    rs.length = ss.length := by
  induction h <;> simp_all

private theorem trace_row {c ss g i u prev rs} (h : Trace c ss g i u prev rs) :
    ∀ j < ss.length,
      (atRow rs j).length = c.length ∧ (atRow rs j).sum = entry ss j ∧
      Gate c g[j]? (if j = 0 then prev else atRow rs (j-1)) (atRow rs j) := by
  induction h with
  | nil => simp
  | @cons s ss g i u prev row rows hs hr ih =>
      intro j hj
      cases j with
      | zero =>
          obtain ⟨hl, hsum, _⟩ := choices_mem.mp hs.1
          refine ⟨by simpa [atRow] using hl, by simpa [atRow, entry] using hsum, ?_⟩
          simpa [atRow, List.head?_eq_getElem?] using hs.2
      | succ j =>
          obtain ⟨hl, hsum, hg⟩ := ih j (by simpa using hj)
          refine ⟨by simpa [atRow] using hl, by simpa [atRow, entry] using hsum, ?_⟩
          rw [List.getElem?_tail] at hg
          cases j <;> simpa [atRow, Nat.succ_eq_add_one] using hg

private theorem trace_total {c ss g i u prev rs} (h : Trace c ss g i u prev rs)
    (hu : u.length = c.length) (j : Nat) (hj : j < c.length) :
    entry u j + (rs.map fun row => entry row j).sum = entry c j := by
  induction h with
  | nil he => simp [he]
  | @cons s ss g i u prev row rows hs hr ih =>
      have hrow : row.length = c.length := (choices_mem.mp hs.1).1.trans (bounds_length _ _ _)
      have he := ih (by simp [List.length_zipWith, hu, hrow])
      rw [entry_zip (by omega) (by omega)] at he
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem make_trace (c ss : List Nat) (g : List (Option Nat)) (i : Nat)
    (u r : Nat → List Nat)
    (hend : u (i + ss.length) = c)
    (hstep : ∀ j < ss.length,
      Step c (entry ss j) g[j]? (i+j) (u (i+j))
        (if i+j = 0 then [] else r (i+j-1)) (r (i+j)) ∧
      u (i+j+1) = (u (i+j)).zipWith (· + ·) (r (i+j))) :
    ∃ rs, Trace c ss g i (u i) (if i = 0 then [] else r (i-1)) rs := by
  induction ss generalizing g i with
  | nil => exact ⟨[], Trace.nil (by simpa using hend)⟩
  | cons s ss ih =>
      have h0 := hstep 0 (by simp)
      simp only [entry, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero] at h0
      have hend' : u (i+1+ss.length) = c := by
        rw [show i+1+ss.length = i+(s::ss).length by simp; omega]
        exact hend
      obtain ⟨rs, hres⟩ := ih g.tail (i+1) hend' (by
        intro j hj
        have hh := hstep (j+1) (by simpa using hj)
        rw [List.getElem?_tail, show i+1+j = i+(j+1) by omega]
        simpa [entry] using hh)
      refine ⟨r i :: rs, Trace.cons ?_ ?_⟩
      · simpa [List.head?_eq_getElem?] using h0.1
      · simpa [h0.2, Nat.add_sub_cancel] using hres

private theorem prefix_succ {r : List Nat} {j : Nat} (hj : j < r.length) :
    frontSum r (j+1) = frontSum r j + entry r j := by
  simp [frontSum, List.sum_take_succ r j hj, entry_eq_get hj]

private theorem last_pos {r : List Nat} {j c : Nat} (hr : r.length = j+1)
    (h₁ : frontSum r j < c) (h₂ : c ≤ r.sum) : 0 < entry r j := by
  have he := prefix_succ (r := r) (j := j) (by omega)
  have hf : frontSum r (j+1) = r.sum := by simp [frontSum, ← hr]
  omega

private theorem entry_le_sum (l : List Nat) (j : Nat) : entry l j ≤ l.sum := by
  induction l generalizing j with
  | nil => simp [entry]
  | cons x xs ih =>
      cases j with
      | zero => simp [entry]
      | succ j =>
          simpa [entry] using (show entry xs j ≤ x + xs.sum by have := ih j; omega)

private theorem two_entries_le_sum (l : List Nat) (i j : Nat) (hij : i < j) :
    entry l i + entry l j ≤ l.sum := by
  induction l generalizing i j with
  | nil => simp [entry]
  | cons x xs ih =>
      cases j with
      | zero => omega
      | succ j =>
          cases i with
          | zero => simpa [entry] using Nat.add_le_add_left (entry_le_sum xs j) x
          | succ i =>
              simpa [entry] using
                (show entry xs i + entry xs j ≤ x + xs.sum by have := ih i j (by omega); omega)

private theorem trace_no_two {c ss g i u prev rs}
    (h : Trace c ss g i u prev rs) (hu : u.length = c.length)
    {j x y : Nat} (hj : j < c.length) (hc : entry c j = 1)
    (hxy : x < y) (hy : y < ss.length)
    (hxpos : 0 < entry (atRow rs x) j) (hypos : 0 < entry (atRow rs y) j) : False := by
  let l := rs.map fun row => entry row j
  have htot := trace_total h hu j hj
  have hle := two_entries_le_sum l x y hxy
  have hx : x < rs.length := by rw [trace_length h]; omega
  have hy' : y < rs.length := by rwa [trace_length h]
  have e (k : Nat) (hk : k < rs.length) : entry l k = entry (atRow rs k) j := by
    simp [l, entry, atRow, List.getElem?_eq_getElem hk]
  rw [e x hx, e y hy'] at hle
  change entry u j + l.sum = entry c j at htot
  omega

-- pos measures the column within each row, counting from the first skew cell.
-- Its entry lies beyond the letters counted by the prefix of length len.
private theorem column_prefix {c ss g i u prev rs} (h : Trace c ss g i u prev rs)
    (start len : Nat) (pos : Nat → Nat)
    (hrow : start+len < ss.length) (hcol : len < c.length)
    (hpos : 0 < pos 0)
    (hgap : ∀ j < len, ∃ gap, g[start+j+1]? = some (some gap) ∧ pos (j+1) = gap + pos j) :
    frontSum (atRow rs (start+len)) len < pos len := by
  induction len with
  | zero => simpa [frontSum] using hpos
  | succ len ih =>
      change frontSum (atRow rs (start+len+1)) (len+1) < pos (len+1)
      have hprev := ih (by omega) (by omega) (fun j hj => hgap j (by omega))
      obtain ⟨gap, hgate, hpos'⟩ := hgap len (by omega)
      have hg := (trace_row h (start+len+1) (by omega)).2.2 gap hgate len (by omega)
      simp only [show ¬ start+len+1 = 0 by omega, if_false, Nat.add_sub_cancel] at hg
      rw [hpos']
      omega
private def content (t w : Nat) : List Nat := (w+1) :: List.replicate (t+1) 4 ++ [1]

private def leftSizes (t w : Nat) : List Nat :=
  List.replicate (t+2) 2 ++ w :: List.replicate (t+1) 2

private def leftGaps (t : Nat) : List (Option Nat) :=
  none :: List.replicate (t+1) (some 0) ++ none :: List.replicate (t+1) (some 0)

private def rightSizes (t w : Nat) : List Nat :=
  1 :: 1 :: List.replicate (t+1) 2 ++ (w-2) :: List.replicate (t+1) 2 ++ [1, 1]

private def rightGaps (t : Nat) : List (Option Nat) :=
  none :: some 0 :: some 1 :: List.replicate t (some 0) ++
    none :: none :: List.replicate t (some 0) ++ [some 0, some 0]

-- Read each row as its outer and inner boundary before deleting empty rows.
private def leftRaw (t w : Nat) : List (Nat × Nat) :=
  List.replicate (t+2) (w+2,w) ++ [(w,w), (w,0)] ++
    List.replicate (t+1) (2,0) ++ [(0,0), (0,0)]

private def rightRaw (t w : Nat) : List (Nat × Nat) :=
  [(w+2,w+1), (w+2,w+1)] ++ List.replicate (t+1) (w+2,w) ++
    [(w,2)] ++ List.replicate (t+1) (2,0) ++ [(1,0), (1,0)]

private def leftRows (t w : Nat) : List (Nat × Nat) :=
  List.replicate (t+2) (w+2,w) ++ (w,0) :: List.replicate (t+1) (2,0)

private def gapOf (up down : Nat × Nat) : Option Nat :=
  if down.1 ≤ up.2 then none else some (up.2 - down.2)

private theorem rowGaps_cons (u v : Nat × Nat) (l : List (Nat × Nat)) :
    rowGaps (u :: v :: l) = gapOf u v :: rowGaps (v :: l) := rfl

private theorem rowGaps_replicate (n : Nat) (u : Nat × Nat) (l : List (Nat × Nat)) :
    rowGaps (List.replicate (n+1) u ++ l) =
      List.replicate n (gapOf u u) ++ rowGaps (u :: l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change rowGaps (u :: u :: (List.replicate n u ++ l)) = _
      rw [rowGaps_cons]
      change _ :: rowGaps (List.replicate (n+1) u ++ l) = _
      rw [ih, List.replicate_succ, List.cons_append]

private theorem left_gaps {t w : Nat} (hw : 4 ≤ w) :
    none :: rowGaps (leftRows t w) = leftGaps t := by
  unfold leftRows leftGaps
  have h : rowGaps ((w, 0) :: List.replicate (t+1) (2, 0)) =
      List.replicate (t+1) (some 0) := by
    have h' : rowGaps ((2, 0) :: List.replicate t (2, 0)) =
        List.replicate t (some 0) := by
      simpa [List.replicate_succ, gapOf, show rowGaps [(2,0)] = [] by rfl]
        using rowGaps_replicate t (2, 0) []
    rw [List.replicate_succ, rowGaps_cons, h']
    rfl
  rw [rowGaps_replicate, rowGaps_cons, h]
  simp [gapOf, show ¬ w+2 ≤ w by omega]

private theorem right_gaps {t w : Nat} (hw : 4 ≤ w) :
    none :: rowGaps (rightRaw t w) = rightGaps t := by
  unfold rightRaw rightGaps
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  rw [rowGaps_cons]
  conv_lhs => rw [show List.replicate (t+1) (w+2,w) =
    (w+2,w) :: List.replicate t (w+2,w) by rw [List.replicate_succ]]
  rw [List.cons_append, rowGaps_cons]
  rw [← List.cons_append, ← List.replicate_succ, rowGaps_replicate]
  rw [rowGaps_cons]
  conv_lhs => rw [show List.replicate (t+1) (2,0) =
    (2,0) :: List.replicate t (2,0) by rw [List.replicate_succ]]
  rw [List.cons_append, rowGaps_cons]
  rw [show (2,0) :: (List.replicate t (2,0) ++ [(1,0), (1,0)]) =
      List.replicate (t+1) (2,0) ++ [(1,0), (1,0)] by rfl, rowGaps_replicate]
  simp [rowGaps_cons, gapOf, rowGaps, show ¬ w+2 ≤ w+1 by omega,
    show ¬ w+2 ≤ w by omega]

private theorem filter_content {t w : Nat} :
    (content t w).filter (0 < ·) = content t w := by
  simp [content, List.filter_append, List.filter_replicate]

private theorem left_diagram {t w : Nat} (hw : 4 ≤ w) :
    countDiagram (leftRaw t w) (content t w) =
      countRows (content t w) (leftSizes t w) (leftGaps t) 0
        (List.replicate (t+3) 0) [] := by
  have hfilter : (leftRaw t w).filter (fun p => p.2 < p.1) = leftRows t w := by
    simp [leftRaw, leftRows, List.filter_append, List.filter_replicate,
      show w < w+2 by omega, show 0 < w by omega]
  have hvalid : (leftRaw t w).any (fun (x,y) => x < y) = false := by
    simp [leftRaw, List.any_eq_false, List.mem_replicate]
  have hsizes : (leftRows t w).map (fun p => p.1-p.2) = leftSizes t w := by
    simp [leftRows, leftSizes]
  have hne : (leftSizes t w).length ≠ (content t w).length := by
    simp [leftSizes, content]
  have hlen : (content t w).length = t+3 := by simp [content]
  simp only [countDiagram, filter_content, hfilter, hvalid, hsizes, hne, if_false, Bool.false_eq_true,
    Nat.sub_zero, List.map_id_fun, List.map_id, id_eq, left_gaps hw]
  rw [hlen]
  simp

private theorem right_diagram {t w : Nat} (hw : 4 ≤ w) :
    countDiagram (rightRaw t w) (content t w) =
      countRows (content t w) (rightSizes t w) (rightGaps t) 0
        (List.replicate (t+3) 0) [] := by
  have hfilter : (rightRaw t w).filter (fun p => p.2 < p.1) = rightRaw t w := by
    simp [rightRaw, List.filter_append, List.filter_replicate,
      show w+1 < w+2 by omega, show w < w+2 by omega, show 2 < w by omega]
  have hvalid : (rightRaw t w).any (fun (x,y) => x < y) = false := by
    simp [rightRaw, List.any_eq_false, List.mem_replicate]
    omega
  have hsizes : (rightRaw t w).map (fun p => p.1-p.2) = rightSizes t w := by
    simp [rightRaw, rightSizes, show w+2-(w+1) = 1 by omega]
  have hne : (rightSizes t w).length ≠ (content t w).length := by
    simp [rightSizes, content]
  have hlen : (content t w).length = t+3 := by simp [content]
  simp only [countDiagram, filter_content, hfilter, hvalid, hsizes, hne, if_false, Bool.false_eq_true,
    Nat.sub_zero, List.map_id_fun, List.map_id, id_eq, right_gaps hw]
  rw [hlen]
  simp
private theorem content_length (t w : Nat) : (content t w).length = t+3 := by
  simp [content]

private theorem left_length (t w : Nat) : (leftSizes t w).length = 2*t+4 := by
  simp [leftSizes]
  omega

private theorem right_length (t w : Nat) : (rightSizes t w).length = 2*t+7 := by
  simp [rightSizes]
  omega

private theorem content_entry {t w j : Nat} (hj : j < t+3) :
    entry (content t w) j = if j = 0 then w+1 else if j = t+2 then 1 else 4 := by
  by_cases h0 : j = 0
  · subst j
    simp [content, entry]
  by_cases h1 : j-1 < t+1
  · have h2 : j ≠ t+2 := by omega
    simp [content, entry, List.getElem?_cons, List.getElem?_append, List.getElem?_replicate, h0, h1, h2]
  · have he : j = t+2 := by omega
    subst j
    simp [content, entry, List.getElem?_cons, List.getElem?_append]

private theorem upper_gap {t j : Nat} (hj : j < t+2) :
    (rightGaps t)[j+1]? = some (some (if j=1 then 1 else 0)) := by
  rcases j with _ | j
  · simp [rightGaps]
  rcases j with _ | j
  · simp [rightGaps]
  have h : j < t := by omega
  simp [rightGaps, List.getElem?_append, List.getElem?_replicate, h]

private theorem lower_gap {t j : Nat} (hj : j < t+2) :
    (rightGaps t)[t+4+j+1]? = some (some 0) := by
  have he : t+4+j+1 = 3+(t+2+j) := by omega
  rw [he]
  simp only [rightGaps, Nat.add_comm 3, show ∀ n : Nat, n+3 = n+1+1+1 by omega,
    List.append_assoc, List.cons_append, List.getElem?_cons_succ]
  rw [List.getElem?_append]
  simp only [List.length_replicate, show ¬ t+2+j < t by omega, if_false,
    show t+2+j-t = j+1+1 by omega, List.getElem?_cons_succ]
  rw [List.getElem?_append]
  by_cases h : j < t
  · simp [List.getElem?_replicate, h]
  · have h' : j-t = 0 ∨ j-t = 1 := by omega
    rcases h' with h' | h' <;> simp [h, h']

private theorem upper_size (t w : Nat) : entry (rightSizes t w) (t+2) = 2 := by
  simp [rightSizes, entry, List.getElem?_append, List.getElem?_replicate]

private theorem lower_size (t w : Nat) : entry (rightSizes t w) (t+4+(t+2)) = 1 := by
  let pre := 1 :: 1 :: List.replicate (t+1) 2 ++ (w-2) :: List.replicate (t+1) 2
  change entry (pre ++ [1,1]) (t+4+(t+2)) = 1
  have hp : pre.length = 2*t+5 := by simp [pre]; omega
  simp [entry, List.getElem?_append, hp, show ¬ t+4+(t+2) < 2*t+5 by omega,
    show t+4+(t+2)-(2*t+5) = 1 by omega]

private theorem right_zero (t w : Nat) :
    countRows (content t w) (rightSizes t w) (rightGaps t) 0
      (List.replicate (t+3) 0) [] = 0 := by
  by_contra hn
  obtain ⟨rs, hr⟩ := countRows_pos.mp (Nat.pos_of_ne_zero hn)
  have hlen := content_length t w
  have hsize := right_length t w
  have hupper := column_prefix hr 0 (t+2) (fun j => if j < 2 then 1 else 2)
    (by omega) (by omega) (by simp) (by
      intro j hj
      refine ⟨if j=1 then 1 else 0, by simpa using upper_gap hj, ?_⟩
      split_ifs <;> omega)
  have hlower := column_prefix hr (t+4) (t+2) (fun _ => 1)
    (by omega) (by omega) (by simp) (by
      intro j hj
      exact ⟨0, lower_gap hj, rfl⟩)
  have hu := trace_row hr (t+2) (by omega)
  have hl := trace_row hr (t+4+(t+2)) (by omega)
  have p₁ : 0 < entry (atRow rs (t+2)) (t+2) := by
    apply last_pos (c := 2) (by omega)
    · simpa using hupper
    · rw [hu.2.1, upper_size]
  have p₂ : 0 < entry (atRow rs (t+4+(t+2))) (t+2) := by
    apply last_pos (c := 1) (by omega)
    · exact hlower
    · rw [hl.2.1, lower_size]
  apply trace_no_two hr (by simp [hlen]) (j := t+2) (x := t+2) (y := t+4+(t+2))
    (by omega) ?_ (by omega) (by omega) p₁ p₂
  rw [content_entry (by omega)]
  simp
private def letter (k v j : Nat) : Nat := if j = k then v else 0

-- The endpoint filling has a block of double letters, one wide row,
-- and a second block of double letters. Indices start at zero.
private def rowValue (t w i j : Nat) : Nat :=
  if i < t+2 then letter i 2 j
  else if i = t+2 then letter 0 (w-1) j + letter (t+2) 1 j
  else letter (i-(t+2)) 2 j

private def usedValue (t w i j : Nat) : Nat :=
  if i ≤ t+2 then if j < i then 2 else 0
  else if j = 0 then w+1 else if j = t+2 then 1
  else if j < i-(t+2) then 4 else 2

private def witnessRow (t w i : Nat) : List Nat := vec (t+3) (rowValue t w i)

private def witnessUsed (t w i : Nat) : List Nat := vec (t+3) (usedValue t w i)

private theorem vec_take (m j : Nat) (f : Nat → Nat) (hj : j ≤ m) :
    (vec m f).take j = vec j f := by
  apply ext_entry (by simp [List.length_take, hj])
  intro k hk
  have hk' : k < j := by simpa [List.length_take, hj] using hk
  simp [entry, vec, List.getElem?_take, List.getElem?_ofFn, hk', show k < m by omega]

private theorem prefix_vec {m j : Nat} (f : Nat → Nat) (hj : j ≤ m) :
    frontSum (vec m f) j = ∑ k ∈ Finset.range j, f k := by
  rw [frontSum, vec_take m j f hj]
  simp only [vec, List.sum_ofFn, Fin.sum_univ_eq_sum_range]

private theorem sum_letter (j k v : Nat) :
    (∑ x ∈ Finset.range j, letter k v x) = if k < j then v else 0 := by
  simp [letter, Finset.sum_ite_eq']

private theorem witness_prefix {t w i j : Nat} (hj : j ≤ t+3) :
    frontSum (witnessRow t w i) j =
      if i < t+2 then (if i < j then 2 else 0)
      else if i = t+2 then (if 0 < j then w-1 else 0) + (if t+2 < j then 1 else 0)
      else if i-(t+2) < j then 2 else 0 := by
  rw [witnessRow, prefix_vec _ hj]
  by_cases hi : i < t+2
  · simp [rowValue, hi, sum_letter]
  by_cases he : i = t+2
  · simp [rowValue, hi, he, Finset.sum_add_distrib, sum_letter]
  · simp [rowValue, hi, he, sum_letter]

private theorem left_size {t w i : Nat} (hi : i < 2*t+4) :
    entry (leftSizes t w) i = if i = t+2 then w else 2 := by
  by_cases h : i < t+2
  · simp [leftSizes, entry, List.getElem?_append, List.getElem?_replicate, h,
      show i ≠ t+2 by omega]
  · by_cases he : i = t+2
    · simp [leftSizes, entry, he, List.getElem?_append]
    · have h₀ : i-(t+2) ≠ 0 := by omega
      have h₁ : i-(t+2)-1 < t+1 := by omega
      simp [leftSizes, entry, List.getElem?_append, List.getElem?_cons, List.getElem?_replicate,
        h, he, h₀, h₁]

private theorem witness_sum {t w i : Nat} (hw : 4 ≤ w) (hi : i < 2*t+4) :
    (witnessRow t w i).sum = entry (leftSizes t w) i := by
  have h := witness_prefix (t := t) (w := w) (i := i) (j := t+3) (by omega)
  simp only [frontSum, witnessRow] at h
  rw [List.take_of_length_le (show (vec (t+3) (rowValue t w i)).length ≤ t+3 by simp)] at h
  rw [witnessRow, h, left_size hi]
  split_ifs <;> omega

private theorem witness_add {t w i j : Nat} (hw : 4 ≤ w) (hi : i < 2*t+4)
    (hj : j < t+3) :
    usedValue t w (i+1) j = usedValue t w i j + rowValue t w i j := by
  unfold usedValue rowValue letter
  split_ifs <;> omega

private theorem witness_allowed {t w i j : Nat} (hw : 4 ≤ w) (hi : i < 2*t+4)
    (hj : j < t+3) (hp : rowValue t w i j ≠ 0) :
    j ≤ i ∧ rowValue t w i j ≤ entry (content t w) j - usedValue t w i j ∧
      (j ≠ 0 → rowValue t w i j ≤ usedValue t w i (j-1) - usedValue t w i j) := by
  rw [content_entry hj]
  unfold rowValue letter at hp ⊢
  unfold usedValue
  split_ifs at hp ⊢ <;> omega

private theorem left_gap_middle (t : Nat) : (leftGaps t)[t+2]? = some none := by
  simp [leftGaps, List.getElem?_append]

private theorem witness_gate {t w i : Nat} (hw : 4 ≤ w) :
    Gate (content t w) (leftGaps t)[i]?
      (if i = 0 then [] else witnessRow t w (i-1)) (witnessRow t w i) := by
  intro gap hg j hj
  have hi₀ : i ≠ 0 := by rintro rfl; simp [leftGaps] at hg
  have hi₁ : i ≠ t+2 := by rintro rfl; simpa [left_gap_middle] using hg
  rw [content_length] at hj
  rw [if_neg hi₀, witness_prefix (by omega), witness_prefix (by omega)]
  split_ifs <;> omega

private theorem witness_init (t w : Nat) : witnessUsed t w 0 = List.replicate (t+3) 0 := by
  apply ext_entry (by simp [witnessUsed])
  intro j hj
  simp only [witnessUsed, vec_length] at hj
  rw [witnessUsed, vec_entry hj]
  simp [usedValue, entry, List.getElem?_replicate, hj]

private theorem witness_final (t w : Nat) : witnessUsed t w (2*t+4) = content t w := by
  apply ext_entry (by simp [witnessUsed, content_length])
  intro j hj
  simp only [witnessUsed, vec_length] at hj
  rw [content_entry hj]
  simp only [witnessUsed, vec_entry hj, usedValue]
  split_ifs <;> omega

private theorem left_pos {t w : Nat} (hw : 4 ≤ w) :
    0 < countRows (content t w) (leftSizes t w) (leftGaps t) 0
      (List.replicate (t+3) 0) [] := by
  rw [← witness_init t w]
  apply countRows_pos.mpr
  simpa only [if_true] using make_trace (content t w) (leftSizes t w) (leftGaps t) 0
    (witnessUsed t w) (witnessRow t w) (by simpa [left_length] using witness_final t w) (by
      intro i hi
      rw [left_length] at hi
      simp only [Nat.zero_add]
      refine ⟨⟨choices_mem.mpr ⟨by simp [witnessRow, content_length], witness_sum hw hi, ?_⟩,
        witness_gate hw⟩, ?_⟩
      · intro j hj
        rw [bounds_length, content_length] at hj
        have hlen : j < (content t w).length := by simpa [content_length] using hj
        rw [bounds_entry hlen]
        simp only [witnessRow, witnessUsed, vec_entry hj, vec_entry (show j-1 < t+3 by omega)]
        by_cases hr : rowValue t w i j = 0
        · simp [hr]
        obtain ⟨ha, hb, hc⟩ := witness_allowed hw hi hj hr
        by_cases hz : j = 0
        · simpa [show ¬ i < j by omega, hz] using hb
        · simpa [show ¬ i < j by omega, hz, le_min_iff] using And.intro hb (hc hz)
      · apply ext_entry (by simp [witnessUsed, witnessRow, List.length_zipWith])
        intro j hj
        simp only [witnessUsed, vec_length] at hj
        rw [entry_zip (by simpa [witnessUsed] using hj) (by simpa [witnessRow] using hj)]
        simp only [witnessUsed, witnessRow, vec_entry hj]
        exact witness_add hw hi hj)
-- The starting partition has height t+3 and width w.
private def rectangle (t w : Nat) : List Nat := List.replicate (t+3) w

private def shape (t w k : Nat) : List Nat :=
  (w+k) :: (w+k) :: List.replicate (t+1) w ++ List.replicate k 2

private def targetShape (t w : Nat) : List Nat :=
  List.replicate (t+4) (w+2) ++ (w+1) :: List.replicate (t+1) (w-2) ++ [1]

private theorem shape_zero (t w : Nat) : shape t w 0 = rectangle t w := by
  simp [shape, rectangle, List.replicate_succ]

private theorem rectangle_part {t w : Nat} (hw : 4 ≤ w) : IsPartition (rectangle t w) := by
  have hp : 0 < w := by omega
  simp [IsPartition, rectangle, List.pairwise_replicate, List.mem_replicate, hp]

private theorem shape_part {t w k : Nat} (hw : 4 ≤ w) : IsPartition (shape t w k) := by
  have hp : 0 < w := by omega
  have hq : 0 < w+k := by omega
  simp [IsPartition, shape, List.pairwise_cons, List.pairwise_append,
    List.pairwise_replicate, List.mem_replicate, hp, hq]
  omega

private theorem shape_fits {t w k : Nat} (hk : k ≤ 2) : Fits (2*t+7) (w+2) (shape t w k) := by
  simp [Fits, shape, List.mem_replicate]
  omega

private theorem target_part {t w : Nat} (hw : 4 ≤ w) : IsPartition (targetShape t w) := by
  have hp : 0 < w-2 := by omega
  simp [IsPartition, targetShape, List.pairwise_cons, List.pairwise_append,
    List.pairwise_replicate, List.mem_replicate, hp]
  omega

private theorem target_fits {t w : Nat} : Fits (2*t+7) (w+2) (targetShape t w) := by
  simp [Fits, targetShape, List.mem_replicate]
  omega

private theorem repeat_singleton (k : Nat) :
    (List.replicate k ([2] : List Nat)).flatten = List.replicate k 2 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem mapIdx_const {α β : Type} (f : α → β) (l : List α) :
    l.mapIdx (fun _ => f) = l.map f := by
  induction l <;> simp_all [List.mapIdx_cons]

private theorem growth {t w : Nat} (hw : 4 ≤ w) (k : Nat) :
    grow (rectangle t w) [2] [1,1] k = (shape t w k).map Int.ofNat := by
  have hs : (rectangle t w ++ List.replicate k 2).Pairwise (fun x y => y ≤ x) := by
    simp [rectangle, List.pairwise_append, List.pairwise_replicate, List.mem_replicate]
    omega
  have hpad : ([1,1] : List Int).length - (rectangle t w ++ List.replicate k 2).length = 0 := by
    simp [rectangle]
    omega
  unfold grow
  rw [repeat_singleton, List.mergeSort_eq_self _ hs]
  dsimp only
  rw [hpad]
  simp only [List.replicate_zero, List.append_nil]
  change (w :: w :: (List.replicate (t+1) w ++ List.replicate k 2)).mapIdx _ = _
  simp only [shape, List.mapIdx_cons, List.map_cons]
  have hz (j : Nat) : (([1,1] : List Int)[j+1+1]?).getD 0 = 0 := by simp
  simp only [hz, mul_zero, add_zero, mapIdx_const]
  simp

private theorem asPartition_cast {p : List Nat} (hp : IsPartition p) :
    asPartition (p.map Int.ofNat) = some p := by
  have hpair : (p.map Int.ofNat).Pairwise (· ≥ ·) := by
    simpa [List.pairwise_map] using hp.1
  have hnon : ∀ x ∈ p.map Int.ofNat, (0 : Int) ≤ x := by simp
  have hm : (p.map Int.ofNat).map Int.toNat = p := by
    simp [List.map_map, Function.comp_def]
  have hf : p.filter (0 < ·) = p := by
    simpa [List.filter_eq_self] using hp.2
  simp [asPartition, hpair, hnon, hm, hf]

private theorem growth_part {t w : Nat} (hw : 4 ≤ w) (k : Nat) :
    asPartition (grow (rectangle t w) [2] [1,1] k) = some (shape t w k) := by
  rw [growth hw k, asPartition_cast (shape_part hw)]

private theorem fit_option {h w : Nat} {p : List Nat} (hp : Fits h w p) :
    OptionFits h w (some p) := by
  intro q hq
  cases hq
  exact hp
private theorem comp_shape_two {t w : Nat} (hw : 4 ≤ w) :
    complement (2*t+7) (w+2) (shape t w 2) =
      List.replicate (t+2) (w+2) ++
        ([w,w] ++ (List.replicate (t+1) 2 ++ [0,0])) := by
  have h : (shape t w 2).length = t+5 := by simp [shape]
  have he : 2*t+7-(t+5) = t+2 := by omega
  simp [complement, h, he, shape, List.reverse_append, List.append_assoc,
    show w+2-2 = w by omega]

private theorem comp_shape_one {t w : Nat} (hw : 4 ≤ w) :
    complement (2*t+7) (w+2) (shape t w 1) =
      List.replicate (t+3) (w+2) ++ (w :: List.replicate (t+1) 2 ++ [1,1]) := by
  have h : (shape t w 1).length = t+4 := by simp [shape]
  have he : 2*t+7-(t+4) = t+3 := by omega
  simp [complement, h, he, shape, List.reverse_append, List.append_assoc,
    show w+2-2 = w by omega, show w+2-(w+1) = 1 by omega]

private theorem comp_target {t w : Nat} (hw : 4 ≤ w) :
    complement (2*t+7) (w+2) (targetShape t w) =
      content t w ++ List.replicate (t+4) 0 := by
  have h : (targetShape t w).length = 2*t+7 := by simp [targetShape]; omega
  rw [complement, h, Nat.sub_self]
  simp [targetShape, content, List.reverse_append, List.append_assoc,
    show w+2-1 = w+1 by omega, show w+2-(w+1) = 1 by omega,
    show w+2-(w-2) = 4 by omega]

private theorem inner_left (t w : Nat) :
    rectangle t w ++ List.replicate (2*t+7-(rectangle t w).length) 0 =
      List.replicate (t+2) w ++ ([w,0] ++ (List.replicate (t+1) 0 ++ [0,0])) := by
  have h : 2*t+7-(rectangle t w).length = 1+(t+1)+2 := by simp [rectangle]; omega
  rw [h, List.replicate_add, List.replicate_add, rectangle,
    show t+3 = (t+2)+1 by omega, List.replicate_add]
  simp [List.append_assoc]

private theorem inner_right (t w : Nat) :
    shape t w 1 ++ List.replicate (2*t+7-(shape t w 1).length) 0 =
      [w+1,w+1] ++ (List.replicate (t+1) w ++
        ([2] ++ (List.replicate (t+1) 0 ++ [0,0]))) := by
  have h : 2*t+7-(shape t w 1).length = (t+1)+2 := by simp [shape]; omega
  rw [h, List.replicate_add]
  simp [shape, List.append_assoc]

private theorem zip_left {t w : Nat} (hw : 4 ≤ w) :
    (complement (2*t+7) (w+2) (shape t w 2)).zip
      (rectangle t w ++ List.replicate (2*t+7-(rectangle t w).length) 0) =
      leftRaw t w := by
  rw [comp_shape_two hw, inner_left, List.zip_append (by simp), List.zip_append (by simp),
    List.zip_append (by simp)]
  simp [leftRaw, List.zip_replicate, List.append_assoc]

private theorem zip_right {t w : Nat} (hw : 4 ≤ w) :
    (complement (2*t+7) (w+2) (shape t w 1)).zip
      (shape t w 1 ++ List.replicate (2*t+7-(shape t w 1).length) 0) =
      rightRaw t w := by
  rw [comp_shape_one hw, inner_right,
    show List.replicate (t+3) (w+2) =
        [w+2,w+2] ++ List.replicate (t+1) (w+2) by rfl]
  simp only [List.append_assoc]
  rw [List.zip_append (by simp), List.zip_append (by simp)]
  rw [show (w :: List.replicate (t+1) 2 ++ [1,1]) =
        [w] ++ (List.replicate (t+1) 2 ++ [1,1]) by rfl,
    List.zip_append (by simp), List.zip_append (by simp)]
  simp [rightRaw, List.zip_replicate, List.append_assoc]

private theorem count_with_padding (rows : List (Nat × Nat)) (l : List Nat) (n : Nat) :
    countDiagram rows (l ++ List.replicate n 0) = countDiagram rows l := by
  have hf : (l ++ List.replicate n 0).filter (0 < ·) = l.filter (0 < ·) := by
    simp [List.filter_append, List.filter_replicate]
  unfold countDiagram
  rw [hf]

private theorem endpoints_pos {t w : Nat} (hw : 4 ≤ w) :
    0 < lr (2*t+7) (w+2) (shape t w 0) (shape t w 2) (targetShape t w) := by
  rw [lr, tableauCount, shape_zero, zip_left hw, comp_target hw,
    count_with_padding, left_diagram hw]
  exact left_pos hw

private theorem middle_zero {t w : Nat} (hw : 4 ≤ w) :
    lr (2*t+7) (w+2) (shape t w 1) (shape t w 1) (targetShape t w) = 0 := by
  rw [lr, tableauCount, zip_right hw, comp_target hw, count_with_padding, right_diagram hw]
  exact right_zero t w

end Counterexample
end OMA

open OMA.Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_22648.main) := by
  intro h
  have hb : IsPartition [2] := by simp [IsPartition]
  obtain ⟨L, W, hclaim⟩ := h [1,1] [2] hb
  let w := W+4
  have hw : 4 ≤ w := by dsimp [w]; omega
  have hl : L ≤ (rectangle L w).length := by simp [rectangle]
  have hw' : W ≤ (rectangle L w).getLastD 0 := by
    simp [rectangle, List.getLastD_eq_getLast?, List.getLast?_replicate, w]
  have hh := hclaim (rectangle L w) (rectangle_part hw) hl hw' 1 0 (2*L+7) (w+2)
    (by omega) (targetShape L w) (target_part hw) target_fits
  change (OptionFits (2*L+7) (w+2) (asPartition (grow (rectangle L w) [2] [1,1] 0)) →
    OptionFits (2*L+7) (w+2) (asPartition (grow (rectangle L w) [2] [1,1] 1)) →
    OptionFits (2*L+7) (w+2) (asPartition (grow (rectangle L w) [2] [1,1] 1)) →
    OptionFits (2*L+7) (w+2) (asPartition (grow (rectangle L w) [2] [1,1] 2)) → _) at hh
  simp only [Nat.reduceSub, Nat.reduceAdd, growth_part hw] at hh
  have hle := hh (fit_option (shape_fits (by omega))) (fit_option (shape_fits (by omega)))
    (fit_option (shape_fits (by omega))) (fit_option (shape_fits (by omega)))
  change lr (2*L+7) (w+2) (shape L w 0) (shape L w 2) (targetShape L w) ≤
    lr (2*L+7) (w+2) (shape L w 1) (shape L w 1) (targetShape L w) at hle
  rw [middle_zero hw] at hle
  exact (Nat.not_lt_of_ge hle) (endpoints_pos hw)
