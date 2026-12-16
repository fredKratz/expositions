import OMAStatements.S_oeis_a371561

namespace OMA.S_oeis_a371561

/- The odd digit products in the inverse tree of 5. -/
def states : List ℕ := [5,15,35,75,135,175,315,1575,1715,3375,59535,77175]
def answers : List ℕ :=
  [5,35,57,355,359,557,579,3335,3357,5579,5777,33557,35559,333555,357799,557779,3335779,3355777,33333577]

/- Enumerate sorted input digits from right to left, dividing out their product as we go. -/
def produce : ℕ → ℕ → ℕ → List ℕ
  | 0, t, _ => if t = 1 then [0] else []
  | k+1, t, hi => (if t = 1 then [0] else []) ++
      (List.range (hi+1)).flatMap fun d =>
        if 2 ≤ d ∧ d ∣ t then (produce k (t / d) d).map (fun a => d+10*a) else []

lemma enumeration (k t hi : ℕ) (ds : List ℕ) (hlen : ds.length ≤ k)
    (bounded : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ hi) (sort : ds.Pairwise (· ≥ ·))
    (prod : ds.prod = t) : Nat.ofDigits 10 ds ∈ produce k t hi := by
  induction k generalizing t hi ds with
  | zero =>
    have : ds = [] := List.length_eq_zero_iff.mp (by omega)
    subst ds
    simp_all [produce, Nat.ofDigits]
  | succ k ih =>
    cases ds with
    | nil => simp_all [produce, Nat.ofDigits]
    | cons d ds =>
      obtain ⟨dl,du⟩ := bounded d (by simp)
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp sort
      have eq : t = d * ds.prod := by simpa using prod.symm
      have ed : d ∣ t := ⟨ds.prod,eq⟩
      have div : t/d = ds.prod := by simp [eq, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨d, List.mem_range.mpr (by omega), ?_⟩
      have hd : 2 ≤ d ∧ d ∣ t := ⟨dl,ed⟩
      simp only [if_pos hd, List.mem_map]
      refine ⟨Nat.ofDigits 10 ds, ?_, rfl⟩
      apply ih _ _ _ (by simpa using hlen)
      · exact fun a ha => ⟨(bounded a (by simp [ha])).1, head a ha⟩
      · exact tail
      · exact div.symm

lemma pow_len (ds : List ℕ) (h : ∀ d ∈ ds, 2 ≤ d) : 2 ^ ds.length ≤ ds.prod := by
  induction ds with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (h a (by simp)) (ih (fun d hd => h d (by simp [hd])))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma table : states.all (fun t => (produce 16 t 9).all (fun n => answers.contains n)) = true := by
  decide +kernel

lemma bounded_states : states.all (fun n => decide (0 < n ∧ n < 2^17)) = true := by decide

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma listed (n : ℕ) (h : n ∈ answers) : IsTerm n := by
  have checks : answers.all (fun n => decide (0 < n ∧ digitProd^[9] n = 5 ∧
      1 ∉ Nat.digits 10 n ∧ (Nat.digits 10 n).reverse.Pairwise (· ≤ ·))) = true := by decide +kernel
  obtain ⟨hn,hh,hd,hs⟩ := of_decide_eq_true ((List.all_eq_true.mp checks) n h)
  exact ⟨hn, ⟨9, hh⟩, hd, hs⟩

lemma extract (n : ℕ) (h : IsTerm n) (hs : digitProd n ∈ states) : n ∈ answers := by
  let ds := Nat.digits 10 n
  obtain ⟨hp,hu⟩ := of_decide_eq_true ((List.all_eq_true.mp bounded_states) _ hs)
  have nonzero : 0 ∉ ds := fun hz => by
    have hz' := List.prod_eq_zero hz
    exact (Nat.ne_of_gt hp) hz'
  have bounds (d : ℕ) (hd : d ∈ ds) : 2 ≤ d ∧ d ≤ 9 := by
    have h0 : d ≠ 0 := fun e => nonzero (e ▸ hd)
    have h1 : d ≠ 1 := fun e => h.2.2.1 (e ▸ hd)
    have hl := Nat.digits_lt_base (by decide : 1 < 10) hd
    omega
  have len : ds.length ≤ 16 := by
    by_contra! large
    have h17 := Nat.pow_le_pow_right (by decide : 0 < 2) large
    have ph := pow_len ds (fun d hd => (bounds d hd).1)
    change ds.prod < 2^17 at hu
    omega
  have sort : ds.Pairwise (· ≥ ·) := List.pairwise_reverse.mp h.2.2.2
  have mem := enumeration 16 _ 9 ds len bounds sort rfl
  rw [show Nat.ofDigits 10 ds = n from Nat.ofDigits_digits 10 n] at mem
  exact List.contains_iff_mem.mp (List.all_eq_true.mp ((List.all_eq_true.mp table) _ hs) n mem)

/- Backward induction starts at 5. Only values already obtained as digit products need preimage closure. -/
lemma from_preimage_closure
    (closure : ∀ m : ℕ, digitProd (digitProd m) ∈ states → digitProd m ∈ states) :
    ∀ n : ℕ, IsTerm n ↔ n ∈ answers := by
  have back (j m : ℕ) (h : digitProd^[j] (digitProd m) = 5) : digitProd m ∈ states := by
    induction j generalizing m with
    | zero => rw [show digitProd m = 5 from h]; decide
    | succ j ih =>
      apply closure
      apply ih (digitProd m)
      simpa only [Function.iterate_succ_apply] using h
  intro n
  refine ⟨fun h => ?_, listed n⟩
  obtain ⟨j,hj⟩ := h.2.1
  cases j with
  | zero => rw [show n = 5 from hj]; decide
  | succ j => exact extract n h (back j n (by simpa only [Function.iterate_succ_apply] using hj))

lemma states_odd : states.all (fun n => decide (1 < n ∧ n % 2 = 1)) = true := by decide

lemma odd_of_next (n : ℕ) (h : digitProd n ∈ states) : n % 2 = 1 := by
  obtain ⟨hbig, hodd⟩ := of_decide_eq_true ((List.all_eq_true.mp states_odd) _ h)
  have reconstruction := Nat.ofDigits_digits 10 n
  cases he : Nat.digits 10 n with
  | nil => simp [digitProd,he] at hbig
  | cons d ds =>
    rw [he] at reconstruction
    simp only [Nat.ofDigits] at reconstruction
    rw [digitProd, he, List.prod_cons, Nat.mul_mod] at hodd
    have hd : d % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one d with h₀|h₁
      · simp [h₀] at hodd
      · exact h₁
    rw [← reconstruction, Nat.add_mod, Nat.mul_mod]
    norm_num [hd]

lemma smooth_prod (ds : List ℕ) (hb : ∀ d ∈ ds, d < 10) (ho : ds.prod % 2 = 1) :
    ∃ a b c : ℕ, ds.prod = 3^a * 5^b * 7^c := by
  induction ds with
  | nil => exact ⟨0,0,0,by decide⟩
  | cons d ds ih =>
    have eq : d % 2 * (ds.prod % 2) % 2 = 1 := by rwa [List.prod_cons, Nat.mul_mod] at ho
    have oddd : d % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one d with hz|hz
      · simp [hz] at eq
      · exact hz
    have oddt : ds.prod % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one ds.prod with hz|hz
      · simp [hz] at eq
      · exact hz
    obtain ⟨a,b,c,he⟩ := ih (fun d hd => hb d (by simp [hd])) oddt
    have hd := hb d (by simp)
    simp only [List.prod_cons,he]
    rcases (show d=1 ∨ d=3 ∨ d=5 ∨ d=7 ∨ d=9 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact ⟨a,b,c,by ring⟩
    · exact ⟨a+1,b,c,by ring⟩
    · exact ⟨a,b+1,c,by ring⟩
    · exact ⟨a,b,c+1,by ring⟩
    · exact ⟨a+2,b,c,by ring⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma low_smooth (a b c : ℕ) (h : 3^a * 5^b * 7^c < 10^7)
    (key : digitProd (3^a * 5^b * 7^c) ∈ states) : 3^a * 5^b * 7^c ∈ states := by
  let P (a b c : ℕ) := 3^a * 5^b * 7^c
  have table' : ∀ a : Fin 15, ∀ b : Fin 11, ∀ c : Fin 9,
      P a b c < 10^7 → digitProd (P a b c) ∈ states → P a b c ∈ states := by
    decide +kernel
  have lowa : a < 15 := by
    by_contra! h'
    have ha := Nat.pow_le_pow_right (by decide : 0 < 3) h'
    have one : 1 ≤ 5^b * 7^c := Nat.succ_le_of_lt (by positivity)
    have hb := Nat.mul_le_mul_left (3^a) one
    norm_num at ha
    grind [Nat.mul_assoc]
  have lowb : b < 11 := by
    by_contra! h'
    have ha := Nat.pow_le_pow_right (by decide : 0 < 5) h'
    have one : 1 ≤ 3^a * 7^c := Nat.succ_le_of_lt (by positivity)
    have hb := Nat.mul_le_mul_left (5^b) one
    norm_num at ha
    grind [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have lowc : c < 9 := by
    by_contra! h'
    have ha := Nat.pow_le_pow_right (by decide : 0 < 7) h'
    have one : 1 ≤ 3^a * 5^b := Nat.succ_le_of_lt (by positivity)
    have hb := Nat.mul_le_mul_left (7^c) one
    norm_num at ha
    grind [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  exact table' ⟨a,lowa⟩ ⟨b,lowb⟩ ⟨c,lowc⟩ h key

lemma from_large_smooth_exclusion
    (exclude : ∀ a b c : ℕ, 10^7 ≤ 3^a * 5^b * 7^c →
      digitProd (3^a * 5^b * 7^c) ∉ states) :
    ∀ n : ℕ, IsTerm n ↔ n ∈ answers := by
  apply from_preimage_closure
  intro m hm
  have odd := odd_of_next _ hm
  obtain ⟨a,b,c,h⟩ := smooth_prod (Nat.digits 10 m)
    (fun d hd => Nat.digits_lt_base (by decide : 1 < 10) hd) odd
  change digitProd m = _ at h
  rw [h] at hm ⊢
  by_cases low : 3^a * 5^b * 7^c < 10^7
  · exact low_smooth _ _ _ low hm
  · exact False.elim (exclude _ _ _ (by omega) hm)

lemma catalogue_conclusion
    (exclude : ∀ a b c : ℕ, 10^7 ≤ 3^a * 5^b * 7^c →
      digitProd (3^a * 5^b * 7^c) ∉ states) :
    {n : ℕ | IsTerm n} = ({5,35,57,355,359,557,579,3335,3357,5579,5777,33557,35559,333555,357799,
      557779,3335779,3355777,33333577} : Set ℕ) := by
  ext n
  simp [from_large_smooth_exclusion exclude, answers]

end OMA.S_oeis_a371561

namespace OMA.S_oeis_a371561

/- The non-one digit multisets of a predecessor, written in the order 9, 3, 5, 7. -/
def digitShapes : List (List ℕ) :=
  [[5], [3,5], [5,7], [3,5,5], [3,3,3,5], [9,3,5], [5,5,7],
   [3,3,5,7], [9,5,7], [3,3,5,5,7], [9,5,5,7], [5,7,7,7],
   [3,3,3,5,5,5], [9,3,5,5,5], [3,3,3,3,3,5,7,7],
   [9,3,3,3,5,7,7], [9,9,3,5,7,7], [3,3,5,5,7,7,7], [9,5,5,7,7,7]]

def shapeWords : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, t, _ => if t = 1 then [[]] else []
  | k+1, t, lo => (if t = 1 then [[]] else []) ++
      [9,3,5,7].flatMap fun d =>
        if lo ≤ d%9 ∧ d ∣ t then (shapeWords k (t / d) (d%9)).map (d :: ·) else []

lemma shapeWords_complete (k t lo : ℕ) (xs : List ℕ) (len : xs.length ≤ k)
    (digits : ∀ d ∈ xs, d ∈ [9,3,5,7])
    (bounds : ∀ d ∈ xs, lo ≤ d%9)
    (sort : xs.Pairwise (fun a b => a%9 ≤ b%9)) (pr : xs.prod = t) :
    xs ∈ shapeWords k t lo := by
  induction k generalizing xs lo t with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp_all [shapeWords]
  | succ k ih =>
    cases xs with
    | nil => simp_all [shapeWords]
    | cons d xs =>
      have hd := digits d (by simp)
      have hp : 0 < d := by simp at hd; omega
      have heq : t = d * xs.prod := by simpa using pr.symm
      have hcond : lo ≤ d%9 ∧ d ∣ t := ⟨bounds _ (by simp), ⟨_,heq⟩⟩
      obtain ⟨hh,ht⟩ := List.pairwise_cons.mp sort
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨d, hd, ?_⟩
      rw [if_pos hcond]
      apply List.mem_map.mpr
      exact ⟨xs, ih _ _ _ (by simpa using len)
        (fun q hq => digits q (by simp [hq])) hh ht (by simp [heq, Nat.mul_div_cancel_left _ hp]), rfl⟩

lemma shapeWords_table :
    states.all (fun t => (shapeWords 16 t 0).all (fun w => digitShapes.contains w)) = true := by
  decide +kernel

lemma sparse_size (ds : List ℕ) (hb : ∀ d ∈ ds, 2 ≤ d) : 2^ds.length ≤ ds.prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ']
    exact Nat.mul_le_mul (hb d (by simp)) (ih fun x hx => hb x (by simp [hx]))

def exceptPairs (ds : List ℕ) (k : ℕ) : List (ℕ × ℕ) :=
  (ds.zipIdx k).filter (fun p => p.1 != 1)

def repDigits : ℕ → ℕ
  | 0 => 0
  | i+1 => 1 + 10*repDigits i

lemma repDigits_formula (i : ℕ) : 10^i = 9*repDigits i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ,ih,repDigits]; ring

def diffPlace (p : ℕ × ℕ) : ℕ := (p.1-1)*10^p.2

lemma exceptPairs_value (ds : List ℕ) (k : ℕ) (hp : ∀ d ∈ ds, 0 < d) :
    Nat.ofDigits 10 ds * 10^k =
      repDigits ds.length * 10^k + ((exceptPairs ds k).map diffPlace).sum := by
  induction ds generalizing k with
  | nil => simp [Nat.ofDigits,repDigits,exceptPairs]
  | cons d ds ih =>
    have ht := ih (k+1) (fun q hq => hp q (by simp [hq]))
    rw [pow_succ] at ht
    have hd := hp d (by simp)
    by_cases h : d = 1
    · subst d
      simp [Nat.ofDigits, List.length_cons, repDigits, exceptPairs] at ht ⊢
      nlinarith
    · simp [Nat.ofDigits, List.length_cons, repDigits, exceptPairs, diffPlace, h] at ht ⊢
      have ht' := congrArg (· * 10^k) (show d = (d-1)+1 by omega)
      nlinarith

lemma exceptPairs_prod (ds : List ℕ) (k : ℕ) :
    ((exceptPairs ds k).map Prod.fst).prod = ds.prod := by
  induction ds generalizing k with
  | nil => simp [exceptPairs]
  | cons d ds ih =>
    have hh := ih (k+1)
    by_cases h : d = 1 <;> simp_all [exceptPairs]

lemma sparseAllowed (n : ℕ) (key : digitProd n ∈ states) :
    ∀ d ∈ Nat.digits 10 n, d ∈ [1,3,5,7,9] := by
  have oddStates : states.all (fun t => decide (t % 2 = 1)) = true := by decide
  have oddProd := of_decide_eq_true ((List.all_eq_true.mp oddStates) _ key)
  intro d hd
  have div := List.dvd_prod hd
  obtain ⟨r,hr⟩ := div
  change (Nat.digits 10 n).prod % 2 = 1 at oddProd
  rw [hr, Nat.mul_mod] at oddProd
  have hb := Nat.digits_lt_base (by decide : 1 < 10) hd
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have hodd : d % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with he | he
    · simp [he] at oddProd
    · exact he
  omega

lemma sparse_represent (n : ℕ) (key : digitProd n ∈ states) (score : ℕ → ℕ) :
    ∃ xs : List (ℕ × ℕ), (xs.map Prod.fst) ∈ digitShapes ∧ (xs.map Prod.snd).Nodup ∧
      xs.Pairwise (fun p q => p.1 = q.1 → score p.2 ≤ score q.2) ∧
      (∀ p ∈ xs, p.2 < (Nat.digits 10 n).length) ∧
      (∀ d i, (d,i) ∈ xs ↔ (Nat.digits 10 n)[i]? = some d ∧ d ≠ 1) ∧
      n = (10^(Nat.digits 10 n).length-1)/9 + (xs.map (fun p => (p.1-1)*10^p.2)).sum := by
  let ds := Nat.digits 10 n
  let es := exceptPairs ds 0
  let leq (p q : ℕ × ℕ) := decide (p.1%9 < q.1%9 ∨ (p.1%9 = q.1%9 ∧ score p.2 ≤ score q.2))
  let xs := es.mergeSort leq
  have perm : xs.Perm es := List.mergeSort_perm _ _
  have sorted : xs.Pairwise (fun p q => leq p q = true) := by
    apply List.pairwise_mergeSort
    · intro a b c; simp [leq]; omega
    · intro a b; simp [leq]; omega
  have sort' : (xs.map Prod.fst).Pairwise (fun a b : ℕ => a%9 ≤ b%9) := by
    apply List.pairwise_map.mpr
    apply sorted.imp
    intro x y h; simp [leq] at h; omega
  have mem (d i : ℕ) : (d,i) ∈ xs ↔ ds[i]? = some d ∧ d ≠ 1 := by
    rw [perm.mem_iff]
    simp [es,exceptPairs,List.mk_mem_zipIdx_iff_getElem?]
  have oddD := sparseAllowed n key
  have small (d) (hd : d ∈ xs.map Prod.fst) : d ∈ [9,3,5,7] := by
    obtain ⟨⟨_,i⟩,hz,rfl⟩ := List.mem_map.mp hd
    obtain ⟨hy,hn⟩ := (mem _ _).mp hz
    specialize oddD _ (List.mem_of_getElem? hy)
    simp_all
    omega
  have prodEq : (xs.map Prod.fst).prod = digitProd n :=
    (perm.map Prod.fst).prod_eq.trans (exceptPairs_prod ds 0)
  have upperTable : states.all (fun t => decide (t < 2^17)) = true := by decide
  have hu := of_decide_eq_true ((List.all_eq_true.mp upperTable) _ key)
  have bound := sparse_size (xs.map Prod.fst) (fun d hd => by have := small d hd; simp at this; omega)
  have len : (xs.map Prod.fst).length ≤ 16 := by
    by_contra! hh
    have hb := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    rw [prodEq] at bound
    omega
  have included := shapeWords_complete 16 _ 0 (xs.map Prod.fst) len small (by simp) sort' prodEq
  refine ⟨xs,List.contains_iff_mem.mp ((List.all_eq_true.mp ((List.all_eq_true.mp shapeWords_table) _ key)) _ included),
    ?_, ?_, ?_, mem, ?_⟩
  · apply (perm.map Prod.snd).nodup_iff.mpr
    apply List.Nodup.sublist (List.filter_sublist.map Prod.snd)
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  · apply sorted.imp
    intro x y h eq
    simp [leq,eq] at h
    exact h
  · intro p hp
    obtain ⟨hi,_⟩ := (mem p.1 p.2).mp hp
    exact (List.getElem?_eq_some_iff.mp hi).1
  · have hval := exceptPairs_value ds 0 (fun q hq => by
      have := oddD q hq
      simp at this
      omega)
    rw [show Nat.ofDigits 10 ds = n from Nat.ofDigits_digits 10 n] at hval
    have eq := (perm.map diffPlace).sum_eq
    have hu' := repDigits_formula ds.length
    change n = (10^ds.length-1)/9 + (xs.map diffPlace).sum
    simp only [pow_zero,mul_one] at hval
    rw [hu', eq]
    simpa [es] using hval

/- The successive odd low digits forced by divisibility by powers of 5, least significant first. -/
def forcedDigits : List ℕ := [5,7,3,9,5]

def oddWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => [1,3,5,7,9].flatMap fun d => (oddWords k).map (d::·)

lemma oddWords_complete (w : List ℕ) (hw : ∀ d ∈ w, d ∈ [1,3,5,7,9]) :
    w ∈ oddWords w.length := by
  induction w with
  | nil => simp [oddWords]
  | cons d w ih =>
    apply List.mem_flatMap.mpr
    exact ⟨d,hw d (by simp),List.mem_map.mpr ⟨w,ih (fun q hq => hw q (by simp [hq])),rfl⟩⟩

set_option maxHeartbeats 4000000 in
lemma oddWords_table :
    (oddWords 5).all (fun w => (List.range 6).all (fun k =>
      decide (5^k ∣ Nat.ofDigits 10 w ↔ w.take k = forcedDigits.take k))) = true := by
  decide +kernel

lemma suffix_facts (a b c : ℕ) (low : 10^7 ≤ 3^a*5^b*7^c)
    (key : digitProd (3^a*5^b*7^c) ∈ states) :
    b ≤ 4 ∧ (∀ i < b, (Nat.digits 10 (3^a*5^b*7^c))[i]? = forcedDigits[i]?) ∧
      (Nat.digits 10 (3^a*5^b*7^c))[b]? ≠ forcedDigits[b]? := by
  let n := 3^a*5^b*7^c
  let ds := Nat.digits 10 n
  let w := ds.take 5
  have hl : 7 < ds.length := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr low
  have hlen : w.length = 5 := by simp [w, Nat.min_eq_left (by omega : 5 ≤ ds.length)]
  have ow := oddWords_complete w (fun d hd => sparseAllowed n key d (List.mem_of_mem_take hd))
  rw [hlen] at ow
  have flags := List.all_eq_true.mp ((List.all_eq_true.mp oddWords_table) _ ow)
  have equiv (k : ℕ) (hk : k ≤ 5) : 5^k ∣ n ↔ w.take k = forcedDigits.take k := by
    have rel := of_decide_eq_true (flags _ (List.mem_range.mpr (by omega : k < 6)))
    have dv : 5^k ∣ 10^5 := (pow_dvd_pow 5 hk).trans (by decide : (5:ℕ)^5 ∣ 10^5)
    rw [← Nat.dvd_mod_iff (m := n) dv, Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide : 2 ≤ 10)]
    exact rel
  have nval : n = 5^b * (3^a*7^c) := by dsimp [n]; ring
  have dv : 5^b ∣ n := ⟨_,nval⟩
  have sized : b ≤ 4 := by
    by_contra! big
    have eq := (equiv 5 (by decide)).mp ((pow_dvd_pow 5 big).trans dv)
    have eq' : w = forcedDigits := by
      simpa [List.take_of_length_le (le_of_eq hlen), forcedDigits] using eq
    have prodDiv : forcedDigits.prod ∣ digitProd n := by
      rw [← eq']
      exact ⟨(ds.drop 5).prod, (List.prod_take_mul_prod_drop ds 5).symm⟩
    have table : states.all (fun t => decide (¬forcedDigits.prod ∣ t)) = true := by decide
    exact (of_decide_eq_true ((List.all_eq_true.mp table) _ key)) prodDiv
  have exactB : ¬5^(b+1) ∣ n := by
    rw [pow_succ,nval,Nat.mul_dvd_mul_iff_left (by positivity : 0 < 5^b)]
    intro h
    rcases Nat.prime_five.dvd_mul.mp h with h|h
    · exact (by decide : ¬(5:ℕ) ∣ 3) (Nat.prime_five.dvd_of_dvd_pow h)
    · exact (by decide : ¬(5:ℕ) ∣ 7) (Nat.prime_five.dvd_of_dvd_pow h)
  have same := (equiv b (by omega)).mp dv
  refine ⟨sized,?_,?_⟩
  · intro i hi
    have e := congrArg (fun l : List ℕ => l[i]?) same
    simpa only [w, List.getElem?_take_of_lt hi, List.getElem?_take_of_lt (by omega : i < 5)] using e
  · intro e
    apply exactB
    apply (equiv (b+1) (by omega)).mpr
    have hw : b < w.length := by omega
    have hf : b < forcedDigits.length := by change b < 5; omega
    rw [List.take_succ_eq_append_getElem hw, List.take_succ_eq_append_getElem hf,same]
    have eq : w[b]? = forcedDigits[b]? := by
      simpa only [w,List.getElem?_take_of_lt (by omega : b < 5)] using e
    simp only [List.getElem?_eq_getElem hw,List.getElem?_eq_getElem hf,Option.some.injEq] at eq
    rw [eq]

def tailShape (b : ℕ) (ds : List ℕ) := (forcedDigits.take b).foldl List.erase ds

def fixedValue (b : ℕ) := ((forcedDigits.take b).zipIdx.map diffPlace).sum

set_option maxHeartbeats 4000000 in
lemma tailShape_table :
    digitShapes.all (fun ds => (List.range 5).all (fun b => ds.sublists.all (fun w =>
      decide ((w ++ forcedDigits.take b).Perm ds → w = tailShape b ds)))) = true := by
  decide +kernel

lemma initialShape (a b c : ℕ) (low : 10^7 ≤ 3^a*5^b*7^c)
    (key : digitProd (3^a*5^b*7^c) ∈ states) (score : ℕ → ℕ) :
    ∃ ds ∈ digitShapes, ∃ ys : List (ℕ × ℕ),
      b ≤ 4 ∧ (tailShape b ds).length + b = ds.length ∧ ys.map Prod.fst = tailShape b ds ∧
      (ys.map Prod.snd).Nodup ∧ ys.Pairwise (fun p q => p.1 = q.1 → score p.2 ≤ score q.2) ∧
      (∀ p ∈ ys, b ≤ p.2 ∧ p.2 < (Nat.digits 10 (3^a*5^b*7^c)).length ∧
        (p.2 = b → some p.1 ≠ forcedDigits[b]?)) ∧
      3^a*5^b*7^c = (10^(Nat.digits 10 (3^a*5^b*7^c)).length-1)/9 + fixedValue b +
        (ys.map diffPlace).sum := by
  let n := 3^a*5^b*7^c
  obtain ⟨xs, shape, nd, sorted, len, corr, total⟩ := sparse_represent n key score
  obtain ⟨hb, fixedLow, nextLow⟩ := suffix_facts a b c low key
  let test (p : ℕ × ℕ) := decide (b ≤ p.2)
  let ys := xs.filter test
  let zs := xs.filter (fun p => !test p)
  let small := (forcedDigits.take b).zipIdx
  have split : (ys++zs).Perm xs := List.filter_append_perm test xs
  have hb' : b ≤ forcedDigits.length := by change b ≤ 5; omega
  have hlen : (forcedDigits.take b).length = b := by simp [Nat.min_eq_left hb']
  have same : zs.Perm small := by
    apply (List.perm_ext_iff_of_nodup _ _).mpr
    · intro p
      rcases p with ⟨d,i⟩
      simp only [zs,List.mem_filter,test, Bool.not_eq_true', decide_eq_false_iff_not,
        Nat.not_le,small,List.mk_mem_zipIdx_iff_getElem?]
      constructor
      · rintro ⟨mem,lt⟩
        rw [List.getElem?_take_of_lt lt, ← fixedLow i lt]
        exact ((corr d i).mp mem).1
      · intro h
        have hi := (List.getElem?_eq_some_iff.mp h).1
        rw [hlen] at hi
        have e : forcedDigits[i]? = some d := by rwa [List.getElem?_take_of_lt hi] at h
        have ne : d ≠ 1 := by
          have := List.mem_of_getElem? e
          simp [forcedDigits] at this
          omega
        exact ⟨(corr d i).mpr ⟨(fixedLow i hi).trans e,ne⟩, hi⟩
    · exact (List.Nodup.of_map Prod.snd nd).sublist List.filter_sublist
    · apply List.Nodup.of_map Prod.snd
      rw [List.zipIdx_map_snd]
      exact List.nodup_range' _
  have fsts := (same.map Prod.fst)
  rw [show small.map Prod.fst = forcedDigits.take b from List.zipIdx_map_fst ..] at fsts
  have pr : (ys.map Prod.fst ++ forcedDigits.take b).Perm (xs.map Prod.fst) := by
    have ps := split.map Prod.fst
    rw [List.map_append] at ps
    exact (fsts.symm.append_left _).trans ps
  have sub : (ys.map Prod.fst).Sublist (xs.map Prod.fst) := List.filter_sublist.map Prod.fst
  have valid := List.all_eq_true.mp ((List.all_eq_true.mp ((List.all_eq_true.mp tailShape_table) _ shape))
    b (List.mem_range.mpr (by omega)))
  have word := of_decide_eq_true (valid _ (List.mem_sublists.mpr sub)) pr
  refine ⟨_,shape,ys,hb,?_,word,nd.sublist (List.filter_sublist.map Prod.snd),
    sorted.sublist List.filter_sublist,?_,?_⟩
  · have eq := pr.length_eq
    rwa [List.length_append,word,hlen] at eq
  · intro p hp
    obtain ⟨m,t⟩ := List.mem_filter.mp hp
    refine ⟨of_decide_eq_true t,len _ m,?_⟩
    intro e h
    apply nextLow
    have z := ((corr _ _).mp m).1
    rw [e] at z
    exact z.trans h
  · have modSum := (split.map diffPlace).sum_eq
    rw [List.map_append,List.sum_append,(same.map diffPlace).sum_eq] at modSum
    change n = (10^(Nat.digits 10 n).length-1)/9 + fixedValue b + (ys.map diffPlace).sum
    calc
      n = (10^(Nat.digits 10 n).length-1)/9 + (xs.map diffPlace).sum := total
      _ = _ := by
        rw [←modSum]
        change _ + ((ys.map diffPlace).sum + fixedValue b) = _
        ac_rfl

end OMA.S_oeis_a371561

namespace OMA.S_oeis_a371561.Sieve

structure Stage where
  k : ℕ
  t : ℕ

/- A high representative records an entire arithmetic progression. Low positions are exact. -/
def Stage.cut (s : Stage) (i : ℕ) := if i < s.k then i else s.k + (i-s.k)%s.t

def Stage.modulus (s : Stage) := 10^s.k * ((10^s.t-1)/9)

lemma cut_le (s : Stage) (i : ℕ) : s.cut i ≤ i := by
  unfold Stage.cut
  split_ifs with h
  · rfl
  · have := Nat.mod_le (i-s.k) s.t
    omega

lemma cut_lt (s : Stage) (ht : 0 < s.t) (i : ℕ) : s.cut i < s.k + s.t := by
  unfold Stage.cut
  have := Nat.mod_lt (i-s.k) ht
  split <;> omega

lemma cut_mod (s : Stage) (i : ℕ) : s.cut i ≡ i [MOD s.t] := by
  unfold Stage.cut
  split_ifs with h
  · rfl
  · have he := (Nat.mod_modEq (i-s.k) s.t).add_left s.k
    rwa [Nat.add_sub_of_le (by omega : s.k ≤ i)] at he

lemma cut_exact (s : Stage) (i : ℕ) (h : s.cut i < s.k) : s.cut i = i := by
  unfold Stage.cut at *
  split at h <;> simp_all

lemma cut_congr {s : Stage} {i j : ℕ} (hi : s.k ≤ i) (hj : s.k ≤ j)
    (h : i ≡ j [MOD s.t]) : s.cut i = s.cut j := by
  have h' := Nat.ModEq.sub_right hi hj h
  simp only [Stage.cut, if_neg (by omega : ¬i<s.k), if_neg (by omega : ¬j<s.k)]
  exact congrArg (s.k+·) h'

lemma cut_cut {s u : Stage} (hk : s.k ≤ u.k) (ht : s.t ∣ u.t) (i : ℕ) :
    s.cut (u.cut i) = s.cut i := by
  by_cases hu : u.cut i < u.k
  · rw [cut_exact _ _ hu]
  · apply cut_congr (by omega) (by have := cut_le u i; omega)
    exact (cut_mod u i).of_dvd ht

def Stage.choices (old cur : Stage) (v : ℕ) : List ℕ :=
  if v < old.k then [v]
  else List.range' v (((cur.k+cur.t-1-v)/old.t)+1) old.t

/- Refining a period and a threshold enumerates a representative for every actual exponent. -/
lemma cut_mem_choices {old cur : Stage} (hk : old.k ≤ cur.k) (ht : old.t ∣ cur.t)
    (ho : 0 < old.t) (hc : 0 < cur.t) (i : ℕ) :
    cur.cut i ∈ old.choices cur (old.cut i) := by
  have he := cut_cut hk ht i
  let j := cur.cut i
  have hj : old.cut j = old.cut i := he
  rw [← hj]
  change j ∈ old.choices cur (old.cut j)
  unfold Stage.choices
  split_ifs with hv
  · simp [cut_exact old j hv]
  · have le := cut_le old j
    have hd := ((cut_mod old j).dvd' : old.t ∣ j - old.cut j)
    obtain ⟨m, hm⟩ := hd
    have hlt : j < cur.k+cur.t := cut_lt cur hc i
    apply List.mem_range'.mpr
    refine ⟨m, ?_, ?_⟩
    · apply Nat.lt_succ_of_le
      apply (Nat.le_div_iff_mul_le ho).mpr
      rw [Nat.mul_comm, ← hm]
      omega
    · rw [← hm]
      omega

lemma nine_rep (i : ℕ) : 9 * ((10^i-1)/9) = 10^i-1 := by
  apply Nat.mul_div_cancel'
  simpa using Nat.sub_one_dvd_pow_sub_one (x := 10) i

lemma dec_power (s : Stage) (i : ℕ) :
    10^(s.cut i) ≡ 10^i [MOD 9*s.modulus] := by
  by_cases hi : i < s.k
  · rw [Stage.cut, if_pos hi]
  · let j := (i-s.k)%s.t
    let v := (i-s.k)/s.t
    have decomp : i = s.k + j + s.t*v := by
      have := Nat.mod_add_div (i-s.k) s.t
      dsimp [j,v]
      omega
    have hf : (10^s.t-1) ∣ (10^s.t)^v-1 := by
      simpa using Nat.sub_one_dvd_pow_sub_one (x := 10^s.t) v
    have he : 1 ≡ (10^s.t)^v [MOD 10^s.t-1] :=
      (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by positivity))).mpr hf
    have hh := he.mul_left' (10^s.k)
    have hh' := hh.mul_right (10^j)
    have hmod : 9*s.modulus = 10^s.k * (10^s.t-1) := by
      unfold Stage.modulus
      rw [← Nat.mul_assoc, Nat.mul_comm 9, Nat.mul_assoc, nine_rep]
    rw [hmod]
    have hb : s.cut i = s.k+j := by simp [Stage.cut, hi, j]
    rw [hb, decomp, pow_add, pow_add, pow_mul]
    simpa only [pow_add, mul_one, Nat.mul_right_comm, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh'

def atom (d i : ℕ) := if d=0 then (10^i-1)/9 else (d-1)*10^i

lemma atom_cut (s : Stage) (d i : ℕ) : atom d (s.cut i) ≡ atom d i [MOD s.modulus] := by
  have he := dec_power s i
  unfold atom
  split_ifs
  · apply Nat.ModEq.mul_left_cancel' (by decide : 9 ≠ 0)
    rw [nine_rep, nine_rep]
    exact Nat.ModEq.sub_right (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide)) he
  · exact (he.of_dvd (dvd_mul_left _ _)).mul_left _
end OMA.S_oeis_a371561.Sieve

namespace OMA.S_oeis_a371561.Sieve

def scale : List Stage → ℕ
  | [] => 1
  | s :: ss => (s.k+s.t) * scale ss

/- This mixed-radix rank orders equal digits once, by their entire sequence of representatives. -/
def score : List Stage → ℕ → ℕ
  | [], _ => 0
  | s :: ss, i => s.cut i * scale ss + score ss i

def Steps (old : Stage) : List Stage → Prop
  | [] => True
  | s::ss => old.k ≤ s.k ∧ old.t ∣ s.t ∧ 0 < s.t ∧ Steps s ss

lemma score_lt {ss old} (h : Steps old ss) (i : ℕ) : score ss i < scale ss := by
  induction ss generalizing old with
  | nil => exact Nat.zero_lt_one
  | cons s ss ih =>
    obtain ⟨_,_,ht,hh⟩ := h
    have h1 := ih hh
    have h2 := Nat.mul_le_mul_right (scale ss) (cut_lt s ht i)
    simp only [scale,score]
    rw [Nat.succ_mul] at h2
    omega

lemma score_head {old s ss i j} (h : Steps old (s::ss))
    (he : score (s::ss) i ≤ score (s::ss) j) : s.cut i ≤ s.cut j := by
  have hj := score_lt h.2.2.2 j
  by_contra! bad
  have hmul := Nat.mul_le_mul_right (scale ss) bad
  rw [Nat.succ_mul] at hmul
  simp only [score] at he
  omega

lemma score_tail {s ss i j} (e : s.cut i = s.cut j)
    (h : score (s::ss) i ≤ score (s::ss) j) : score ss i ≤ score ss j := by
  simpa only [score,e,Nat.add_le_add_iff_left] using h

structure Axis where
  digit : ℕ
  pos : ℕ
  tied : Bool

def Matches (old : Stage) (ss : List Stage) :
    ℕ → List Axis → List (ℕ × ℕ) → Prop
  | _, [], [] => True
  | prev, z::zs, p::ps =>
    z.digit = p.1 ∧ z.pos = old.cut p.2 ∧
    (z.tied = true → score ss prev ≤ score ss p.2) ∧ Matches old ss p.2 zs ps
  | _, _, _ => False

def shift (s : Stage) : ℕ → List Axis → List (ℕ × ℕ) → List Axis
  | prev, z::zs, p::ps =>
    ⟨z.digit, s.cut p.2, z.tied && (s.cut prev == s.cut p.2)⟩ :: shift s p.2 zs ps
  | _, _, _ => []

lemma shift_matches {old s ss prev zs ps} (h : Matches old (s::ss) prev zs ps) :
    Matches s ss prev (shift s prev zs ps) ps := by
  induction zs generalizing prev ps with
  | nil => cases ps <;> exact h
  | cons z zs ih =>
    cases ps with
    | nil => exact False.elim h
    | cons p ps =>
      obtain ⟨hd,_,ht,hr⟩ := h
      refine ⟨hd,rfl,?_,ih hr⟩
      intro hj
      simp only [Bool.and_eq_true,beq_iff_eq] at hj
      exact score_tail hj.2 (ht hj.1)

def pathValue (xs : List (ℕ × ℕ)) : ℕ := (xs.map (fun p => atom p.1 p.2)).sum

def legal (b f k d j : ℕ) (taken : List ℕ) : Bool :=
  if d = 0 then decide (k ≤ j)
  else decide (b ≤ j ∧ (j = b → d ≠ f)) && (k ≤ j || !taken.contains j)

def occupied (k d j : ℕ) (taken : List ℕ) :=
  if d ≠ 0 ∧ j < k then j::taken else taken

/- Try every refined length and digit position. Exact low positions cannot coincide. High positions may. -/
def pickAxes (old cur : Stage) (b f : ℕ) (done_ : List Axis → ℕ → Bool) :
    List Axis → ℕ → List ℕ → ℕ → List Axis → Bool
  | [], _, _, total, rev => done_ rev.reverse total
  | z::zs, prev, used, total, rev =>
    (old.choices cur z.pos).any fun j =>
      (!z.tied || prev ≤ j) && legal b f cur.k z.digit j used &&
        pickAxes old cur b f done_ zs j (occupied cur.k z.digit j used)
          (total+atom z.digit j) (⟨z.digit,j,z.tied && (prev == j)⟩::rev)

def Valids (b f : ℕ) (s : Stage) (used : List ℕ) : List (ℕ×ℕ) → Prop
  | [] => True
  | p::ps =>
    (if p.1=0 then s.k ≤ p.2
     else b ≤ p.2 ∧ (p.2 = b → p.1 ≠ f) ∧ p.2 ∉ used) ∧
    Valids b f s (if p.1=0 then used else p.2::used) ps

lemma legal_cut {s : Stage} {b f d i : ℕ} {used zs : List ℕ}
    (hb : b < s.k) (hs : ∀ x ∈ used, x ∈ zs)
    (h : if d=0 then s.k ≤ i else b ≤ i ∧ (i=b → d≠f) ∧ i ∉ zs) :
    legal b f s.k d (s.cut i) used = true := by
  by_cases hd : d=0
  · simp only [hd] at h
    simp [legal,hd,Stage.cut,not_lt.mpr h]
  · rw [if_neg hd] at h
    by_cases hl : s.cut i < s.k
    · have e := cut_exact s i hl
      have hu : i ∉ used := fun hm => h.2.2 (hs _ hm)
      rw [legal, if_neg hd, e, decide_eq_true ⟨h.1,h.2.1⟩]
      simp [hu]
    · have h1 : b ≤ s.cut i := by omega
      have h2 : s.cut i ≠ b := by omega
      simp [legal,hd,h1,h2,not_lt.mp hl]

lemma occupied_subset {s : Stage} {d i : ℕ} {used zs : List ℕ}
    (hs : ∀ x ∈ used, x ∈ zs) :
    ∀ x ∈ occupied s.k d (s.cut i) used, x ∈ (if d=0 then zs else i::zs) := by
  intro x hx
  unfold occupied at hx
  split_ifs at hx with ht
  · simp only [if_neg ht.1, List.mem_cons] at *
    rcases hx with e|h
    · exact Or.inl (e.trans (cut_exact _ _ ht.2))
    · exact Or.inr (hs x h)
  · split_ifs
    · exact hs x hx
    · exact List.mem_cons_of_mem i (hs x hx)

lemma pick_covers {old cur ss b f} {done_ : List Axis → ℕ → Bool} {prev zs ps used mem total rev}
    (steps : Steps old (cur::ss)) (ot : 0 < old.t) (hb : b < cur.k)
    (hm : Matches old (cur::ss) prev zs ps) (hv : Valids b f cur mem ps)
    (hu : ∀ x ∈ used, x ∈ mem)
    (leaf : done_ (rev.reverse ++ shift cur prev zs ps)
      (total + pathValue (ps.map (fun p => (p.1,cur.cut p.2)))) = true) :
    pickAxes old cur b f done_ zs (cur.cut prev) used total rev = true := by
  induction zs generalizing prev ps used mem total rev with
  | nil =>
    cases ps with
    | nil => simpa [pickAxes,shift,pathValue] using leaf
    | cons => exact False.elim hm
  | cons z zs ih =>
    cases ps with
    | nil => exact False.elim hm
    | cons p ps =>
      obtain ⟨hd,hvpos,ht,hr⟩ := hm
      obtain ⟨hv1,hv2⟩ := hv
      simp only [pickAxes, List.any_eq_true]
      refine ⟨cur.cut p.2, hvpos ▸ cut_mem_choices steps.1 steps.2.1 ot steps.2.2.1 _, ?_⟩
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · cases hh : z.tied
        · simp
        · simp [score_head steps (ht hh)]
      · rw [hd]
        exact legal_cut hb hu hv1
      · apply ih hr hv2
        · rw [hd]
          exact occupied_subset hu
        · simpa only [shift, List.reverse_cons, List.append_assoc, List.cons_append,
              List.nil_append, pathValue, List.map_cons, List.sum_cons, Nat.add_assoc, hd] using leaf

end OMA.S_oeis_a371561.Sieve

namespace OMA.S_oeis_a371561.Sieve

def firstAxes : ℕ → List ℕ → List Axis
  | _, [] => []
  | prev, d::ds => ⟨d,0,prev==d⟩::firstAxes d ds

lemma first_matches {ss : List Stage} (prev : ℕ×ℕ) (ps : List (ℕ×ℕ))
    (h : (prev::ps).Pairwise (fun p q => p.1=q.1 → score ss p.2 ≤ score ss q.2)) :
    Matches ⟨0,1⟩ ss prev.2 (firstAxes prev.1 (ps.map Prod.fst)) ps := by
  induction ps generalizing prev with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨hp,ht⟩ := List.pairwise_cons.mp h
    refine ⟨rfl,?_,?_,ih p ht⟩
    · simp [Stage.cut, Nat.mod_one]
    · intro he
      exact hp p (by simp) (beq_iff_eq.mp he)

lemma path_mod (s : Stage) (xs : List (ℕ×ℕ)) :
    pathValue (xs.map (fun p => (p.1,s.cut p.2))) ≡ pathValue xs [MOD s.modulus] := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    exact (atom_cut s _ _).add ih

/- Only branches meeting the necessary arithmetic tests proceed to the next stage. -/
def search (test : Stage → ℕ → Bool) (b f fixed : ℕ) :
    List Stage → Stage → List Axis → Bool
  | [], _, _ => true
  | cur::ss, old, axes =>
    pickAxes old cur b f (fun next r => test cur r && search test b f fixed ss cur next)
      axes (cur.cut 0) [] fixed []

lemma search_covers {test : Stage → ℕ → Bool} {b f fixed old} {ss : List Stage}
    {axes : List Axis} {xs : List (ℕ×ℕ)}
    (steps : Steps old ss) (ot : 0 < old.t)
    (hb : ∀ s ∈ ss, b < s.k) (hm : Matches old ss 0 axes xs)
    (hv : ∀ s ∈ ss, Valids b f s [] xs)
    (ht : ∀ s ∈ ss, ∀ r, fixed+pathValue xs ≡ r [MOD s.modulus] → test s r = true) :
    search test b f fixed ss old axes = true := by
  induction ss generalizing old axes with
  | nil => rfl
  | cons s ss ih =>
    unfold search
    apply pick_covers steps ot (hb _ (by simp)) hm (hv _ (by simp)) (by simp)
    simp only [List.reverse_nil, List.nil_append, Bool.and_eq_true]
    exact ⟨ht _ (by simp) _ ((path_mod s xs).symm.add_left _),
      ih steps.2.2.2 steps.2.2.1 (fun t h => hb t (by simp [h])) (shift_matches hm)
        (fun t h => hv t (by simp [h])) (fun t h => ht t (by simp [h]))⟩

end OMA.S_oeis_a371561.Sieve

namespace OMA.S_oeis_a371561.Sieve

def forbiddenDigit (b : ℕ) := forcedDigits[b]?.getD 0

lemma tail_digits_nonzero :
    digitShapes.all (fun ds => (List.range 5).all (fun b =>
      decide (0 ∉ tailShape b ds))) = true := by decide

lemma valids_sparse (b f : ℕ) (s : Stage) (ys : List (ℕ×ℕ)) (used : List ℕ)
    (bounds : ∀ p ∈ ys, p.1 ≠ 0 ∧ b ≤ p.2 ∧ (p.2 = b → p.1 ≠ f))
    (nd : (ys.map Prod.snd).Nodup) (away : ∀ p ∈ ys, p.2 ∉ used) :
    Valids b f s used ys := by
  induction ys generalizing used with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨hn, hb, hf⟩ := bounds p (by simp)
    simp only [Valids,if_neg hn]
    obtain ⟨notin,nd'⟩ := List.nodup_cons.mp nd
    refine ⟨⟨hb, hf, away p (by simp)⟩, ih (p.2::used) (fun q hq => bounds q (by simp [hq])) nd' ?_⟩
    intro q hq mem
    rcases List.mem_cons.mp mem with he|he
    · exact notin (he ▸ List.mem_map_of_mem (f := Prod.snd) hq)
    · exact away q (by simp [hq]) he

lemma score_zero (ss : List Stage) : score ss 0 = 0 := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have zero : s.cut 0 = 0 := Nat.eq_zero_of_le_zero (cut_le s 0)
    simp [score,zero,ih]

lemma exclude_of_search (stages : ℕ → List Stage) (test : ℕ → List ℕ → Stage → ℕ → Bool)
    (chain : ∀ b ≤ 4, Steps ⟨0,1⟩ (stages b))
    (limits : ∀ b ≤ 4, ∀ s ∈ stages b, b < s.k ∧ s.k ≤ 8)
    (sound : ∀ a b c : ℕ, 10^7 ≤ 3^a*5^b*7^c → ∀ ds ∈ digitShapes,
      b ≤ 4 → (tailShape b ds).length+b=ds.length → ∀ s ∈ stages b, ∀ r,
        3^a*5^b*7^c ≡ r [MOD s.modulus] → test b ds s r = true)
    (closed : ∀ b ≤ 4, ∀ ds ∈ digitShapes, (tailShape b ds).length+b=ds.length →
      search (test b ds) b (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩
        (firstAxes 1 (0 :: tailShape b ds)) = false) :
    ∀ a b c : ℕ, 10^7 ≤ 3^a*5^b*7^c → digitProd (3^a*5^b*7^c) ∉ states := by
  intro a b c low key
  let n := 3^a*5^b*7^c
  let h := (Nat.digits 10 n).length
  let ss := stages b
  obtain ⟨ds, hds, ys, hb,hlen,heq,hnd,hsort,hy,htotal⟩ := initialShape a b c low key (score ss)
  have h8 : 8 ≤ h := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr low
  have hnon := of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp tail_digits_nonzero)
    ds hds)) b (List.mem_range.mpr (by omega)))
  have nz (p : ℕ × ℕ) (hp : p ∈ ys) : p.1 ≠ 0 := by
    intro e
    have hm : p.1 ∈ ys.map Prod.fst := List.mem_map_of_mem hp
    rw [e,heq] at hm
    exact hnon hm
  have fb : b < forcedDigits.length := by change b < 5; omega
  have fval : forcedDigits[b]? = some (forbiddenDigit b) := by
    simp [forbiddenDigit,List.getElem?_eq_getElem fb]
  let ps := (0,h)::ys
  let axes := firstAxes 1 (0::tailShape b ds)
  have hm : Matches ⟨0,1⟩ ss 0 axes ps := by
    rw [show axes = firstAxes 1 (ps.map Prod.fst) by simp [axes,ps,heq]]
    apply first_matches (prev := (1,0))
    simp only [ps,List.pairwise_cons]
    refine ⟨?_,?_,hsort⟩
    · intro p _ _; simp [score_zero]
    · intro p hp e; exact False.elim (nz p hp e.symm)
  have hv (s : Stage) (hs : s ∈ ss) : Valids b (forbiddenDigit b) s [] ps := by
    have hk := (limits b hb s hs).2
    have hlim : s.k ≤ h := by omega
    change (if (0:ℕ)=0 then s.k ≤ h else _) ∧ Valids b (forbiddenDigit b) s _ ys
    simp only [if_true]
    refine ⟨hlim,valids_sparse _ _ _ ys [] ?_ hnd (by simp)⟩
    intro p hp
    obtain ⟨lo,_,hf⟩ := hy p hp
    refine ⟨nz p hp,lo,?_⟩
    intro eq he
    exact hf eq (by rw [he,fval])
  have path : pathValue ys = (ys.map diffPlace).sum := by
    unfold pathValue
    congr 1
    apply List.map_congr_left
    intro p hp
    simp [atom,nz p hp,diffPlace]
  have dec : fixedValue b + pathValue ps = n := by
    change n = (10^h-1)/9 + fixedValue b + (ys.map diffPlace).sum at htotal
    change fixedValue b + (atom 0 h + pathValue ys) = n
    rw [path, htotal]
    simp [atom]
    omega
  have hc := search_covers (test := test b ds) (b := b) (fixed := fixedValue b)
    (chain b hb) (by decide) (fun s hs => (limits _ hb s hs).1) hm hv
    (fun s hs r hr => sound a b c low ds hds hb hlen s hs r (by change n ≡ r [MOD s.modulus]; rw [← dec]; exact hr))
  have neg := closed b hb ds hds hlen
  rw [neg] at hc
  contradiction

end OMA.S_oeis_a371561.Sieve

namespace FiveFilter

def rangeAnd (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && rangeAnd f n

lemma rangeAnd_implies {f : ℕ → Bool} {n i : ℕ} (hf : rangeAnd f n = true) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hf
    apply Nat.lt_succ_iff_lt_or_eq.mp at hi
    rcases hi with hi | rfl
    · exact ih h₂ hi
    · exact h₁

lemma quotient_residue {d x r m P : ℕ} (hd : d ≠ 0) (hm : d*m ∣ P)
    (hr : d*x ≡ r [MOD P]) : x ≡ r/d [MOD m] := by
  have h := hr.of_dvd hm
  have hdvd : d ∣ r := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (h.of_dvd (dvd_mul_right d m)).symm.trans (dvd_mul_right d x).modEq_zero_nat
  apply Nat.ModEq.mul_left_cancel' hd
  simpa [Nat.mul_div_cancel' hdvd] using h

/- The packed integer stores one entry for each residue. On a reachable residue the entry is one plus a linear form in the exponents, reduced modulo l. -/
structure LinearRow where
  m : ℕ
  l : ℕ
  u : ℕ
  v : ℕ
  width : ℕ
  encoding : ℕ

def LinearRow.read (s : LinearRow) (x : ℕ) : ℕ :=
  (s.encoding >>> (s.width*(x%s.m))) % (2^s.width)

def LinearRow.code (s : LinearRow) (a c : ℕ) : ℕ := 1 + ((s.u*a+s.v*c)%s.l)

def LinearRow.valid (s : LinearRow) (growP growQ : Bool) : Bool :=
  0 < s.m && s.read 1 == 1 &&
  rangeAnd (fun i =>
    let z := s.read i
    z == 0 || ((!growP || s.read (3*i) == 1+((z-1)+s.u)%s.l) &&
               (!growQ || s.read (7*i) == 1+((z-1)+s.v)%s.l))) s.m

lemma LinearRow.sound {s : LinearRow} {growP growQ : Bool}
    (h : s.valid growP growQ = true) (a c : ℕ)
    (ha₀ : growP = true ∨ a = 0) (hc₀ : growQ = true ∨ c = 0) :
    s.read (3^a*7^c) = s.code a c := by
  obtain ⟨⟨hm, hb⟩, hc⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
  simp only [decide_eq_true_eq, beq_iff_eq] at hm hb
  have step {a c n : ℕ} (hn : s.read n = s.code a c) :
      (growP = true → s.read (3*n) = s.code (a+1) c) ∧
      (growQ = true → s.read (7*n) = s.code a (c+1)) := by
    have h' := rangeAnd_implies hc (Nat.mod_lt n hm)
    have hk : s.read (n%s.m) = s.code a c := by simpa [LinearRow.read] using hn
    dsimp only at h'
    rw [hk] at h'
    have hz : s.code a c ≠ 0 := by simp [LinearRow.code]
    simp only [beq_eq_false_iff_ne.mpr hz, Bool.false_or, Bool.and_eq_true] at h'
    cases growP <;> cases growQ <;>
      simp [LinearRow.read, LinearRow.code, Nat.mul_mod_mod, Nat.mul_add,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] at h' ⊢ <;> exact h'
  induction a with
  | zero =>
    induction c with
    | zero => simpa [LinearRow.code] using hb
    | succ c ih =>
      simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        (step (ih (hc₀.imp_right (by omega)))).2 (hc₀.resolve_right (by omega))
  | succ a ih =>
    simpa [pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (step (ih (ha₀.imp_right (by omega)))).1 (ha₀.resolve_right (by omega))

lemma LinearRow.representative {s : LinearRow} {a c d r P : ℕ} {growP growQ : Bool}
    (hd : d ≠ 0) (hm : d*s.m ∣ P) (hr : d*(3^a*7^c) ≡ r [MOD P])
    (h : s.valid growP growQ = true) (ha : growP = true ∨ a = 0)
    (hc : growQ = true ∨ c = 0) : s.read (r/d) = s.code a c := by
  apply Eq.trans _ (s.sound h a c ha hc)
  have hx := quotient_residue hd hm hr
  exact congrArg (fun i => (s.encoding >>> (s.width*i)) % (2^s.width)) hx.symm

/- Each relation annihilates the contributions of both free exponents in its mode. -/
structure LinearTest where
  l : ℕ
  terms : List (ℕ × LinearRow)

def linearSum (f : ℕ × LinearRow → ℕ) : List (ℕ × LinearRow) → ℕ
  | [] => 0
  | t :: ts => t.1 * f t + linearSum f ts

def LinearTest.check (t : LinearTest) (x : ℕ) : Bool :=
  t.terms.all (fun z => 0 < z.2.read x) &&
    (linearSum (fun z => z.2.read x - 1) t.terms)%t.l == 0

def LinearTest.valid (t : LinearTest) (P d : ℕ) (growP growQ : Bool) : Bool :=
  (!growP || (linearSum (fun z => z.2.u) t.terms)%t.l == 0) &&
  (!growQ || (linearSum (fun z => z.2.v) t.terms)%t.l == 0) &&
  t.terms.all (fun z => z.2.l == t.l && P%(d*z.2.m) == 0 && z.2.valid growP growQ)

lemma linearSum_mod {x a c l : ℕ} {ts : List (ℕ × LinearRow)}
    (hs : ∀ z ∈ ts, z.2.l = l ∧ z.2.read x = z.2.code a c) :
    linearSum (fun z => z.2.read x - 1) ts ≡
      (linearSum (fun z => z.2.u) ts)*a + (linearSum (fun z => z.2.v) ts)*c [MOD l] := by
  induction ts with
  | nil => simp [linearSum, Nat.ModEq]
  | cons u us ih =>
    obtain ⟨hl, hu⟩ := hs u (by simp)
    have h' := ih (fun z hz => hs z (by simp [hz]))
    have huv : u.2.read x - 1 ≡ u.2.u*a+u.2.v*c [MOD l] := by
      simp [hu, LinearRow.code, hl, Nat.mod_modEq]
    simpa [linearSum, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_left_comm, Nat.add_comm,
      Nat.add_assoc] using (huv.mul_left u.1).add h'

lemma LinearTest.sound {t : LinearTest} {P d r a c : ℕ} {growP growQ : Bool}
    (hd : d ≠ 0) (hr : d*(3^a*7^c) ≡ r [MOD P]) (h : t.valid P d growP growQ = true)
    (ha : growP = true ∨ a = 0) (hc : growQ = true ∨ c = 0) :
    t.check (r/d) = true := by
  obtain ⟨⟨h₃, h₇⟩, hs⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  have hk (z) (hz : z ∈ t.terms) : z.2.l = t.l ∧ z.2.read (r/d) = z.2.code a c := by
    obtain ⟨⟨hl, hm⟩, hv⟩ := hs z hz
    exact ⟨hl, LinearRow.representative hd (Nat.dvd_of_mod_eq_zero hm) hr hv ha hc⟩
  have hP : (linearSum (fun z => z.2.u) t.terms)*a ≡ 0 [MOD t.l] := by
    rcases ha with ha|rfl
    · simp only [ha, Bool.not_true, Bool.false_or, beq_iff_eq] at h₃
      simpa using (show linearSum (fun z => z.2.u) t.terms ≡ 0 [MOD t.l] by simpa [Nat.ModEq] using h₃).mul_right a
    · simp [Nat.ModEq]
  have hQ : (linearSum (fun z => z.2.v) t.terms)*c ≡ 0 [MOD t.l] := by
    rcases hc with hc|rfl
    · simp only [hc, Bool.not_true, Bool.false_or, beq_iff_eq] at h₇
      simpa using (show linearSum (fun z => z.2.v) t.terms ≡ 0 [MOD t.l] by simpa [Nat.ModEq] using h₇).mul_right c
    · simp [Nat.ModEq]
  have hsum := (linearSum_mod hk).trans (hP.add hQ)
  simp only [LinearTest.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [(hk z hz).2]
    simp [LinearRow.code]
  · simpa [Nat.ModEq] using hsum

/- Nonzero residues modulo 3 or 7 can force the corresponding exponent to vanish. -/
structure StageFilter where
  use3 : Bool
  use7 : Bool
  general : List LinearTest
  no3 : List LinearTest
  no7 : List LinearTest

def StageFilter.valid (f : StageFilter) (P d : ℕ) : Bool :=
  P%(d*5) == 0 && (!f.use3 || P%(d*3) == 0) && (!f.use7 || P%(d*7) == 0) &&
  f.general.all (fun t => t.valid P d true true) &&
  f.no3.all (fun t => t.valid P d false true) &&
  f.no7.all (fun t => t.valid P d true false)

def StageFilter.check (f : StageFilter) (d r : ℕ) : Bool :=
  let x := r/d
  r%d == 0 && x%5 != 0 &&
  (if f.use3 && x%3 != 0 then
    if f.use7 && x%7 != 0 then false else f.no3.all (fun t => t.check x)
  else
    if f.use7 && x%7 != 0 then f.no7.all (fun t => t.check x)
    else f.general.all (fun t => t.check x))

lemma StageFilter.sound {f : StageFilter} {P d r a c : ℕ} (hd : 0 < d) (hd' : d < 10000000)
    (hlarge : 10000000 ≤ d*(3^a*7^c)) (hr : d*(3^a*7^c) ≡ r [MOD P])
    (hf : f.valid P d = true) : f.check d r = true := by
  simp only [StageFilter.valid, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨h5, h3⟩, h7⟩, hg⟩, hn3⟩, hn7⟩ := hf
  have H5 := Nat.dvd_of_mod_eq_zero h5
  have hdvd : d ∣ r := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (hr.of_dvd ((dvd_mul_right d 5).trans H5)).symm.trans (dvd_mul_right _ _).modEq_zero_nat
  have hx5 : r/d%5 ≠ 0 := by
    intro he
    have he' : 5 ∣ 3^a*7^c := Nat.dvd_of_mod_eq_zero (Eq.trans (quotient_residue hd.ne' H5 hr) he)
    rcases Nat.prime_five.dvd_mul.mp he' with h|h
    · exact (by decide : ¬ 5 ∣ 3) (Nat.prime_five.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 5 ∣ 7) (Nat.prime_five.dvd_of_dvd_pow h)
  have azero (h : f.use3 = true ∧ r/d%3 ≠ 0) : a = 0 := by
    by_contra! hn
    have H := quotient_residue hd.ne' (Nat.dvd_of_mod_eq_zero (h3.resolve_left (by simp [h.1]))) hr
    apply h.2
    rw [← H]
    exact Nat.mod_eq_zero_of_dvd ((dvd_pow_self 3 hn).trans (dvd_mul_right _ _))
  have czero (h : f.use7 = true ∧ r/d%7 ≠ 0) : c = 0 := by
    by_contra! hn
    have H := quotient_residue hd.ne' (Nat.dvd_of_mod_eq_zero (h7.resolve_left (by simp [h.1]))) hr
    apply h.2
    rw [← H]
    exact Nat.mod_eq_zero_of_dvd ((dvd_pow_self 7 hn).trans (dvd_mul_left _ _))
  simp only [StageFilter.check, Nat.mod_eq_zero_of_dvd hdvd, beq_self_eq_true, hx5, bne_iff_ne,
    ne_eq, not_false_eq_true, Bool.true_and, Bool.and_eq_true, true_and]
  split
  · rename_i hA
    have ha : a = 0 := azero (by simpa using hA)
    split
    · rename_i hC
      have hc : c = 0 := czero (by simpa using hC)
      simp [ha, hc] at hlarge
      omega
    · apply List.all_eq_true.mpr
      exact fun t ht => LinearTest.sound hd.ne' hr (hn3 t ht) (Or.inr ha) (Or.inl rfl)
  · split
    · rename_i hC
      have hc : c = 0 := czero (by simpa using hC)
      apply List.all_eq_true.mpr
      exact fun t ht => LinearTest.sound hd.ne' hr (hn7 t ht) (Or.inl rfl) (Or.inr hc)
    · apply List.all_eq_true.mpr
      exact fun t ht => LinearTest.sound hd.ne' hr (hg t ht) (Or.inl rfl) (Or.inl rfl)

end FiveFilter

namespace FiveFilter

/- Character tables and weighted relations for the finite certificate. Their validity is checked below. -/
def table4p2s : LinearRow := ⟨4, 64, 32, 32, 7, 0x4200080⟩
def table5p2 : LinearRow := ⟨5, 64, 48, 16, 7, 0x216244080⟩
def table8p2 : LinearRow := ⟨8, 64, 32, 0, 7, 0x2010804200080⟩
def table11p2 : LinearRow := ⟨11, 64, 0, 32, 7, 0x840a142840810284080⟩
def table11p5 : LinearRow := ⟨11, 125, 75, 50, 7, 0x4d4c67972b39868080⟩
def table13p2 : LinearRow := ⟨13, 64, 0, 48, 7, 0x2162840b162448a10244080⟩
def table13p3 : LinearRow := ⟨13, 81, 27, 54, 7, 0x13871b816edc0b73870080⟩
def table16p2 : LinearRow := ⟨16, 64, 48, 32, 7, 0x201880220108042008806200080⟩
def table17p2 : LinearRow := ⟨17, 64, 4, 44, 7, 0x2132948b53a344a95af4ab10ae4080⟩
def table25p5 : LinearRow := ⟨25, 125, 50, 0, 7, 0x134cd9809806665006b2e534032cc03300336668080⟩
def table32p2 : LinearRow := ⟨32, 64, 24, 16, 7, 0x200c801200880620148072010804201c80520188022004803200080⟩
def table37p2 : LinearRow := ⟨37, 64, 32, 0, 7, 0x21620409122848a1420509162c50916245881224588142040b102c58a14244080⟩
def table37p3 : LinearRow := ⟨37, 81, 72, 45, 7, 0x115249ae02b8e406e705136e952c093260254adc98a38de01c5c057139228080⟩
def table73p2 : LinearRow := ⟨73, 64, 48, 8, 7, 0x2142450a922a508152648b95265089024549932448b172c54b932e508912c40a122a548132e4c8922648b162e5c8962854817224cb1722508112c44816204080⟩
def table73p3 : LinearRow := ⟨73, 81, 54, 54, 7, 0x192de00a5cddb9c02292ae5d0171c272649c0228e134a052c96e4d2c0270050a804e02526de4a5029499c1404e49924ce2e80b97251404e376eb85406f24080⟩
def table97p2 : LinearRow := ⟨97, 64, 12, 62, 7, 0x214ab54a3627d6b94e35a9346bd8937a0d5ab22edca52e153bb66f5a992e840970e7d78b5ea4abb7e25e9d527cdb5123d58f7e9dba102ddc953a4cd874adc29936c458b46759911e0d9955a1cc8d7e441891a14080⟩
def table97p3 : LinearRow := ⟨97, 81, 27, 27, 7, 0x13871b9c6e700b76edc09c6edce3702040b702dce376e0409c0271b8102dce1c38dce1c0270e010205bb7020409c3804e1c6e70e1c6e040b73804e0102ddb9c6e05b810205b9c6edce016eddb8138dce373870080⟩
def table101p2 : LinearRow := ⟨101, 64, 16, 16, 7, 0x2162c40a102c488162c488102c5081228408102050a12244891028588122c50a162448b122048812205881624509142c50b142c48b1624408122c509102858b162c408142850a102c508122850b122450b122840a12244080⟩
def table101p5 : LinearRow := ⟨101, 125, 95, 45, 7, 0x10d805f9cab8842030b551676ca9a8fa83108ee37f4ac91c51c0b8d243ea661fdecc5e52b5a63d7aa7a5bf3e6df452f5eccac5728b67bcfcc527d21a5d828b8495ba6f711c806d51cd15b6ce8ea84061105d97c8bc018080⟩
def table125p5 : LinearRow := ⟨125, 125, 35, 50, 7, 0x10c9058052cc84700197477000af4996c056167d98099a9ebd01d0d29f202895c1a8060b79480049bdc65006a8d6de0210184b801ff3e4f805d080c201beb5134032b8de90010cb6f000d580ad101e549ae801ebdd5300333e2eb00b733a1500e23ae0c0239066a400b4818080⟩
def table137p2 : LinearRow := ⟨137, 64, 8, 16, 7, 0x2162a40b972c48b112c44a902050910244cb90224c9172e48b922a58b9422489142c549912a488932e548142644b912250991285091720408112e589132a50a1426588102a5c8152a4ca9720508932e54b112a5c8922058b15204c9112c4cb132658b95284cb9628588142844a922a48b12264ca11244080⟩
def table256p2 : LinearRow := ⟨256, 64, 35, 10, 7, 0x20120004005800e00b0060012803a00c005c0078006015007800480720060034009807e01f0010016802a020000c00b80760090028008806201a006400d806e013004001a801a014003c00f806601d005800c805200e0014011805e007007001e800a008006c0138056011000801080420020044015804e01b0020002807a01c001c0178046005003801480320160074019803e00f0050006806a010004c01b80360190068018802200a002401d802e003008000a805a004007c01f802600d001801c801201e0054001801e017003000e804a018002c0038016001004800080⟩
def table353p2 : LinearRow := ⟨353, 64, 2, 6, 7, 0x21528d88b569dca526659835e340a95ab4da942b5db5169db992a6c49b6245ab76a151bd62b548f6a541ad7aac9a75e0dfaf425ceb946ac8ad468dcaf32fde897edde9f1a1d5a90ae5c936a6d8932e25e9d3a5c5816a7429b661cd935e9dba916e438d6e5d4873ebd29102fd59f66d4caf6a855b3564409f6e3d0970eec28322bc39b7e0c2ad4e14a9d1ea59b362fc68502140a536c5ebf46edc99360cf9d22ec2a14a852ad3e4499312bdeb54a1c6a5467dda71ec51a5369db815e5dfa1622c98b02547b92a4df8b3e858851efd3896e5d6a732ac4970e3d9bb4e4dda57a550ab6ef5e9d52dd9917655999329448b4eb5f9d2e7d49d3ee4799060c6b1160ccbd6e0479f463c3b316746a36a557891a44e834a54b956245da976d5c970eaca9b1a044bb1a344a15a3d19372cc2990e2d5910624080⟩
def table353p11 : LinearRow := ⟨353, 121, 11, 0, 7, 0x1de3320c0206c9702e37cede5e75918b778c5b0f217868b21718e21c39c300d9456723802e11227192c811991c0c2f0ecb818040ce5a5dc5970061ce03937e49c88bb89dbecad5a8b7e45a88ba22f396c3b2e2722df38081b25d69702e063871927645b380e4df677ef870d12219656c39d656addeb5c0186b77efb233222b2321ce2fbc66f5b0e1e4c85e74344b514e2ee3222b30d10c2e5c60c2e5c6228765164705e7225a8a1ce2f9324386b778cde5e743196516419677ef5b0c0b85bbd6adb33a1adb231122870f7efb3bf2019cb724ec8e1c0c7004bad2f640819dbd14e71661ad9c5d11744b726f44b56d9df39c17453b26fc80674302e2cb82eb67010231c59865c638c8300d9c8e11227005c64b28ac81193a1c37030be4450cbe486b466f5a32cce2fbe76f7004bd9020466419bc080⟩
def table449p2 : LinearRow := ⟨449, 64, 1, 44, 7, 0x213e88e814034da37ea4f141608cbc4249e8e4e34e21249048a80e0baa74b4fa42055d97185128316c0d393ef48074424393104df1b6c3cab45045c0e56b8e8a44887152689ca52ae851c242d19d03004b95cc8c3f6eacea7762072e0ac90380e942a622b431622a1e313261a011a5c995649933e1e11b2f18d94b15870daa10e903e407063e26608a64021bb946e898a703c407345082a12350943689fad7c703846e1161060ccb317ad5aab527cd924ad9cb70c3c61a58181af60d0f246c2c2af46101a3480c7a5565823e28407a34c31d2c5e98b992c1593b7e245952a748b6264180c485d227787869f04eda015aa453068e93a85e61533340cc97510033170ccf2c7900f4034a053b78308892cb079648bcf060c49ab36eb509470e489c10c5b261ac43250a9cc40249472e506c3bd165cfb82438ca94085e8356c9e2a34d429904cdaae040953d1c2d7186220a355e59d9e66a19a752093b03afccba20ad18568b1b9b6ac023f1a68537308152908c80bc5a1d71d6404e3944ada3e127c1bb5b010bd04fc080⟩
def table625p5 : LinearRow := ⟨625, 125, 107, 110, 7, 0x105b0180dbbc25a019b70fe0002b1b6b005dcee778021238a600c43546402e505be802dbd1f400758b860007c8f6920391a4e28052652c380aa399a7005eeaaa201757f7b00365ddef80905349101f5d9fc6038d8c30803d400c900ef0a53700fb98a3601468168804ea66d980999843500eeb1d1e01a55509405031d2f00573a924016d78db003e6adb9002a6f19780f11701d002248c2a0357525ec0400301e004067239008f94cb20314486180797c5d0800854994005bc0586025a2706003f7feba00161ce4401154e3d20065a47340739e92a0038e9a65006a6a1ce004bd6d040027906b803df081301d9aebac014964c3404aa224c80ea7afe101196799e029b04b1c038b8ad8001d96cee01afefdd603759ca380305771c008e95853013fcac8c030df3dd401913465001a98b29015b5b5ec00990f87805782f010082d9e89019d0cd34032b47470054493f9809a8ed0c01a71a98a0221c0e2c074f4fdf8030e114b010c2f82c00a132a100212efbc800d0e26201666724601ce4328003c8006000f64baea00546491000ee08be002f8cdd500c9b757c01606afb6012529cac05ee8628004aa2ab4003ced67601a88cd30033374e700442f428006c5737c01bca85dc0120681e808586c71018cfbbfa008e9292005feeb9b00d9eebae014555d2e013b31d5400796ca900149cd720127b113e03070c4e80688f79680f4b685c00caa066201371904006f739ee80596d88501c07eecc02d04dfb4003d808080⟩
def table641p2 : LinearRow := ⟨641, 64, 1, 6, 7, 0x12e096a7301c1837a157213aa0cba3260988364020d6e119a87cd978620b57b55c894903c198a94c78d0d46ec6ba34ac4997cfca3a182428738b13110654297163820b7005f854c39a2038a43937e9de3768f9828461dc9622e51ae20a980a02d8f9e5ed8a232b0150920451333ec8d873add91e04a9e0b4ed0c9f5694d8e5a390bd4824d3c42707352eeca963665e2c48605016c6990f7e4cec05288aa27aec91b1af850a289430b7c21ca23ac07ad58b93b61e49c9c080931680b033c4060b9a18c9a8f68a02a5183153d72115822c0e0253e193334ee1c0f1279a94108589c3aed9aa1a804206850c2380c49284245e9314e17ab6ae00bf76598b348a41954895b8826c1d0c3e5d82024b9bba640921216bd6b122b15ab58458ad5e2c92404c9d375c490302e7c63a604c4374a90a8352919b12cedf8170d55af70289bd2285412630119828d100840355337674e314220a353c247b8709d9a60c7d2c0065812b08e5eaa183128550d07b56430d173081e065900b260410e39243db275cb168f607513910f85864a5050a7c34d9276f511544a601d26fc7b234d808a309163c326cb15765da8e3885e1a1291ea11cb471b4aacf99689c5bc5408f326e7439b647d9a222404aa80551946cbcf1f6c0453054417237244b390e8d4307cd1bbc4efc98752710341c982bf02e05841c2cb852a0c8a658703851231d147ef8c895669d0d768c69a3c994b10c7882944b9aaf5a4032f6cf943308dc684206c4133065d1950750ae0af41830e613ad045c080⟩
def table9901p2 : LinearRow := ⟨9901, 64, 0, 48, 7, 0x2162840a162448a162840914285091624409162448a1428589162c58a142440b1424488142040a142450816245881628409142040a1024409162c58914204881028589142050a12245891224488162058b142458b122840914284091228409162c4891424589122048a162048a14284881424408102840a142c589122450912204881620409142c58a1220588162850a142840814245081424508122840b122840b10245891428409102450a162c48b14205881624489142c508162048a1420408102050a142c58b142440b1424508122850816284081220509162058916245081228589142c488122048a1624488162858a102c40a1424509142c588142c50a122050a122040b122448a142858a10204081624509122440a12204091624588162058b162c488122458b142c5891220589142458a1220508162c48810285081624488102c48a1428408142c58a16244891420488142058916204091020509102858a122c408122840b142450b142058910245891224409122450b1624588122c4881220488122058a16205881020408102458b142048b102458a14285881224508162858a122040b162048a1228508122858b142840a12284091420409142c5891228509162040a14245891028508122050b122850a162040b142c509122c40a162040b162c489102c4891628589142458a142c58a102440a12245881020589162c50a1228589162050b122c48b102c50a142c5081620589162040b1628489122c48a122440a142458b142850b142048816205081220488142840b1424408122040a122040810204081028508122850b142840b102c58a102c40b1424509122c40b142c58b1428409162050a122058a122440a10285091220489162858a122c408142050b1220488102850816245891624488122058b10244081620409142c508142058a122c50a122c588122440a142040b122048914204881220588142048816284091620509102848b1220508162848a102c58b142858b102858b1220408142848814244091428509142448b142450b14285881020408142840b122450910285081224508122050912285081228408162840b122c40b122c48912244891228488142440a102c58b1228509102c4881424409162058b162c409122850b14245881228409162440816285091228488102c40a122450a1620509162458a122050b1624408102c588162c488162c50b162c488142058a1220489142c589102c408142c50b162c58814244091224488162c5891424409142c489162c58b12285091224588102c50a162058a162040b1220488102058a102c58a142c50a102048916244091228488102040a102450b1420488102850b142c40a162c40b142058a142c40b1628589102840b1620489142048a162450b1424408122848b12204091428408102458a162450b162c408142440b122458b102850810245091024488102c58a162c5891028589122c40b12204081420408122c48a1020409162c50b1424509102c509162c5091420488162858a14244091028589162458a102458a1224509122c408122458b1228509122850a122c589162848910205881420488122c50b122c48916205081228488122848912204891224488162c58a122850b1620588102458b162048910204881028408162048910284891024589142c58a142c508102448a102c58a102c409102458a1628489142040a1224588162050b1224409162850b142048b162c48a162c58914285081220508142c408162c40a1624508102048a1228588122458a102050a1220509122048a162458b122c408142040a142040b142850b122850a122c40b10244891424488122440a122448b142858b102858b122458a122440a162c50810245891620508102040b1228508142c48916285891224488102850a122c509142058a1224508122450a122c409122858a122c50912284091620488142840a122c589142048b162850b1024509122058b1224408162850a1624488102040b102c588162040b10204881624409102c50b122c48a1224588162c50a122c58b14244891424589162058b1428589142c50b102c5881428588102c589162840b122848a122048912285881620489102c508142458a142448b162858b122850a1428589122050a122058b1424509162c588122c50a162c48a122c40b162c48a102c508102848b1020509102850b142450b142050814205091624508122458a142448a1628488102840a102c508162c58a1420488102450a122058b142c488142840812204091024408102848a142c509162c588102c58a142040a1224508162c48b142440814204881220409162c588142c508162050b122448810284881620509142c58a1620409122c589142c409142440a162050a1220588102440814284891228488102c408122040b10285081228409102058a102840a1028508122058b122c40a1628508122c509142c58a1024409142c488102c48b122458a1028589102c40b102840b122c589142048914245081424508122440b102440a142c58b142048b142c58a102c509142840a1028408102450b16245881424509142840a12244881024588162840912204091620409122848b102450a1224508122448b1228408162448a102440b162058a1024588162848b122c50b142c40b142048914285081628508122c489122048816204891420588102058a122850812204881624589102458a102448b1620409102048b102058b1224408162c58a102c4891020409162840a14204881620488102c40a122450a142458b122c50b16204081420588102058b142848b122050b1624509102850a122448b142458a162048a1224489142c40a1628408142c5881028408102c489122c588142448910245081420408102848916205881228488142858a142048a14205081220489102040b162840a102440b142448b16204081420509102448a102050a1224489122c588122848812245091020508162848a122448a142840b102058b102458b142c588142c48a102858b142c408102458a1420588122c50a1228408162c4081620589142c48a142848b162040a142c409142c409162448a142c40a162c50b1424589142c509102c488122c50a1428409102c50b162c589142850a1628588162050a1020408142440a1620508142448a122440b122c58a1220509122450a102458b102850a102c50a14204081224589122050a16205081228508162c50b1424509122c50a14285081420508122040a102c40b1620508162058a1020409122c40b122048b142440b102c408122c50b142c489122450a1224489162c48b122440b122850a142448a162050b14204891424408142858b102840b162458b102c589122048a1424509162448a102c40b162c48b10204881428489142040a162440a16285081420589122c489162050b142c40a122440a122458a102c50a142c48a1420409162c58b102058b122c50a102440b102450b16244091028409142058a162058a122850b1224589122c58a1024488122040a102848b1620408142858912244891220508162850b162c408122450b142440a16204891228589162850912285881424509122c50a1620409142040a1020509102448b1224588122048a162c58b1228489102058b162058b1028508162c588162c50b102448a102048a1428508142c58b142850b1224508142848b162450a142050b102c58a1624409102448b162840a102050a142840b162850b142c488162840b1028589122048b1424409142440a1224589122c4891220489102050a162858b122858b102450b1428409162440a142450a142450b122448b1624588162850b1020589142c589122840a1620509142458b1224509142458b162050a102c48b14205081628409162c5081020589142850b16284881428409122c5081220588162848b16205081024408142c58b1228508102c40b162c58b1028488142c58b142450812284081024508142c48812244091620589162840b142450a122048a122c48a102048b1020408122c4081228489102c489122050b122c40b1424488142c4891020589102850a1028509162c508142440b122840a102858a162850b102840b102c5891424508142858a1428409142c40b122040b102c589162c40a1428588102458a102c48a102c408122c5891628408122048b1024409142c408162448a10285091624509162050a122c50b142c509162840a122040b122450a142c489102c5891228588142840b1624589142c50a102840a162040910205091620588162858a16204091420509122c58a162450b1224408102058a1428589142040a102c40b1228509102458a162c40a102050a162850810204881028409102050916244891020589122448b162050a102048b12245891428489162058b102858a1424588102858a122458a1224589122c58b1420408142c58812205081428408162058a1420508162440b1620509122048b16204891628488102c588122040a102440b162858b122450a122c48814285891628509122440a102858b10245091224589162c48b122450b122448a1428488142048b122048b162050a162458a102858b1428409102c4091224489102040a16285881224489162c509142058812284091024509102858a1428489122c58912245091224508122c48b1424408102040b1228589102858a122c40a122858a102c509142450b122848a162c50a122840a122c58b14205881024408162840a122848a1424508102c408142c58a10204881428588142048b1620409122c58b162450b122c409122048b142c48a1224589162850814205091620509122c48a10244881220509122448a102048a16245881220508162c48a142448b122040916284891620488162c48b162858a1228509122440a102c509102c48816204081620588122050a1024589142c58b102c40a1628488142448b142458b102c508122c488102050b102450a1428408162048a162040814284891024488102448a162c48a102450a102c409142058b122450b142058b142058a1228589142058b122850b142048b10244891428488162858a102c40b102858a122850a102058b102c409162448810285891424589162848b162448a1620488122448b1420588102440b14284091228589142c58a14205881628488162050a142c509122c489142440a122440b162048a142450b122c48914204081224489142c508162c50b1028488142858a162850b142858b1224508142050a102050916204891224408142c508162048a142848b102840a122040a162848b142440b122840a1624509102c50b10205891020588102c4891028589122c50a1424588162058912244091624588122850b10205081428508122850a12204081220508142458912204081220488122840916285091628588122c50b122850b122840b14204091428488142c408162848b1428508102040b122c48b142448a122c50a102c489122c40a102850b142848b122440b102c408162c489102c509142c489122448914244091628488162058912205091228409122850a122c4891024488162c509142c58a1624589142c408102050a1020588102c40b122c4891224589122840b1224489122440b102858a162050b102450912205881020409142c588142448a1628588162850b142050810245881420409162c409122c50a162450b1420509142c58b102c48b1624409162c48a122c58a102440a12244891624489122048a102850a1428509102840b122058b142450914244891428588122c588122848b12204891628509142040a12204091228509162850a122458b16284091624588122050a162058b1228589122050b1228509142448b122c48a1028408162448916244881428489102058a142c50a102c40b122848a122c58b122458814244891428508162c48a122c589162450a142050b142c50b1028409122850a162450b12245081428589142c48a1228589122840a162050b162850a142c50b162858b1624489102448812204081024488142440a102c589102c40b12205891020508162c4881624408102c58a1028488122048814204081624589122c40b1224508102058b1620509162c489122c40b102c48a12284081220409142858b102050b162458b162450a102840b122c48b1620588102c488142c589102c4891424408142c509162458a1024489162c4081024588102c58a142c40a1420588102458b142c48b102c509122c509102058b16205881620489142c48a10285881020408102840b142c58b162458b162c40a1628409122c40b122458a162448b1228489122058814204881624408122c58a122458a1420509162850814204881024509102440b1620509122058a1428509142c58816284881424409102848a162c58b162c48a102c589162c58b122c48a12285091428408142850a122058916244091220588122450b162858b122c408102c58a102c588142c589142450b102458a162058b162c58b1220588122858b122450a122848a162c48b1020488102840a122c58b1228408122c40b162048b122c48a1428508102048b102450a122050b102058a142048a102c488102c488122c5091024588102458a102c50b142c50a142c5891620508142c50a142c408102c50810205081428488102c509162458a162c58914245091620408122c589102858b1228509142858914284881228588162440a102c48a162048b102440a142c40a102848b102040b1424508122050a162c58b142458814284081420508162c48910204881024409102050b10284881224508122058b162c50a142058b122c488162040b142448a162c40a162058b122c5881220408142450b102450914204091220589102c58a102048a1628509142048b162c50b142440b162448b10245891620589102850b162458a12284891428408102c409102848a1228409102450b102058b162848b1420488102c4891420589102c40914204891420488162c489142058a1228408162840b122440b162850b162858b102050a142440b142450a10204081628488142850b122c5081228489162048b162050b102440a122848912205891628408142c509142450a142450b1228588122840a162c588102c409102448b122450b142458b102458a142c48b162040b1224508142c509162440b142840b162c588142c50b162840b122c588142458814205081024589162c40b122048b142c58a122c4881624489122c58a142448b1420509102050b1428409122050a1228508162040b102c40a102450a16285091420489122c40a102c408122440b102c48816205881228409102c40a122c4091028589102c48a142850a162048b122c508162c588162c589122c58b10204091028588162858a102c5091420588122458b162c509102440a142858b162c58a122858a102048910284091624408142448b142c48b142050b102040b162c488162c48b1224589162c5881628489102840a162c5881024589102050b122c408162c489102448a162840a142c509122850b102458b142448b142c588142448a16245081420409142450a1020508142c509122050a1420489122c589162c409162c409102850916204091028489142458b1020589162c48b1428408142448b162c589142858b1624588142858a102850b14285081024408142840a12244091628588102c48a122840a14205891020409142850a162c4881624409122c588142058a142440910245091424588142858a142440a10284081220589162448a1020509102c589122858b1220408162c48a142c40a10245881220488122c40814245881624588102840b162450a122058a162848b142c50a1024589122c50a122840b12284091628509102040a1224589122848a142c48a122058a102040910205081620589122848a10284881024409102840a102c48a1620508122458810284081028589142858b122050b162048a122c488142c58b122858b102c50a122c50a142848b142840b122c40b142c408162048a1024589142458a162c50b1220508162850a102c5081620489122050b1028489122448a1228508102c489122050a1628508142448b1024509142c508122c58a102050b102448810205891428508122458a1024508142048b122840814244891620588162c4891620588142440a102c589122058914284881024509162448b162c4881620408162040a162458a10204881628489102c4891024408142858b142c58b122c589162c40a162058a162048b142c589102848a102450b1220488102448a1020408142840a102448b162858a162440912284881420408162448b1020508162c48810204891220508102040b142840b16284881224509122450810284891424489142858b102c489122440b142c509162c48b1628588142840a142058a1424408122c5881620509102c5881024589102c58b142440a1620488162c50a12244881024508142c58b162c589102050a142448b102840a142c50b1628409122c589162c488102c4091424409142058a102858a1624488162848a1628408122c4891428489122458a142040b12204081228409162c40a162c40a1220488142458b122c5891420508102440a162440a142058b102050b142848b122448a122840b1624588162040b142c5891228489162448a1028489102050a162058b1420488142440b1620408102c48a162c48b122458b162c408162c58b1220488122c50a122848a162048b142c48a122c58a14284091424508142448a122840a142c50814205081020408122c58816204881224508102c5081424408142c589162c50a1420408122840810284891628408162c588142c409122c48a162c40b1620508142440a162050a14284081424509102440810205891224488122858a1020408122c50b122858812205891620488122440a122040b162458a122058a122040a142448b102040b1220589142450a122450a102c408122c5091420409162850a1220489102840b122050912204891628489142848a102040b162c40b10245081428588162c50b102c509122c58b162c408142840b1628588142050a142448b162048a162840a102448a142858b142c508142040b1420409102050b102c509142458b102850a1420508162858b1620509122c58b122850a1028509122050a102440a122058b162c40b1424409162048b162c40810285881624488142c48b10204891428509142050a1424488122c4891620408162c40a122850b142450b142040a102458a142858b1228409122450a162c489142848b142858a142448b16284091628589162450b142c508102c4091428509142058b142450b142c58b122c5081024508102058b142048a1220488122c48b10245091628409142448a162840b162450a102c48b162c508162c408162848b102c58a142458a142c58a1024509162850b162c40a102058816205091624488162850a102840a10205881228409122048b1420489122040a162848a162c5081620508162058b1420589122c48a102848a12285891028409162c48b122850b122058a16284091220588122c508102440a122c489142c508102840a1028409142858a102c508102848a142c50a122850b102c58b102050a1628509142c408142440a162058a1220589122c58a14244091220588142450b102850b162c48814245081220509122458a142c50b142050a162048b1224508162c40a142040912285091224588122040b102850a162858a142c50a102050b1220489142c408162850b14204091224508122840a102850b102440b1620409162c50816245881420508142048816204881028588142848b1028508122840b122448a122c40b1224408122c50912245881620489142c408142c5891020408102c489102448b16204091620508122858b1424509102c58b142c40b102c48a1024589122850910205091228488122058910204891424589162058b1620489122c4081224509162c40b122c488122858a162450b142848a1424509122848a142850b1624408102450a162c489142c5881628488102448b1420589122c40a102050b142458a102c588122c409102c58a122c408162c508162c4091420588122c408102850b162c589102458b1220508102c48a142850814245891628508122440a162c409162c4891028489102048b162c40a162c50b162058b162848a122c408102c488102048a142040a142050a122c489162440b142c588142c4081428409162c509102c40b1428508162440a122450a1220508142c5081020589122440b122448b1420488102458a162c4881424509162c40a142058b1024409162858a1228409122840b162850812204091220589162858b102858b142450a102850b142858b142448916285091424488102c409122450b162c58b142c58b102c50b102c508142458b122c488122c50b1420509142858b1024589122c408102c588102c489162c50a122c588162c40916284091624589102858a1620409102450b1420588122458812285881620488122458a142840b122c50a142050a142c48a122c58910285891224409122850b162858816285081028489162c48a162050a12244881624409162850a102058a142c48b102c50a1620488162440b142058b142448a1028589102448a1220409142048a122440a1220488102850b1420488162840a142850b102c58a162458b142840812204091228409142850b142c48a142440914244081228509162c588102c489122458b122058a1620589122450b162c58a16205091224488122050a1228589122058b142c409142050b1224488122450b1224509122850a1624488142c40916245881424408162c40a122850b102c588102450a162458a102c5091620488102c58a1224489142458a162050b1228588102c489122840a162050b102c58b162c58b122c48a122c48a102450a102c508102c588142c508162c5081028588162c48a102050a14285091020488162048b1620588102058a162050b102050a142c48910284891020489122840b1024508142c48b1028588142458a102450b1420509142c50b142058b142c48a142040a162c509122c408122c4091420508122058a142450a1628489142c50b16245891624508102850b142c488142050a122c409102458b142c588102840a162c409142c408142458a1020489122048a122c588162048a1228409122848a1020488102c508102850a142850a142c40a142c50a162048a102050b142c508142450b14204881020489162040a162c40b122c58b102448a142458914245081220408122848b122c4881424589102c40812245891428509162c40a162840912204091620589102458b122858b122448a142440a122c588122048a1424408102c488142c5081028589162040a1424588102c589122058a142058a102c40a1020489102c508102c40b142448a142c4091024508162c5091020409162848b1420489162850a14285091424409142c50b142c50b122c5091624488162c58a162c58916285891420488162048a102c50a122c4091028588142858a1424589142050b142058b1624409122050a102040b122850b1624508102850b1224508142c4091620589142c5891220489162c50b12244891424509162458a142c40a162c588162450a1428409102040b162c48a142c408142c40812205091220588162040a1228409102450b162440b142c50b1220589102c50816245891424588142c50a1024508102c508162048a16204891220408142850a142040b1424508122058b1624509142048b1224408162858a1020589162848a102c48a102c5081620508162050a10204081024509142c409122058a142450b142c588162c589122040a102850a162050b102040b142440b142c589162058b122458a102c58a102058a102c4891620489142450b162c589162c4081420589102850b1420589122458a162840a142058a10245091624508162040a142050b162048a16204091224589102040b162458a1624588102058a102440b162440a10244080⟩
def table9901p3 : LinearRow := ⟨9901, 81, 54, 63, 7, 0x114dc9ae8100e1c6e724a5924d2934a2a0254b2408a5c040b73925701387172e262a4b75d01749030052e2725b8a152454080b929c0229b8114952ae4ab9ba56f00e0a27240b78005bc09271b93024c52e92dc9c06edce01024e00126dc993024c98a92964c06e057374a70537267202514b89c95cb97496e057256f020135c4e01c93252ae2694e2e0300537804e4ae14ba049929408a4b26013384c513380498a6eb80c0804ce4992de037807128a1494513384e4a514dce138070e37382853738dce25270009c5d000c9927202e1471b8a807170a4ab89b78028e134a9649c5c709816e70e370325b8a6eddbc90296001144dbc05d2601c92964a53895b81382a49c4a700ae02dd7496eb8e495c712c96edc540920499c80724ae39240ae6e709c96e0648a03000935c7050a2629725029649338292b7392499338712811470e0127260496e7050a924e481384d2b702280b7802a49380964c94ab970126709935d249c038b929c38b80b75c949a5802929c382a4a54a052c9812528127249c980052c080052a55c04e2e930050a4a4dbb7932450a02940934a4e48a6e4c9a54aba001267249c4b25bc927257496e4ce1c802a49326052ae38b97255c4c08a4b01b8a4b00e01149602e4a292c0812450a024e0492726040812604002945375d024b71500993384e0139295bb702964c04adc0c95c040c95cb92c05c9601c140528126700c94ab97014a705496f005138071b8a024e00a6f25293024dbc94a05713022a040804c99c93240811524e374ade4814ab80c96e7128102285406e4e0374a70e2502ba01c14dc0b7262851392b85253925ba54a049ae2724e2526b9bc95cb85255cdc0813901293264d740807128102dce0139012c04a29701140499c4b012c01524e1302724c902720254a4c9c0269408139240c9140528a3805740800451c260450181024c926dc08a384e4815d240c002717136e05bae1500e134b00e013805b9c0300e4992b92b76e4d70a4a052c96edc5408029bc95cdce1c5c964a5269572e4a9528a260409c5c0570a1525737022a493032570a1494e0a02dce4002de4c0149570a92064c915017015cb9b9c144d2c06e0409c924c99c26b971c38ba01380040b702b89ae26dc5015c2851338b971338b809c26720493894e135d017376ede4c01404e254a280814ab9740024e04902b8e2e0325b93024e03738dd2814b264c926b80ae3900e37144d70a6f012b76e05ba55d01b9339245402671701922a040270172e924d2c014289815c2a49c6e9570a264d73793264ae02709c0262851c38724930324e2e02964b793264930272481929451c5cdc9b78071b81924c09380dc9b79270e2e384d28a38ba4b738040815c96049810052e5c700c992dd70180dc5490295bc914285490271bb76e9574092ddba55c7249c4b009c015257011524e134adc50a032571c6eb9b9c15257134ab89b702de0379300981392649c4b26013260452e38964b7269601303017133828513380603702957131495bc9387050126de48a922a4933828e404a040c002b852e140499c02052c08005749802809315017376f2454902ba0134a2972e149451c26dc9a5932602e380649380b97134a052b75c045376e964814adc9b780285378028e3726dc9b7384c0a56e4c9c95c952a5029600a5d0172e1404e496e94e0a02712ae5cb8e2e6e2a00a0301bb76e9498a5c4db9c8124525144d2c992957373900e1338ddbc993264934a2971c1404513804d2c914dd281924d70192297492605bb714dc9ae144ce2e4ab972e922972e92dc9a502b929338045494b0009c02045404b264c05c4d7013924e0a924ce375c70525144d2930294513024c9a5142971c26b92c91429bc0930249c15249a54a94e2e15009b715264a592dc0a502dce25807050a269528a384c08a1471bc002b851c929452e4a71bae38ba013150201c6e289c992b92c038b974993252ae150128a149600a4a4c52e92dd2a5029408a6edd70a800600a3871b8127017251525749027201380709a5924e49c272600a02b9bc9807129c4b25bb75d2408a5c70e2e5c71b816e4d70a5c057402694e25144c51c4b25b9314b9bae264c9b70325b9c80b852e26dc09338705010295b81260498a5c952a52604549804d2b7929454080dc08192049815cddb8a26b809c1494093032498192ddbae1495b816e2a0014ab89c0389572592de00a15245404b240813900e2e4b00e256e95bc94b252c96f0248a39264ae149452e81245256e94e496e4ce0180b89a51495bb72694993392528a6f01bc039252b76e9452e4a4ce494b024a5020529c5c952ae38b9bc992ddb9c810202e802809c9270993149529c5d2571326dc54015017136e29b9392b8540380648102dc51c6edd2b76e7054002ba02e389450138064c9804d2b78071725150170102b808a0228e0a6e705136e712ae920529380dc99c3925bb7267202e924d740807200115260405c95b939302001382929c02289ae9300e494a29bc9144c0b727024c9924ce499271bae6e2809c382974993249932694e1314b9b8a26040934b2602e5c29b812670e1c3895bc080dc08a02dc0a56e4c5494b24e1c92dce4926dc9a54a952c04a94081384c51c02dd2816eb851c5cb80c980dc0a502040a538045404a9408a15240c05c289ae4addbb780dce37809649c4a0602515000a5380452e389648a80b8e2e80b80934b2529c6f0128138dd74026b92816e280818071281142852e1501bc95cba4c9029648a927098a6eb9bc94adc54002700ae8125bc014ba4b780b89b702b85405d0202e03009b7267099302945134aba037809600a5c05b8193240b780de00a5cddbae4a040a54ab973792b8e40932499c0229bb715009c903252c9384d73780dc98a269452e0301b814a960496f020014a049c90325b9c38297376edce0a804c52e80de4a580280a59324e37144d2a5024c0c94add74902064b73894e1c14049b76e4d2a55d240c080b8e015c96493390052e9271ba539012c9260498a39012ae14064b780dc5495cb9bb7392499c5cde00a02952814a049c01428e1c80b80b726b809c26dc0c0380528a260528a929572e142851c924c50a6e949816e4c9c91494e0a4b00537150170a924e4b71429b8a02064c9267053738709c99301bb7810202e02dc98102705376e064c0380572e2725b816edc9ae5c049934b00e138028e0a5c280b703024816edd29c152408a389649c6f01b9c3895701149574980b9b8a14049b781020405c940b7150172e80b8e0180964a5264c9c080de4b7269529380b8e018004e1c80712c938705135c960493804e370295b9c5c057405cdc5495c064c92605b8a9229b936e289a5140528a02720135c292a527245134a297376e95b9c6e712ae6ede01326ba4c0264c525932601c81020495cdce492695bc039020134b264a502049935d0098a392571302dc0935c95bc980052819301281392529c80ba03702dc08a024c0c9392573726b9ba54a28981147098a38ba49c38dd71302949a5802973714280b73829bb714280c02605b9c02dce25144e01380049a58094e136e949c9384d2b76eb97136eb9b936e4c09c264dbae6e4c0ae804ce255d245136e9574939012a514709c0022971c92285404adc50114dc9ae932574902b808a9325b933901bc9144d2a502dd2a5264c0a538712c0804dbc94a949c05d0099c38dd72539245495c7098a38945373870e2e5c2899c2701ba54b00e1c6f2573702949ae26ba03792940a592dc0814b009c002dce135c297405d0129c6e949c09270e2581009c9024c0935cb80c9802852e5c9454080dd2c05d264ae4adc9ae264ce405c4d71c2605293390050a27009c04b0204993005496f2498a4a700b75c949ae6f017374a4e02e6e712816e7248a38949c993264c04a060132604e1c02040816e4d70a93252a56e71bae029408a024d7256e2898a92b973726709a55c964ae262970139249a56e9408180b972e5cdc5135c0450a26de0408005b8a260649c144e4b726712c04b0200114b8e2592ddb935c289c90325bae032452e4a9649c39024814a70e135c94081382809c4a4ce40022a4c927245496f0201c024e4934a297374a71713030203780ddbb702dc5492629b8a4ab92c06eb9b9c4a06025142a037384db9c26ddb8114b9bb792b8e1c5c9529c5d009b738dc9814a4d71c024e04038b89b76e7200a6e4ce0a38b8e0a80dc54002960404aba4ae6e049816e4ce378070540382928a4a2898a14945255c2a01c1470e491428e2e2725b815c057015c04e1c14b89a5024e481389574080280ae5c949c092de4c9807052e15000b71524e4014ddb9c80ba0372700e0a6e9452e4a4c99c5c0454038045130324e0114040c9812602e6f2499c5d2601c144e01327264a5147172e6e28e1c92952b75c71bb75d240a5807249c26dc99c03009ae92dd701020453715252ae93012c96f2571392b92b75cde0135c4e049020570a02dd737027200a927008a260529c03240c96eb89a55c949816f2649c02b89c05c9602e5d252b70326037384d2b714724a56f00e0a5d2499c5d2602e8028e0a5d00e0138b928a02b9701270204992de01c92dd29c02b970a81020375c049c06e9572539252ae02b9740932409c5c9451c144d7374addba55c957256f012936eba025024c09c80960374a0649392064a56eba4b727005254a9409c4b24e37392499c5cb972e4a05bc00271bc93924e2e80949a592b898a9271b9c38ba02e270200a38b80ae6e7099392052c015240a5147054080049814a4e00a80dd70a80060374a0498192dc51c6f024936e292935d009ae1525293144c08102964b7384d70a812649c4a95b935cb89ae9325ba514045376eb8540267051326052b726ba0254a709c938de00a4a717406edc0c0147171c389648a8070e404a712c002de0408070e374ade4c06f000ae3871ba5920649c4aba4c014709a502ba4c992b9b9c5c2a04938700c9927249314b92a5270170a4a945402628e1c6f2408a924d2930301740264e025030098a384c5138100e37924c0c902b809c38b928a02700b74b020256e9600126dc5254a4d29c2695b93022809c024ce2e38b8e405cdd29c39009b76e060252604e0a147050a384d70a030248a6f01bc926de0491494e2e4a052a54a292ae5d26001922a4ae8028549260454080b85375c7200a390098a027173702052a54a4c09c81252b70270e1c8028e0a5cb97015c0572e92717495d2452515252c038b899c4a04525810173714060496f249c94a95bc96e0450102ba493807051c5d2450114dc51c5c712c915009c092dd72e5c9454026949c002b85409301bb7264ce2e6e71713800601c80ba4ae804d2b780724c95c9408a4a4d72e142a4935cb899c924c5405c712c0144c9816e4d2c05c2809c26064816e292b76e064936f00537392573702297374a9604092b970a15012a58029ba59204e496eb97371472013269452514064ae4a9574914949a526289c96e289a592de0490271bae6eb809c03005015d000c9272409c4a70e1c26ba0016eba049022972580dc9c992dc5374b245136f0248a02ba03793249c96f240c9810249c6e28e13804c5406edc9c99205bb792ba4936e2853792b8e258094e404b24e4038945015cb89a5384d70a6e0649380964ae5d024c02629b81152600a150008a024c537804e4a5804e4c92671ba5812602e6e7171c14285375cdd71c6f01bc080280c06e0529c92dc0b70228e254b24501262a04081009939294e0a022851c030170a02dd2c93925bc981024c08124e012604e1c5c949a56f00513929601c14057015c2a48a024e040924e49315017011470e01024c53703260134b012932725bae804e02580b9293260649c38709c06e2a49c80b80c05c4e49326705015c94093024d29380dc9b738b97015c4c52e382851c024d72e8029ba5032450a150009c809528a5cdd29c4b0098a14dce498096025384d7135d25b9c022852e922a4ae6eb928a144dbc95d000b7389529c92049a56f000c04ade0375c0529393017490300e011428e1326dd2ae93257256e4c99c142809c80064ae81249a502b9bc06e9600180dd2930324e254a71b8180ba4b726285255cdd749152570a1404e3792b89ae26712c04b0249c6e285138094e256eb85254b00e01802850a92052b7150172e2604e0a147170a26b80ae5c71b936f009a526049814ab808a384c9c926ba0015d00e4914de0133870e49024c9a55d012c02701737924c9a580949c09205b8a260409c38280ae80289c92726040260454914b80ae0228e404b2498a80dd2934ab8e1c024c09c930204981024b792724a56e0452e8004e0a140451c4b249938102040144c08a929529c1405b816f24e2502de001150203780dce2e6eb9b8a1428e2e38dd74093012b7384e4c927012c92701b8a2604501802854092280b7144e04980b97494b009c902dc52e26712935cb808a4a7201c929601c4b0129c5d25b8a14dc9c95d25bb703264936ede00a270099c14dce49810248192de4939325bc05c0454980dc98a9295b8a6f264936f012ae14064c05cdc0c05c4ce1c3894e01924e48180b808a8004e015cdd73738064c06f2529314de493144d2934a2a4ae4a95749022928a4a4c9c03829bae5cde49c03252b715012a5802852e5d260404a95bae1405bae9271b8a80dc9c902ddba514dc0c9024ce0114ba02526dc093262a02538ba00a2724e135cb89c9142972e26945014aba4c93901ba527017495d00e4003009ae38dd71c264dbb7812600a5c060134a4e00a4ab972e6f26013802a4a538b8e0a6e2808a92b8e0a39009c95c0408a02de4b74a9649392de4c00229bae810128a0294e135c72025922928a92ba4ae392572e02b80ae5cb851c1500e1c3805ba59300e0126952a50205bae3804513807054038b9b8a5d0200a024e48a150174915240c092b972514952a5029571c4a2a4c06e4e4b780dc549800452e267050a382851c024d2c002ddb938070e256eba01c5c7171c2604e0114049b74a4ce25269528a6e4c0c04add2c08095b8138045255c70e015c064812725b9c810098a267051380052c0264e02e80049a5272450192dce1c144e00a4a9452e804d2a55c289c9392648138724c014b8e375d264c95c05293382a0495c94e4903252b7387170180de0496e95b9c39020406e06025389601c39005494a70e2e382a0016ede02e38945406e7249338952c05c4dba5024c98a384e00a5cddb8a02292b793257135cb89b74a94e49930052e2671bc94a0408126289a5922971380b89a514dc9c980dce0a6f240930295bc0030052e6f005402694093030200a3829281922a025032499338dd7015c70540804d7405c70e3739245135d252934b0171c92724b73806037029572e5cb8e139271b9c9294e014a9528a804dbc95cdd2c903249c90295bc04b00e0126052c05cdc9a580dd2ae4ab92b76e95bae2628e0a4ab8e01932602e5c0572592712ae4ade01302b9bc0810052e5c04e256f24e406f264c0804c0ae5c045255c7009c80b851c150174092b8e1392b851c80dd2c93829ba52671bc09205ba592b97404aba0135c04e4992dc0934ab92935cde4819204e25024c50139245403805bae6e0452e02064c026b89c06eb9ba55d249ae92de4a581257259229b8a02040ae6f257138004e136e4ce49390128192b9bb738b9ba54b24e1c14dd72e38292c9924c9c02628e4092b8e1392dd7409302481022809c920498a027200a02b8e13269570a4adc51c804dbc05d00e376e2a01c9229b81802970a39024c96f260134ab9701150202e4a700c926052935c28e1c02b80ae02b80b7924d71c142a49c3828e4014b928a4a285131494525147200a3901b9c26dc09302dd7495c960404a0600a6f0051c5c7051c26dc54038ddb935c720402604e2e26940936e71b9380b8e254ab8e1c5d25bb75c280b76e4ce372671bc014292c00294e375cde0255c94537144e48a6e05bb76f01bc080049ae3895bae14949c92604e4080de48a924e4c9140601c2694e0114700814ab899c38940c98070e494a9570a9205737920649314b89b76f2529c5c280c08096025384dbc92628e49024c53703020406e4c50a02b898a6eb972e5d000814add29392700ae144d7494ab9293384dbae5d2451314dd2ae26045014a0573738dd2a5932452e26dc0810204e1c024c9c0029604993264934a7054938dc0a538dd7402695bae80dd7134ab9b81389451392de48a81264c08096013804c50a80709a5024ce2e26ba01c264d7136e9574992ba0256f0200a4ab970a15024815cb89812606493810129c39260134adce2580ba02e14b899c6e0601380940816f252814b25bc05c4d7134a05bae92dce1c80952b7804ce1314b971c3871b8a4a7051338ba48a92712ae6e70e1380ba0134a964b727020253871281264d2a56e052a5262a4b780709b793245015c064ae93257136e2808a6e9600a1524e2e140601338292a580724ae4adc98a92b929c270170126dd737264ce0126dc9b75cdc9ae5cddba526724934adc99c4b0129303009c0262929c6e04e37024e0011429bb71471b811429bae15012934a049ae6e70e495c70513382809314952b75c4dbae927248126045016e05bc05d00e2592700a581240a503024b74ab89816e049ae927051380b899302052c992949c080720374a4e49c6eba4c08100e40932528a264e0495c4c9c06edd72538dce374addbae149498a924d2a514b89c03804525022929314dc9b71524537024e4c902ba48a6eba02e02b8e374a05b9c02724c04ab898a38724a53900e1c030009c5d009a54a4dbc96f02013264d2c94b0009c5d0172e8029b814aba0408101b9302285375d024ae4a280ae4a70e3780dce494a705019228e256edc0c98005b8114b851c150099c809499302b97136edc0b7924d72e027204902ddb8a38040936e057408101bb781264933871b8a384e4c902045371429bc9272452e8029b8a809451c4a2a49326dc0934adc50a2724e0a142972e4b24525024c52502720016e4ce015c4db815d00e1c142a01302940a54a045406eb8e139271bb75cba48a6f01bc902297258070513024e4a580712b7392570a80709c94ab809c5d0200192b92a526ddb930228e1c4a71bc902064ae6e9648126052a52629b9c932528115012c96f0170a270051c6eddbae1470e37920649302940c080de4c04a940b7800570a4a4c5136f01bae26724a592064938029bb71404e13932601c5d25bae5c9528102957376eb85406f01b8193240b702b85404b01bc05c9498a4a04993384db93800574080ba00a5c05b935d01bc95c2a0379301701380600a6e964b75cdc51339245494a064c95cba4b7802970a14280a5390008114dc0a55c4e02e6e700a580dce2592949815d0171c5d005494a7170a027128180292c00294e494b01b9c6f01bb76e9571314ba00192285014a9600a027128102052816f024815cb8e0a5cdc0a56e04e0a26700814a960254a952936e4e49c6f24e1c929648a26dd2816e045016f020374a70e1c384c0b714b97409294981024c5375c2899c4a4c99393264ae1470e0114dd737392649c27264c9804db81262a4b7149649c81257131404e2514700c081249b74aba04092280c0390202e2725740384dbb79270e136f009a5032572538dc98a38dc51c14045015c040ae80292ae3901ba527024c9027008a4a717405c0600a38ddba56edce0a6e040c9027200a5d249b714dc9ae802a00a6e4c9ae92b8e254a289933924e0115017408100e376f264b75c717254ab8e2502052c9809649c269570a4addba5927203780dc52592709934a4dbb74a292935d0009c26de49c4add28a930170a4a29749927054980de4a592964b74add29c809571c8070081929600a92285406f252ae4a720135c940c014dc0b74a297376f2409392049814a28e015c4c5376eb809303240816f0200a4b25ba5270248a024d2a54ab8513024c0b74a0408a38709816e4d70a5d00e379205b93264d7375c289b79294e0a262929c4a4e02e02b852e26dc0b738b971c38b850192b9bb79294e2539024b75c04540924ce49272529339009c038064ae92292ae804c0b73870540030052e6edc5014a052a56f2570a26945404a28525802972593264ae5c720255d2649314dce4080289c05c71737389570a4b24e0a5c06037382850126705254a4c50a390129c6e052816f252c99229b93802971c4a952939228e498126037142a4a55c4ce2e1429293260498a4a049a5262928a38b9b9c272451c92700ae26ba049929600a0204e01809648a02709a55c052936f2572e152572e5c9571c26297136e29bb7024e4ae15240ae27240a56e2a4a5270098a0228e2e14949c993264b76e7099c8071bae4b264a5262928a9300e3726b85134addbb7800454014dd71c5cb9725380451c4ade49c022972e80b85404a052a54aba49326dd2812671b936e4db9c1501b8a1501b936e940c94addb8a02b9ba502949ae5d009c9027174093252936e4ce0a4a2972e14949c05c0648a92ddbae802898115024ae03020250204e13022970a5c06001029601c14709c915245496e4c08a38724b74a289ae4a05bc0027098a14709ae80049c04a4dbc94a7170a024c9c09294e4992700938125bc06e05b935c949ae9228e375cdce2e920450a6e9499c92280ae922a0138094e4938b92b76f2602e4addbb7380648a142a4b74a0648a6f000ae6f2648138b970a81024c04ab80810271bc95c70525267171c3925b936f0098127240b73901b936eb8e0a4b240c938049c99325bc94a0571c92049c93870e0a144e01338057499325bae264c52e4adce4914b8093142a025272572e804e04015240ae384e00a92709b780b92b702ddba580dc52e2629b9c80717015c4e4c992940a56e71bc026049b7920571c5c064c0260602e5c94081149529c022a0496eddbae80b899c4a724c0384ce015c709ae5c7098a14b808a6e4d7135c05b8103009c05c70e2e5c4ce132724e0102de0252628e375cb80ae802a4c9032452e4a2a0496e0601c6e0451c4a2852e92049c91405bae922852e02b8e01024c5254a9572e4a4d2c94ab8e1c6eba4b7150200a6ede4a5029452e26ddba55d2649c8004e37027009c809499c802973702dc9ae380600192b80c926705016e4e4c9810008a024ce0a030202e0270525022a48192700814a4e01326952c038064c9380499c922a0258094e1302280ae1496025807009c6e040a5390202e264c9a580700816eb928a5cba4b75c4d29c924d71302952b7927128a5d2498a144db816e28e405c0529c3895bc026de00a14040a538de4815c940c96e95b9c92280819324e13270204014049ae02964b726049a592dc5402604537390098a80de48a38940ae5c96481384c0a50228e404aba0255cba48102ba4816e960494a05bb74b249c026709938029bc980b9b8a4a060409302040924e4c0260450a930202514957404a2809c8094537809450126b92ae5c71725024c9c91500e1c26de4ae924e4b79294e49384c0c05c9529326dc54926949814a0450a9325bb7269450a812571c02b92a503020250302493924c0a593024a502952c91470e2515012934ab9b815c70e255c7201392b8993384c0ae5c964c94b009c91501b811405ba526700c9272450a38de4c0924c09c38280a538709939271ba514709c94a052ae144c50a38b8981800454902de49338dd70192717493900e13032600a6ede4a538ba49c5cde4ae6e057013894e4914700b74a712c94b24e4092ba03726280c04a064b76edc5379205b9c38dc09338b8e494a9499c1501b935c9452e39005373829740392648180b8e01804d29c6e71b8a1471b9c390099c6e292c9267098a4a285253901bc06f2649c27020015cdc513027098a26709c092945014b264c05c297492701b8a800571c4a4d7259324e4026b89c080dd2ae02de4ae5cba4935c292c0384db8a3895bae02de0494b2451326049936e4c0c0260409c6ede0136f2570a26049b739260370301b81924c51c80dd2b75c957254a280b71404e255d0200a9228537924d70a80064ae80b9bc9144d72e38700ae9271b8102b850192952c014949a527252c938dce1c81017136e28080⟩
def table9901p5 : LinearRow := ⟨9901, 125, 35, 100, 7, 0x10c905f9539484702e1724d47cadb996c30b7b819f453ab7b34908d5bc1828d6c11c595215a142cae1c4cf20576adecfa01707d4c78eb8f9fc0f7286cb6eb01b66b29f98e081035bcad6b75a3c28e2f5657b59ee0a2040d10d95986de57a4271e7c900d6deea490976f98e266f66b927949332c2859750116f755bc16edae0dbf05b3ef752448f68d17a40ac72b1cfd6e868d47b69300bb76e6428f0a63d21ab7d1d456151b656138cb0ab060d44360ac68590d4a5c15176fa013547ca98e91e8102040bd2a5459ac10a14cdecd4db8fbd9efe8ce8c77a06895e8cdc1a67e548602f54f9a21b5658f963d6d56f7ae0cb880b842f781c0a72f9c1e703866185e5e86b2a4c01923d85d37c2521948b8596b42aca611a2ba8d3898e0d1a999521fb643c9f3ee0fef98cf07952cf281218300bc0428ea8f5a6658f328b88454af9de93a5bad477ef34563d6ac43051355a39a7a7f5568ef6def16cc5bdad945d6cb96d8b3e408242a937865da9ee0342c865c007cd10cb8f81ad300d65d4663d53d21150c0433d0c043248530d6034188653f1f2b38ef63e0a2cfa2471d1710c146633e8cdc79e9abcdb710ab6a982e1100de6b4234cfcbd702decc3fa9c060395747178036f84b972903d2b01167f7c2d596638d442665b61b7f9c183a3d67945906640a9f21d23a421e7a380c0728b5dd352e022f2b8035b2907b6dc561690865d5bfc9f3ea756f52f72f416194e5841a3eaf2f7a3d8f6d75116cd71f20423ccd4a6dea8ee2db35cba3813ea4d6fde90fc27a2e8f47ae0fd63f328d1d51d4c749d304c2a900bd48552247a05247e982895711f2b8031d77970f75100ca4ae5cae32ef21bf2ea2aceb56dee260bb6068a4d55a615a3aab4c7a563a9347cd5602cfa4c53abcf4c146da4ad47a56e8e0ff93596656b6e2d862af72eaaca4f9fb70a61a3ea613d48e37e0b7be615847f04ce8e082971d086a842edc2d45480bb6e3542d5e700b20692012b08ab35344d1f531fa5116cd98bdeba129ca54fae21a8ae5d4932c20d580ccace058b667d2290d82d9fa358306b76d9efad828a98559779f22e3d1342c5bd0c90595851c5950cf45a953d23c7a380fb8cab8f9a17d0aa9d5952339807529700664c84ba65bcaa6b0b7043ce55395e8bf3d19cc2b332a4acf68d17043c907195e86036fcb3df080dbc055ea48ef6dccdfe688b216e3812b085b8031edb38f30f8671080c285e5edb211e151a25521ade55ed616e030bd47d98b996c856ca90581e8923a467a99865d08310f2bad9f0cf4833495ba248e4378bd55a8f97a6b7a92a2e88bd53306f1657a1a036f2a4cb6fcb88545c56d47c8292ae1c472b80d794804ac7f22e67453e4aa40257cf97a905b80cbb56021e599ff2437b3666832e21d35157a68379b75b5062af6165c091ec2b79484753e4a81d4a77e0e8b80cc48552515cbb7d6e9e57478583556f3a880b17e5756d5e63ea16e260bdfbc0f484bbcc78532633c16d9c2ad1c874716d9c749e4aea2aa665ba31f7905c2f079de1a6297abb02e7055986662e6150c912245d58f9ae9d3a1a52052518e1a1012092b15f27e16f7ae1242b7e525ba396b74ad977f99981774980549af2f7286a2e0d60531c32484a549a35814f9522e1240c554d1991fcb8ca7eb6f3559e81981b5337ba832998559ae022decc84a77ea2ba858b5d58d06d56f5607ae3538e818ae5e843556dea4d79711edf9b733a1a7a928e520cf0010d0ab74538379fb75a8bd35d2b56dfe6d86a27e13334926105d08f864804ff9b7bc36571e7ce0a241733de900aef2572c2accf06a5346d9fad47c9ab797ccc7a052560218f95d5828b8b6e302e7bab01f17bcd6a8443510de06dbd5ca527448bb00b8e0689f3fa921f5d8238685954957a57a79cb83051e8f68e535323bd482f29aa2a7c957a90acc5c19ec2f2f4a95df963f920bb00b8f977c2356caef20070337a577d68e2f7d602cf2a921a8ab33e7d4950c54d068eccd3d7181710ac54f8b48b971a98cfcbdad44833702dc6a210ba7467d239a5ca7565351d25666cca9fdf80d29d56f7ea535b5248e7c5dbb6b8356a2f6d9a7bbc8742145c4249454ae5cb85aecb6f0294856b79b62c5e516cf01ac16dc01e842d95cbe6b065cba3c7b7099f4022c09a20a6615ada8fe5210887984045cc534484234563a4986886035d058184688015d1d729f3aa610982eb33cb812297a2f524664121a3fbc860f3e4d745d837e0d5e5481707e8d10dd37ea5cf5ed60ca68aea30a39f67328b3c00756a5dbedea20cdecc2ae00d1d44170bd49215b20f40d1f359c15a22cd51a22f5425292d90850ab4cadd1ed12a540a42b45ec7d4ba16a1794315c1300ae710ba2e8e68301c1bf2db35be15153e6656842f06fa2e3a4203d2b422180aeac1966790da8d568eb881a7ab831099bf0387196647a3d12241781e9a8f083388e2e3d1031e160c0a4aa499823f4adaab10347d4863fd3a5634e216fb62c86a7be45f4216f79f4891c6a213289ac07caccb64356052cc8010ccfc8b527e64c5395c01de2dc4216419db8fbc5f92a540ea661b01548b85cc8440ae070914d6b7bfc8653e66332baba5b21bf7ccb6bab7903821243ea7a655d1cd6f206ab7921ab7eaa2e328be91c810342fca43fbc351c0f753852f7501c1300cc7b323c2add1eb8b7e778b48a4ad65dbcd6a7bbde9f98b8d10ca04fef02694950de4d7498040cc211e8b8f2a57740308d5153e434735080db034611f527c82e7a7c58b671f79fcbe4a9f0309c5b487c0c72aa7a017005c603f085d66640ae0f3337cc35aa14c3f0859a0333065b61b7ae16f4d3384f63ccd4e32f453821158ecf05bd594adb981972402b8d150ccf7db5ce3a1fcaf7cc266e0360a3bd48635594dbac6998b6733a47b75bc9a03319e598423cccb477aeb7800f4df94a9520b883802e199ab6bb7f4029265bdfe480b7b968c220cfa1fe82c356f2ba3c766e00bd98f639aa2928f471bf2e5c019c798f5adb89818af4f255ef4c109c0b99454ea0344d3ddfd0d5b5c568d6c0e2b3d98bba292a919d120bb2cc0333a5b17be8b85c9215b67472b36619e903545c60162dc47207e8c735d05b853954f453bd9f9b7452013fbfc90f3abcdb3f8175b0cb94a9ac1a642166a38b0d30ab3536ed8635800f4490a3eae9d21797acd4ea8ea703803bd481c16eb24d456d86f35ad86d5bfa6a033289aca7d9f9f2ce8a90c7d7243e680ae84f751a17d2b3d7accfaecaa5774998059553823c75d6d7333ee0faeca5576a022d76f20e23bd52905e03531715ad328d6980409a7acf55649aadf4e890f86b7aa1330d6e8b816cf7d170f6138def458b5c5689a3581c24673034c200610ba3463955d5ba01de2cd24de1886a213199ab7bcfa416937d6c1bf7aeca921517b4779f7a07ca41604d4cd5d3c9a2abb7dbb75ba335cf4fd6022de9599e700b027f04ca2bbc863ef611a52e2b4cd5bca9a71d32ef0c685a98f1edf4f359760ca1ba1f49d3056b62eb338404f9af2ceda4b747a0b02a701516a6b0b48a638171a8fbd535a8cc2a919e58f1d25116054d10dbd238027f038e91c590d441ee00358086cbbeb6f2ba999f710ba6552b831a673008134e350b8e92dc270432e5de0576aad6f0244996deaace00bd3f5b015d4b80efa26a1150ca5495b60436517e520635977e0ca92b1f7a4302e7a072b3670a16ade7f2e549d086fe8f4fb8dee23952af77b82a7fa380d0b03885e59b35d594dbf2914ae66bb2cc210a6420d1eb5b48b921adf6d48148b999acbe667916e23c7d42d7243492165351fcc7025755bcb1f2e0ac93c908546b38d4a4fe5a22e665845549520cf5293f5ab515c2c0ae350a1745380d60a2a59b3175a1748f300f98594d65351fa74d49263303bcaa466bb2ea20f6679d407a298e7cf9fc130d3de994abd0d332e0709212e341ba51b6ba624207fa6fb66837470575335cccab8df30d2470f525149bd70134f45bd351cf8116a66017158fcc856de9aca919f42b0adc235e5215202d4c267959bd3f3289a71bc0db8596de0ada8ac77181e8621d1ebdde7cad68f47ca4f309c38f3aa6383f1d9ae5c43795d468fa9980549fb71dc60711cd1a49e7a38caa4fea5c7f7c2c183a47df45724b76f7bd521a65148b8810c01b024673059fb70ab10850b01f3e1a133e9d0aa9f358aa9ad09ebd8ea549fad4577466f599a66e083366e356fc06b2bd5de548b347ede003d30792090815d4a485170cf2e03f5b2f9c02de9f0ccfcc72aa703d359756a0346d8b170999a67aa679990b01f8f45c65f290324209034c3eb8af95c1a8ef3406dd1df09215d5bcaea8eccab802a639a0dd0806a2e1751aca4aef8fe4ff9353261f53aa89f3fa8ac7ca04f86f34484c0de63c73f6ca900ce19b898b99d65d9409fdf968ae2be68c7211ed9f70cf506ca414b35d5a15b216f7a452b9c6f2ae14953e6922ee868ac7cba80d10240fd6f3a99a4cabba6fcaf77db03597470c55e8148a6b5bad945eaf333a6adf819ef846a106b7305815d32b1f67aab478ea661f48a5c33a242b6f71332cc0cf7790de059d1e80706ade7cab870ce129a218d2e7b80374ac7f7a92acd9a921837db533238bc11cad1851c315ad440eab6cdeb834ceb2e20a4f81ad82b2e216f7b38ee173852070472af63e58f1ed8ba2f6df9f29211aacf4d74350831a5268d4cacf617498f77a4670a3f9dfd0815d5e45a935ab2eaa29037467bdec78f1fcb866e266a3e185c20ccf2e5e857542c090fdbe8a63eaad9577403aa89fb62e3a92007290e9aab0b7a1bce08e6832ef2bad8b8e68ac7ca7cd56dfd3286d4ce8ef02685e5df6cfa4b70a60666f4adb3fbe16067a85a92aa68e5e9832db7bbdeb3d41a8f499aab6af2554bd531c860caa614c3e4266f8ef459f7a1a6062146638ac7c30b98ce3aecbab2f95d1cd3d52928b8cbbe61af3d2ddbdfd2dea2a2cf86496d7061795242f257cefb654f907b323f9e8f70652090a86def612903d080bf358aaec01ba1049594a95331eccdfa8ab8a2a6b1a3f472d6496cd2ea30b0242bbf7bdca1974c70b8aa90c405db70b8090206976548ba886a241779d559ee00ca7a6020e1e818e7c8242a19c47c0e265be840860036cd6535e4329de91c79162f2ea35954b3676c801a3e63e02b30d4ccab9e90527d70bb7d306ae9e40bd167d71a03d28ef7144d5bdef7caec07cac7e90ba24a22f00166cedd60344365ca9238652412655c07cd1d4699c29840f86e96caa43f0adb302e0af9df6fa60df82b747acf51a207fc8199e4aef2b44f9f201809052a5201e8185c2ac932f4855b7c27b5974784a77ea0ccf2f4a3d0365a36e174a2a66108ea6da4f3d21607a7f0380347a1521bd4955c2cd74b6a599fe840ff4de1a179e96e133486a8cc6758fd62a435470c19215e94430b3f4573834a45bd0394f9ff27e8d60c68333a240a90990ab747af40c75d099bdf3583748ee0f90acf5756038058b98e0fc78fbc360c02c324aca63f949e576049bcaa9676e16f48e0842207dc06981ba51496f5560344d5b48683338f45e9fc19549048a432e9908d4c5cf7c950dd1eb30c41e86cbbd2338e6886ab6cdc242af4d24cae00b3a383a33a330fccdf963aea2692108f948513fe4333a2bb2ead4cf02416e3a42670885b85e4f90707e3ef850a647a2cf7867a7f524f2a5733ca9238b34ba65670e3281c0077b8d490d6ac07e8d6174598653bc37967d0fef342c5e0716fa01c02d9e07a6bcef48a755b85800e58e19c2e7bd0586caf6b65e8b974c17bcfaeb6e1742c006dc73fe5c7921bdc4ca31fca999e7006b79409f3e2c360a381c2ed4e289a2b4660ba24354cac7fa10671f051ca2c35bf2bba2ed4ccd0b3580ab36794aa47b803017bbdc013e5700167d3a24f218329535a8e0c007a3803d0aae21e612ed5aab2e8ef4a9071e7c9f4933cd62090595b7300bd66426109995c3d7b5831f84568c2842e6383ee2b6a535ab38f381ec7e8a7533d4f72d617d1e900382679b7470067b468ea16ccd15f3580b834a611af2bb2f98ecded1210a8dbacf5765df6c356ac68fb38583a1ff3e4ff4c10999f355ab06b7bf2ae7b5add184428bd671fce55de4d425269c01ade4a9a662f551a2f4360a36fcccc00483de82eb657ba99ea53d23bdc1e5c56aca7556707dc4c170a1512b08f86acf5eb8cb3084c20cde81996ca8b4842b799890ff9f2e08157b1d756d5a9742f241715e805c740383051aca54860de5274e8cc0e02a7c0b8def4086c0f5215cacd995c06859a67a97745de6d8617968e08ecc8743f5a66a21445cca254d5171a9738c147006167cf81cb6c360f3314f98f46638de43cb8f27e3db038212e716d71fde2e62e5dd32d67b9430be8f57380d1f281c10adea52937f934f703317800f4b6e300b166b79fe8cfc86dea4333a22eb513f8351a49a9c6f03800e570e2b4c5c685c749959ae53e526a3ef436f67463cc850b7c73ee081ff30ad9084ce174702d26067ab5655d45986f27e890cb1c8243545747cbbe61f99459f4c145981719521a7a55238676f510351d9a4df9433d20199bde818af97aba61a85317065290829cb80fbda31d9863492d9aa206b6ab6928f40d303383e4211070937c2b6cd495de9302ef293cc753592061783006df1e39f713058bc006b2e7b5881f711fa06ade5eb384ba3817af7a5685308152145986341ab513fe4f9fca05e8b5269c2ea27c586a3d0aa40c1a3ea2056b1facce65134919c2b7d3cc20dbfa1f21d0fb3536fa1a16b8aa9de40af4a205c603ef7042e9e525b531c84c5347a42b747286e947a65661b56f530a3aeacf616fad0ba65495a10b0dd00a452a48010c40f9fa257795f3300f93e40d6a66f7a56c1bf074b7bfc9570059db847d215b7d031f213213335aa8f902bb2a420a43474997286a206b5b66cc0e0174527485d23953f817797bbed9aa2e37d1e804d2e3e2de81f3d3560e96c5ae3ea483d5d9661a9857047f344090b6cd9a9ca6b565162fcb849bd486f26b29ab60701021d2dcc71823b80c552103f1c0bd7043074521b03dadabcae21443515c932ae34408015ce2d8b20194955ce262e0d95eefde55260854571ab692b65a27cd565345c15d5be63d98a54a9ac908740d81715ade4590e8054c27bbc31548432e07bd3cc798f481f2b6f7f92be6124ca2c32eb69031f165755be9beddbe9e4d4cdf95c5148a5e9a8ebbce5d59574767305863f59c4ca24034c0cf4f8b7b1f7cc207e64253970108ea5ea92be7556d533a510da99bddef6de5c1d32d1525548bd4cf042de7ed957acc34c856d21fb7bf28b34077d167a8365e9beb1a3f96395351c5db5de5706351f0790cf45d6d5d086502414c7176cfd1d407a2ecb5b54753d2d9f498216a2bd32e5661a10b0c7f54c70cdc798f1e3bddecfa064947565d46948bf3a8a90e9bfcc784cd26f7b33a427b5a61a34a4d06846ba1a7b58d4249e7cdb7b445db8f1f2c77a563e002a5c2e711d9efb641756c15809f52417566669c3d676f501a358a868f0a8958f805c798a6defc0414b366554ef3f5ba06c0f571a0d454c266e1c153fbf56003d28b303bc86f7a1a66598e37d621459b85290fcc531e3d6d4ccfd698b808b996c342350b7b3c1bf57499e750bcb5add652900bd2a1a3aeac06def7b977f45d95233d5e6b1f2006881d59639535d1724347caa970577b85ca526fb642dc2acb99a9219436a66e0fdb8e423d1f255751cbbcf81cabab335d31c337018815b67e3c7f21a610a3e431f0396395d47cfd1d4a4fcc986bc9ff31f795535a8ae7144310e818d475205c15671f515dfa8aa485be8db026b7d10cbbc955c7e606484120649e72b8a31cfe08533cccd4ccd33842c5dba20756aca69ee052563f96618fbd1783ce5ac7f06566e289053a8a904843ce0e80705b3e685a9f2b9ee535837ea70cd99070ccd337acfa2ea358fa9531debd8559495ade5495e9d19c20c7cfe08508856856cf8b98cd2600d808105c928cc0ca5eefb76d22ea3be3f4c18216f3ebb51f5395c74f290d1a8ee30388f6cfa9033149f35a8aef20b97338e7dc4cd5e5c3885e5279a31eb153fbdebde84033dc0e2395d55b05bcb0ad81dee0d51987deb3cace1291640aa4f26a15b8457a334994d3db70a61face00cc522c09f8e69e8b7a680aede928a47ae121a99bdc1566b99ea2ae3a06356f7f43e4124c5d6e8f40c6974248e30659819e95cbd1e9a9980f9f3f1d4f403abccc7a435655ccd215de059cc49aba748e6b29acb0bc81991fa42ac2d9b3534701ac0a7a42846970116ba8d6ac7d4ea6640aa92b0b2cc174729f53a9c56a308879495b0658f96dea2a063f98e6b2c2486922e17aa3c7702fcccf394d335c900a9b7bcd245c92dd68e1a14c84426655ccd72949e6da9acb99b3f309c608419c743e55c6f7a54ac771bdc1f7bd3790e8932e53fbf54284cd9e502f576020f4fd6499706fca68324f22f286036caa95218ac235477815da8ae0ac7de81715b55bca91260b75b52e03bf2e520e215b491c5ea706808198ccd065ca72f484e0fb3d4577d6df94301ac0703d21a880b8fd1c603e05c24de1a8a9022e8a48f1f2b34856651aca5e9fd4e00c752905d6522cae052045f4a36d25b67e4d1f03099d6176eb60e890ff40d9702eade7a5b8f1d48b341b7e5e8e0d15dfaa65670a4d427a7c3795d466603e045e0f330abd1606b1f7ab99f4ad6edef5c54d79e9aa61a022d27902f4fefa2f68c2499576fdf82b6f482d21fdf6cd3398435100dbd21a17bc0f4acb8ac7a3445c2024260698cd238c068d512ab858b7bbdc427ae28ef662dc51b6199c2d56c31f49d3a5bd492b6a66f4d010332b519958aae986b00b48a5ec770437ae160752e2b9571f707d9aeb6ba3c7c0a4a8bc133a2e539571f66f5ed6e82cd6a7b09701347d22e3e194d167e7cb33f94d519807574dfa835bade435b2ba9256b7800a9de05c60531f52966f7cc2e9d35478493a01c06835bb6a599598185c7342e14c0d594a95c1adaec07edf9d5e4879de7c0a4a36fcb3dea7a29caa5c0be86a3d13e423b8162f038a26883d0ccd9e5a2cedc248b9c51de2edf498066655c428b348554f45d31ed67182b512abad9ae9bde9aa207529a3305b88583a3d2be7a150d31c5bad1fcb80d832e5dee3a514944d477b31e8170ce3c75de6b0617d0ff46642151caf4590f3bedcc4807a6f5d6cd337005c105c40a95cbbfa01c16d76fa39664721332b39804d79ad6e3f498cc5b3355ada9ac68329df4700670ce1797b94ff470badef6618a9a5c0522e0d32d95cbaade0671cac2c0a7a6571aa6477b0999a7a2d76f0d6f2e09804d0b847e642d46a66f99e701520ceb0b847f03802e00f452563813e92db88404f95f394fef8ecc58b3ef57103ea4fc2a206d81846a386f2a689a8407a2e53e5c518e426010333a1af218aa9340779f039481a5d30fbddef751adebab1552905eff36dc3de95a14798f660199800ea7aa5c6a7b82886de7d27916688108fd05e5714756fd443cd6344379a8ebb2f4527d242c007cd65d6e66fde42df4d4559ccf2a4379df6eb2948e3015210a60b5c90ae00ccf5012a57c8bdf1edb3202e13817bc0b8caa664c3ea45f9661809066a706a216e6153f80d5198435384890fefb643a0bf2f7510176f7c2706ab74e87c3293e68856d55ba47c13121553830428e068c7171dc06851cd3dc02d224e9463cccae1c60df308065cf4d105d1eb1ad41bccccb83515c042156e80617471477e0170ab4cf2a68c2de6ade5df80086351d77484e17019980a86ca2f5425daa3bda2552012a568bde95a656850885b48a616a174689a1744ab8ade68817a42dc249a85ae21aa881705663d664355bdebb56a03819d198ccfc78545751521ab3d7abb56fe81a8d13ee00a9f3ab06fc0bba1af3e7010de7cd2420cd26a16f54a4c1959d6173084cd5e54ae8eb8090350808be86b01035312472a6a110a2a660b030bc90844329fd558acc5240d011607a33856e3c75cb8356f394adb21d00b8b780d60662f28b176fcd62a914e0b79570b5cb9729a292138a243a10def4d5b7b46b065d6ed8b3f1d26aaca756fb7a949ac1bcf9566ceb248e6b2ea52b8d47e8cfa74844353816e1990a359ef96730d2e5c9059f2b5882ec0e1e9a671c31a2a18aa93e7d995d4414e56606b6f171eb6f2af59e00243795b66a16fcb1c5e05c43cc7cbbca957be613d0cba61548f4af95344d651691ec7986b2d17bd28e0c197cf42af4aa9cb08347c0b8fa4d47cfd1031c5e05c93a2452b9edb03bc86a210b51ade2cfe0d4f5760716dc51c1a8a9f0c06b2402f6679cb6cd79a358fdba2a7560675a1652be570149bd9ae2147079f2e3286df6fc9f029031f84b884c48699c23f4435bf3beb56e869ed1ad6cfefc0a7a5684180e066432d148f4d74996fcdb8ee3c9a53beb6a21d32950dd1c6a70f706ab7a831aacb858bd45756f530a63d16057332b31486d4f59ea0d300bdac6b7d63f95c798f328a92a1924216a7ca9c068d2953092068ea701a71443657be4d290333a2ec133cefcb5ba56cb46da4f36e12470f77c23fe4ad648400c20d1e8a402a4d74e9d0d1facb92244818acc16cc3332ae17605cf54cc0dbfce016b886f8f46dcc5257515f2923b3b6e3a108f5a133b7819cc990a3f95d0ba01dfbc5cc702f547f3aab2ef22c590d5e6b6ac10a3aef3d2b6f5cba8a42a926015dd306f53a8095f2a6390cb6e13d49832c27a5436aad6fc8634f4aeae84170634cd9ef21e4fb3f24306a5c19c0b48f7cf92a05215f2a7a4c17e63950293c9ac0563b870554903faab38a309c79b795265b604d742a2f7e099a85d116554ef34f7cd1ada85ef211d274ac919907a18fdb5de480684b8333d4cd24749d008b4996b10b7305b33fa8586702eb3d2bbcd242b468c28e42dbdf30a10184e031f991d9db8e05c0b84540c7b6405d1f3be65b7b1d23d2b82d8185bd9f9b60433dcae087920e28d17b592659856633e9e45bdcaa72f920e05d65396dcc5d0a64c02e14ea03319a4cba9495e82cd1f5d95c1fc1463c7e8a548b7a18a8b8f08a8b4819e8b166a8c717e7caead094d1c15b7b3b76c306ad44fdbc0194a43ecc58b715a601ac1a16549ab295d44171f2b954c25dbc5b3662e8f48ea4f9aa2a599584540a434405e0f3aa16a716c5902baa15b170b510e8e149071d26603f08accdf6f06f7091ec2527cd4c856cf9f535b5657a5435b716eb4cca6bc9f71d2b74a35925ba383a79d4a66746606b1a3e694c72af6656d544accada9251036c5cc71beb566657565de437e57197295521886a7ae3cae8e05c658ee0ad1c1d23a402f52242a91e814856660e8923a98faa8d1987eb1f70f7a5116f611f49bf79a527c0c75cb99db711f55b53aa6472040fae662e8aeb71def47be75470d0b2a90c2fa657aa77ea527cff9dfab290482eb38b6f4865ac05c65160576ae8b85e50219c74f241247e840f9520cc80bcacdef4c183cef0d6f2cc21a9c4ccbaa16f3e2c0d6e8054ae5d0b786c02e3aeca04338d47e63d16e1ef9666a156f218842173355684e2df9d5d3cb867d19cca38082ee8e127467470477b1d9e58e7f2900c6b01a99092060219e860218ac2e8a5ecca2bab01995809f5c1a8f90383290166b03dd4b836f4855210207c5dbcb96b0bcb59e8b662f7db7b1eb6a3ef4d47ac6a8e0215ab472a6b7efa35adf449bfc952b09c51991f2ccad1f55121805e0c0400e566a7ce0673379f707cff9216cfa4cb30d1a7131c1ad454d42535a156cb085a90ca616fe909ea40d8126535d328b0ccdc60f383ce553800ef17085905c1976fb7aab47cb1f2ea0d47ca97a04329f2ccd3867d0ad102f63d167d37b3df1eda967be6428580d0b2a55e8102040bd491d4f9a2680f4b62cab853a880b355b006a2183568595c422b6e8c22baa8efd441ecc851e14cb76c5e0496e39a35d2b1f8e5639520f68d17a9126a7a7ede0de1975bb782dea7a2c0eacb0a1659893ca45ccf7cc71337ae849353db618879f2e21742bbc333ca1a881034703dacf72ea171e147ad6eb15de688107130fe5356c0d6b7943657b80f9f5d1e3a93ee00f467bf52e03e66387196142ac40a8b8f82b51c182d9a84919efd4a7a33c0f4586b732d953fa922e7006390caa7c8b4818080⟩
def table9901p11 : LinearRow := ⟨9901, 121, 22, 0, 7, 0x1185cbef440512d03396ef18316ce7030617b205c64030cb8c2f39c64b3be1812e30be4453b22218e2181df906599d0d1222e5d122b2b61e4dfbf217020674e180514e2e89159df916c3b28b7c35bbcbe4860670c180408cde88b8cc832cc39c5d6d95bbd12245396a25a072597166764de8808c02e37ad44e064e190ec81b25cb8119bd681b30d14e5bbd681c8040d9deb5c649ce326f5b900ad9d65c0c02e116fde8a743190ecad2e04bef183060c2e300d95ab51592fbf7972f0f24e9d92cc34565c17c8e1c0103916ce5ab56b8b231c225bbdc6f1807781c88a1cec966ca2de040b85b3864e2f6460c86e008c70e16b88604b81b288b979d93222188b243443111719bcbce0289c17185f2389cb56b8b289c380365c2219677d91964638c9bc0ad71921c3dfbeca2860778c0365c4edee063871bece4c9661972ee06438765697036408c5bbec819ce0bef9c8b24370051171939138025cbce2e88b812f0d14e2f3860cc90dc1771656cec83114e03900b844891599cb7797b25ec8cde5f22d9d916b8c85e1a244e378c87921a2185c643dee1c59b2b5c6f7191c2287bf20c2e5e1ef5a5dc0103be1970338bd919bc081185f7c35b92701b2077efc93b24e5a5c08c183060186e1c01b288b81b30d159c804bef2f3a74386886382e321ce865dc228632722190d138185f24e5b65164450ecd9df937c35b0cbe45ab77979d0d6d92e316e4450cba20231164b2886175a5e1a244b4bb845bf7d98792cc3710dc4e87bf24e5b3a18c873866fc8b61c35b38bd9c8300e4c990bd9c85cb81868b781036460170321efdfbe70c9cb40d9023324e5b92722185c0ce2eb4601c8b61b8b3900978630bc386321d9033b24edee37a2c93a72244e116f86b4b8c9c8a70cc831c4344b4617c8e066f2e5dc0c02b72381992cad879112d030ecef5a337d99ce21a218e169745bcbceb3396c387bc6644565117b3911175a3116f188916f9c89681b2e114eb3bcbd92e8b7ce9ce21ce453a18cc939c4eb28b7972e05697b25c659de8863886056b85ab56efc88ac8170e00e444e326f45932382f6409745677c37006ca2de31c5986b77c3453a70c5b656ad87900812f3a738df667385ab4ba24538bad9dbc0e4873a1adc833243705e1c3033a1cedf921b85ab6743033b7d92ee116f44b672202e1c2245921ef190c63803be722445c66fb205164c938bce02b460c1804b97450c0c39d91c01df92cc31967201180408c028b7b8b2e37ceb25dc1744306592e88bef2e5cbef180674e87921d9188b24e5b9116f193b2599c3168cc9677e4180510c02e116fb366cb89cb67435bbcbce870d1172f66764b33a76f453a1b85ab676f2f66cef5b38b819c896a28604b8c44077ceb25dc6fc8b56cedf0d6819c3326fc9380b8df640b89d65c389cb5117de05c4370b40ad44e2ce49c89c59c9391642f91c2ddeb56ef9d911435a046382e5d6a2de5f2175b38bd945bdc4e45927385b656e4700516486896ef02e00d9c9be74edeb72229cb61ef9d661ceb392759025f7a2b25dc01b3927432e32701b2e0b81033b781713a7389c5dc17b3bd122c8077c32fbc64edeb77d9de5d12dc9937a24489101190e72d5b0c0e4190c643c85cb8119be1a22f3a743025c0ad03bec812ee2c8c70b464ec8b46172e8b7adb30dc01de06c815ae0b8c44b462db3bd12d7164bad19677ce700670c87bf22ddf64643448a76f2e311179ce27012e5e738c8e060cb28b78cb3bc0ef86880ef5b677adb392cef5a3169786e16ad0366743705d10c2eb6c8c5b66cb82eb77ce2e5e1e49c056ef71bcbd9450f78c87bcbc3025d14345921ad2eb462d71677c38604b81de07217705e764df39697708860c9c3320c025dc642e300e4c992cef86b672d5b0cbef8689c0c44896a20391159b25f22db3bdc4e9d3a717025cbefde056b8c8896ad445f238df396d94539c382fbd6e40204b975b656d90232cb85b39c64180724387656ceb25f2380339101c9391015b380a2b2b6cad8792759b3396adb3927432ee37c3b2b61a2b3932385ae008c45651591939c4e453b2384488badc9380815b90bd9868a76f185dc178605c177089c5903bf7d95bbf21719921818688601df656d9873b7d902e1697de077c3870d143c9bc63844b56a2c8e00d99ce21ad19bf22d5b380a22f9218cc80672271bc0d99cb56adb2e2cce2f39c22c889c59700670cdeb46381805101b2b6ca287640adc93acb886e1c6470891435b39681b33914e705ec8c030c622dfbe717b33a70170e37a22f677819ce21d9448a7229d9060cb39270cb2300efdf9274e87bdc6470b6cb89c88622b30c0e4c93916486316ce025d6c3705ecad5b64638868a1e45a5d6b8dfbe76f02e0ba29c04b8c860462d0392c815b0d6ad45bcbd9039322d18056adde5f7ceb231138b2b4622705cbc32f90bef196514e445d6b89d386229ce2cefde321e4199008cdee322d9c88b8cc88b7c318e0bc319bc6172f0c6225ab40c38793201870c081b30f21744e21ef44316ad2f0cb8cc9911385b391430339143445d15902e0bc319bec97b33a76fde06701c8b4b975ab77c3b339c22dfbd6970364bd9b3bf7a2c806cad2fbdc172e5f7e4c85c0b8df90bad19916ce2f9061786e168c028b264c8b720c86e2c8c710ecce9c89c43023112db25e7439c5d6814489159c8e2cb8de33259b28acce02e16a2b3be76f8765c437166cc302e116fc8b722d03bdc4eb2311591832cc35a89c2d5a5e71718891642fbd6c318b40a2b33b259448a18102e37b8710dc64b3640819cb5c01190ec972e8b7d902b77efb23063886b40a2c8e063887bece4c9921ce86b6cef70e16c344300ce193a1819cb61ce708860c70896d98793264dee2ce45b92181c96778cb30d68cde31117de061a270e00ef7191c2202b6ce4de056819c89c6f18b4ba286311224405c015a300e445bf7b84431c64b231138c8056b8030e1efb25d6d9de5ecce8791c64c991c17df3a18c190d6efdfbe72d5b0dc38033860c879064ec93b7ce02e2c97b3900e471bf7e45ae2cef708a72d025ece4c83270cb39320cde06cb8c90c62244b40d95b67217453a1a218b726fde5ecad9d0d14e2fbece4190f2388689164193866fb230097190e1c3b33ace4868acc3450e1d9443323802316b85b0f7ce185c0819c0514e0288bceb2040d971640cec8e00ef44316e47033781deb40c35b396975bbd6ef1804bd99cb6cb8705dc6f9c04643df64bef9c04b979dbf7b844e111719bcba2025e74e5bbd122b2e2cc39dbc60c456462270e06640233217188914e870f26f2ee21ce710cbb8b2e37817138bb8445d14e5b640e4705f22d9d3a1e418880ef180724e1939c6f87911432f656c370e0bc37033264025d6ef710e197c85d10c7138bcec8040b8b33a1e4188ac972f0e701033b7a270e00d9c964b819c316ad5a06cb803651172e316e4445ecc38792cc319bd1014432c8c873b7a28604bc32e072595b640ce2f0f26402e066f03be7175a3064e0365c01c8300b87167243dee324302e1c382f39c4e445e72286e1c0c7138601c832cd99c321b845916d92e89159713b2592e89c0cc85f21786e110c70e00adb2e1143443274edf3ac9718b5c6f020618c0365164c9396d99d900ef2e0674302e116f9c8860c45656979cb56a2deb673870051597190b9771661d9c9640819d3a722185d12d19bc081188b78c45661c3445ecefde3008cb25dc0c44b61975a30bef2e8acce2e8b7b82e3064e453a1addf9114e2f90617df937d9dfbf22d020674e70b6cad7139c229d6510c03be7645a5e1b82e056d95a31c6f5ae062ddfbd681c83324345bf797716721703921e4b28ac81b28acc345bc62d44b5138030c0b81991c4e868b7815a05c6470316b8450f7e487bc0ceb3bdc64c90d6a2b3be1ef86891380289c6fdf38638180512245bdc17c90dc4ec8886432e5f24e870dc01b232181de04bef18337b89d3a759c85dc43b20726f45677d9873860cb25d6ce19937adb3656d91831c64b2b46015bbf26f70072437006743de5ece4c80726fb231c6f71bf264de8ac819d3915986300c39d3b26f70327435a0726fde077b88631c1786e06642fbd6c3c85d697c990bb8b3921e4b2e1681b3bf79787656b85a89164705f797b36464e1991c01df9112dc80676f5a32ce40338bc3448a1ef459275919661d9450e1815a5e197c8046220230081c831c4e025f7e44430bc3df3a74e196676f5a88ba21938097c8b5c6fc966743b3380efc8886438605c2d44b40ad18300979d0e7179d656819c077c302b4b8c870d6ad70b5c4e5a077ce8604664c8b6cb8873a76f71bcbc302077e47165c0cb20464e5bbd101df3a72d2f0f7b8185ecc35bbe1c30230638c832c8170b5c4e716724387bf217b30d10cb33a18c5b0f7ad5ae21adc8e21971806cad2f380e470b4be48630be418b56e419bf24e71bf20c5a8a76fc990643708b781b20722d873a76f865e1efde321b85a056819ce1c17b30dc381807243b25d6b8b3921b844332222f0c64e9c88bb85bbc0d90206c8c445f22db392cd918b61c387640c35ae1164c8e00c31966cd9863270cc8e16ef5a06c815b92c81dfbcb812e8b217dfbeca22f6722d2fbc60102e00cedf66cadb366717025e1a2df0e18170b72228766ce45ab4ba25a072229c5c638de8b7ceb2e16adde5e7432e89c64b25c60c445dc019c061e4448b22d7139c4ec990bad865e7015ab6717de31c0c4405c1786e00ad028ac9702b465987651595a32c8c199116f2f9274e1990bc37088622dfbf2431991c2d9c31c43710d6d902e1101c8b4638dee37d97088bb81991c2d705c09744b40d9b20722d2f0d68c873b2597030ba25a0618c45bd1599d91138df6516f03bcbadc99168cb25d6ce4431c0c8606cc3b2e0b975a8ace4876720103640d92e5e72ddf38baddf0c6642ee008c870f7c3705ecad5b0d14e2e8b7ef5a880ef9c5cbc386b51229d90bef0364bc3459112d9cb4ba25b91c3871bc62d9d0e74ede5f7d919927649c5c66f18332179d677c3445d6c3870e74e02b56d92e89c2d71651439d651222f0f7c3df0d68c8739c6fb30d6819d3866fb3916c39d0d68c445d6efc830643879110c9d64b97025f238448b259b206c8c0204097190ec8c19bf7ef71391224565c0c71900b89d9326fb2321a25b380a20231c4e44b4601c96514ec85f264025c0ad5a337ad1807217713916403be1ce453916444880addfbf7b8445c62286880addf9110c710cbe4de31c38b2e1138de5cbd944327228791c6f2f9060c5b0f7c3deb7781716778c2e32759873b2222e8a1e49cb7217b3becce5b661e49d0c60c2e316ef71672224566cc39c5ecad4489c6f18896ce5b396c3c8077b8868b20c87bc0ef2e5f7c3c93b2225b0f243b3386388791c225b3b22d03becce0206743c9661979d661efc8332179c0460c86b569703bf7ce71677d970e066f028a1c3b3bf20c2f916b8c964bad2e8b22d9d0dc225b661c37031c01450ece4450cba25b396c3df6514e030dc229c04bef713864e5b6722db2b7797c8896ef5a5e70c19bc617870c0c386b61979d921adde5f217c804659193ace4710e1e418b4bad9c0723845651595a8808cc8b46227004097028b22d2f0cbad870e70170046595a8b7a28630bd986067220393201df3b797de32759b206743708b243030e1e486e1c599d916a22e30617b204bb8b206738188acb87166738b33a18c5ae0b812e321815a5dc43c9be738de5f7adde0408c870f26fdf65c0cdf92743199378cc8300e42f672229cb5c0c2f640ad2e316d9443008c188a7175b661818738638030e1b8de5e18c5b0c66f705f22ddf900ce1939c2d193ace45ab61ce03bcbe471651645b3a74e2f396975a8968c185e1e41805c172f64617dfbd6ad02b40ce870d6ef2f3a197dfbf2642e056a287677ad1939c5986e06649c8a701020726f44e1c17c8b40ce456722db28a76fdf921b8df9378cdee21ad44b4097b33a76f2f0cbe49c31c01025c0ef03bece4705dc599c5e1ef87bc664b288b8c2ee2759deb4bc3b2077e4b30c0b8b3bc601860724345bf20cdfbc664de8a1e4030c08cdf65c01876726f03661975bbecce705c617456720cdf0f7c32f3acb82ee3259de077812e040b8193b217865f7ce9d64b815a896c371bc66fc9bdc43c9bf7ce45656e4b28a7015b90bb8708b7e402040ce453b20c710ecb89c316efb30d12d025f264dfbcbc39c5f7ad870e7015a056addfbcb8cb25cbb802332432e3062d44b4bad9c5e74e9cb7222b2e3217de067435ab72599c316b89c32701c9bd6e42ee378c86b46432fbdc438605c0c9d0c0c3b2b4bce4430601188acad185d681b25c6385b39164b25f201199066fc8321cec9bc638b3bf7e4870c60103bd6ef2fbdc4edf921b82eb40c3185c09770b46439d65c4eb2e1c594431c4e0365c170364b8c185d12dc93acb8710f24386061e444e21ce0366cce19bcbef9dbc0e4c80514e030ec97190d16f44b6c8c02e00ce870d697865d6e44404b8102e110c5b9060144b6ca2b289c6403396975a3324386e32599c32c8c0390be42fbd6c3c938bc35b0e181870cb8cde3064e2eb77ad4590bef5b656e4b2b670c9ce379703391388606722b3be1ad9cb5117868b25986880b818e21c3b2b513887396e4445d697b391c2dc85c664df661c3440778c70e2cefb2e276fde04bad5b0c60c0338be419937c3b338bc3b3921ce0206759de056e49cb5138c90dc0c9d661e486b51649d921ef2e5f781df0c664450dc6f03921ad9cb672d44337b844896d92f3a1d9b289164b2e37ad185c60c873b243b2b6759df64be45b3b243445d1649d0ecce185c66fb2e00ef5bbe1ef86b460cc85f7b8c90d14e188ac972fbdc227165c3819bf21786e0622c9bd681450d10c2e89c6fdfbd681448b2229c8a743de072229ce0be402316ef18b56812e072642f92722b39008c5a8a73818051019cb514319677e4c939c01c8e0638b2891229ce37efde306598630b8102046590366ce44489c642e04b97b338622c90e18c19937ad2e8862d873a1adc96778c9d380ad87677b89d0c62d87be1ef865d122b33a1a2b2e16b8445ecad5a0674e870e1ad2e8a1efb338be4183378c2f3b24ec832cef2fbe74e873968cdee1c38c8b51175b396a2c88a197b207797c9391225b0e1972f3b78144b77ef445e72286b56d92ee21ef870c601705f20c87bd6979dbd6ce2e5ec81b2040e4b30f25944b4b9771661d9030c638188a72d2f6462dc991697de077a2b3bdc22c93aca2de8864302b511718e2ce49d0c62d865d6e40366c815a88b812ee16b8c831c1744e2cef71bdc0c5b900a27006cad86e21b819396b8c8321e4dfbd10c44e2197c83274ec85f7a2c83065918b6ca2b30ec8c5a04bd94405681710cbb8028863819bcbce5ab40ce2f0d697c9927389ce16e4448b24303380b82e8860c2f67238445e1ce2fbd6ad716676f45bdc0c2f3916402b51175ab7259b30d1645ae00c387bd1432e04bceb3656d9b3be701700408cde5d6e4b25d159dfbcbe4445c097dfbc0d9c8b40d902b77ad719064e190ecd9b232181719322270b6181b30e1c35a32cd9c9656e42e886590206c81deb5c17453a70c865d1641889c43c965c2d2f661e40231c388764bb871380ad02b5c4319bf7c32f0f7ce9d0d6e403640ef44e218cc9937ce44b4664dee2764de3322d5a33217190f2175ae32019c5d6d90230bc371916c370b56ef86b46439d646228764be4df0e1e4b2e27385ae00d91991c0c18061c3deb61d92e31c6f865d6ce9dbc0a2deb670c0364638b2e326f0206197dee37ce9d0dc595b9320c030e76f02b67385ae16ad870c6175a061ef03380adb338bce8738b8118316815a896b8030e18c45937819d661ceb3937b85b90b819c3111744b77ceb23274e9dbe197188b26f2e067381990081180510c0390bc32eb40c3868acc3b232ccec88b7c3448a1979c0725918b77ce03916a2c9bc0b8c83270cb364bef2ee322244b5c2db30cbefdf640ad7167243c965c17c990bad2f921adde5f20c710cbb8190dc6f03bf7e402b61ce18e37e49d3a181190eca29d380d945bf264dee37b819677e403932592fbe1ce02e21e402e37e4deb408c5b672381832cadb3656efc83272d2f6460c9d0ecefb28b7e403661b82f92cce9d39c6f183379703bc0c319640b8870e7642e5e18c45927388790bb8de891220231c0c9dbf7b84405c22450f7c3df6512d8793238df66701df0f26f8689c2d18e323802b40ef450e738c831c018605c225a8968cde8a1d945640d94567243c804be4b2e0befde8a1e419900addfbd68c70b77b818b6cad025dc432eb724ede04622b3391389ce16d95ae274e02056e4dfbecefc9bcb8cc85e722c9bd6c39c8a70c185dc6f445e759445f79718b4bc35a886382f6460119bf7d92e8a1c3b28866f4430081de316a22e3114e9d38081b392cc3b2e0b97c8e2ca202e1c4e5bbd12d5b38badb28860c453b7a270061ce025f781c93acad9d93222b20464302077b85a30bd99dbe74e188a1a2716568170e0622710cbe42f90638445ece49ce2ca2445ecadc889c43193acd9199008c9ce0638710d14e2e8a7389c5dc3870061e471be1e4b2e1c0119900b8b20670c18b4bcede0778c7007264865e701b2b6ce4025e197030d16f9d0c65918880a2de321d9c90e1d92e8b22d185cba2b205c5902b56ad1938097b392c8170e116f9c040ce865cbd944332439d65c0103927179ce06222f90bc386e37ad2e0726418e219770e21adb25e1a2c90f7b89c32764023378144332439d396e42ee3201b2b67222e89c179ce00ef7165c1786e2743705f7e4870e7224430be4180720c70e110cb28860cdf3a1d97165122deb674e2e05117de30ba27089c6fdf38b97033b797b3be18c033b7b82ee1c595b3ac9702337addeb4bad9cb61815bbc0ef18e322d188b7817192701b2e2c810366717440672203380812e3276f86b5c2d1805c64188acc3868a1d9450f2599d661c38630b81196778c9c33222450dc648633259de5e72287396d92fbf7e45a311439c88be4b2b6c815a8910c8791c5903bc664c96464e19932592e056ce44e37d970b726fdee3201c964bd9700676f9d9270cc90c60c9c05c3886b56cedfbf7ad86306439dbcbb8c993238c90e7592fbecad2f677c38605c2d0391c2219672381889c6fde8b20118b40b80289122190d1175a337b845380ad03bf2595a05138c8e378170e114303bcba219bc62d876466fb3900c3c8b725971bf264c90ecad44e060c44e27435b380c39c32701188a1ad70e37d95b0e743c993259df0dc0c71911015b0dc0c19677ef5a06cef445cbd986300b85b38081b36723886e1c6f70040c3448ace49d651015a321adde5f2224430bce2eb56b844b61d91832ca21966738de056e45b937a270061d9b2e21b8b30f7cedf6512d70067594566ce419bdc597192ca244880ad2f3a1ce2f656a218061b8453a75986e0659710c6645b93264440462d710cb8cc85e72dc831697c9bdc012f9326f2e5cbb8de5d6d9039116fdf66c97b204baddfbd1389d661ef5ab4b975b900ce03bf7ce9d64bd9de321977006ca22e8a1a29c061a29cb5c22c990617865d6ad188b7c37088be48764081870c0e4c90e1815ab510c865cb8cde3219770321ef459061745396e471bc601c83324319bf7d9713910c9d39c2d2e8a722b233797c85e1972ee110c5b65c22196676f2fbd6ad02316e4c806c97de896ad86b40d9c80568c030c617033911770077cedfbdc2d2eb7243450dc0cb2b56d92ee21ad2e0672d190f2229d93201876510c4539c595ae3238df0e74ec9bf781196464ec96460cc93914e448acc371380efb25d16f70e00ce9d64bcedfbd10c86046592ee27229d640ad9cb61a244e3238710dc599d91681b30d1595b640a20231c0c5bbc64e02e2cb845911389c5e75971656ad5b3ac81dee114e0390643c85d1019cb56e4de316c3713ac81719112d5a89c0cdf921a2870e1ef03bcbad7006cef9d0ecadb3bc08c450c0c3c830be4deb6cefde06cb844e0bb8030cbb82e337ce450ec97c8b40819d916974489c649c8a7389c32ca2b28860170b5c64c9651435b661ef705e1cec9656ad9d66ccec90d6d95b651019cb40a29d900a29c05c642f6672db30e1e402332389cb5c591806cadb2b4b97020722dde5dc389c8acad9dbdc642e896ad4591c2d03bf7972e04bce9d3a738df656e42f66ca2c80512d4488638450f79786b56ce5b0f7d9c993201185f2382e04664193860c44e0bad9dbf24e2ee0be403bc097030e1efb2e168c5a5d6c3c88a1a22e06197df0c66f868ac97dee37ad033b2432e5e76f5a5dc59b2b46595a5c6222ee21ceb2056ad710cbad18b77d9c9656efb2b7781450f781df6466f456460c7191c4e2e5c0ce7138ba2185f7ce448a18cb3bd6e4df0c64e02e276fb231697b2e16a2df6568c5a8861770b40d903bc0b887656ef445cb8c5b9270c5ae0659705c0d9de056812e061ce9c5d143de300972f9218c863320186b56ce86300a2448916fc9916a22fbecef5bbe70cde5e1ef0391122df64bb82f39c4e9ce00ef9c0409771640ce185e1cec9640b82f6516f2e06ccec966743b33b7c35b391645bbe74edf92c8170077ad450f22202e322db2b5c4ec88a738de8ac979cb4be42fbd12d2e5dc0c02b61a2c93b7ad5bbd6b8c85f2229d92cb8453b25970896815ae21b803bcba25b39c38b339c01b3bdc019d937e419380ad87be72d5b937b82f6676f0288617030d12d45380979cb77d9b25f7ce5ab5c439c8b7ce9d6724eb25cba2870e717deb61ce5b39c59b3677a27004622023326fb39062d193ace49c337a2c8b67644432cc3c90e74e02337972e5f797445ec8c1888bb82f6676f7165c6f440460102300e4b2321d9c9bc0b8c93a1818688b97023060c5a067179d93222036778c2e8914ede05c0c86337c3c889138700514e5a8b7a2705ecef9c061ce5ab5c43c9be7439c061c32ee21e419916c39d0f201df396979c891175ab5c4eb3bdc4e9c5c081c90d6adb2b464e9c8a1ef5b0ecb819bd15902e21efb288b81b25dc64c88b7e4708b20170e00d945937ad5ab5c2d030dc0c45bec8c2f64bad025cbef45667389d906439c8a743713a76f445ec97df6672271640ad453b7a244337a218b4ba2c964ba2b28b20cdf0e1ad9d66717de88bad7031143713acef18b77d986056a2c90d6d9c831c645a046382e5f78c7190b8c5a8a1b8199064e45386175b0f7a2708914e9d9116f71be7649c06cc3190e197190cb81c965c435b9008c5a5e7012e3114ec8b67641806c815b3864edfbf7c318e008cb2040ef450c0972f92c97c9932011992c979cb61c35b9378c9d0c6439cb6764df0e73886e21d9c90ecefde89c175a891432eb4b8c45672221805117868b22d185ecad8738bef5ab721786b61efc9becd9868b222b2b67642e31c22863114e190d1382f0e743185dc0c450e1ce9c5f7970392ca2876409745640b8710c08c18306012eb67649d937ef03640cec8b61ef2e30081de32c979c04bc3de040b82eb77c32e5c664df0d138c8e37b85b66cb871be18c2e31143c90c66f70891432f91c2dc9396e42fbc6592f64bef5b3aca24489c01c806722199272db2e0bb8879060c9c5e722865c097445e7172e05c229c30ba202e21e4453b79771380d9deb4601b204badb30e18c705cbc3b393259dee1c0c71be738b20466f030d159dfbe1c3c8e1681df91c0cb232cefb231138b205c384565c2d5b39c642e30bb84406717de30ba2188a1e44431164c938b974564097030dc2d70e0601710c60cb25e70c9cb5c0103bd159b39274345900ef02337b8deb51381965c2d5ab672dc8040b87190bb8b28a1d9c93a764865cbefde5eca25ab6c81185c60c1833797025d6d986321ce45bf7a27004638b339681c8b77e4713b2385bbec8103900addeb672287640adde300972f640d9863270c70896ef700460145bf24eb2e2ce402b512d9c89122deb6cad2f3a1d9199061745bc601023064e030f217deb61ef45661adc9beca2445e722023274e0204be4dfbf2435b651222e5d122873ac8cc9bc0c370311649c8b217185c0c3df672389c5c61786072380364b8c18e272d18337ad9c056a2028b7972e30080⟩

def relation0 : LinearTest := ⟨64, [(1, table4p2s), (60, table32p2)]⟩
def relation1 : LinearTest := ⟨64, [(1, table4p2s), (62, table5p2)]⟩
def relation2 : LinearTest := ⟨64, [(1, table4p2s), (62, table13p2), (60, table32p2)]⟩
def relation3 : LinearTest := ⟨64, [(1, table4p2s), (62, table32p2)]⟩
def relation4 : LinearTest := ⟨64, [(1, table5p2), (6, table13p2), (61, table101p2)]⟩
def relation5 : LinearTest := ⟨64, [(1, table5p2), (40, table353p2)]⟩
def relation6 : LinearTest := ⟨64, [(1, table5p2), (40, table641p2)]⟩
def relation7 : LinearTest := ⟨64, [(1, table5p2), (52, table17p2)]⟩
def relation8 : LinearTest := ⟨64, [(1, table5p2), (58, table73p2), (16, table256p2)]⟩
def relation9 : LinearTest := ⟨64, [(1, table5p2), (61, table13p2)]⟩
def relation10 : LinearTest := ⟨64, [(1, table5p2), (61, table101p2)]⟩
def relation11 : LinearTest := ⟨64, [(1, table5p2), (63, table13p2), (63, table16p2)]⟩
def relation12 : LinearTest := ⟨64, [(1, table5p2), (63, table16p2)]⟩
def relation13 : LinearTest := ⟨64, [(1, table5p2), (63, table101p2)]⟩
def relation14 : LinearTest := ⟨64, [(1, table8p2)]⟩
def relation15 : LinearTest := ⟨64, [(1, table8p2), (63, table37p2)]⟩
def relation16 : LinearTest := ⟨64, [(1, table11p2)]⟩
def relation17 : LinearTest := ⟨64, [(1, table11p2), (60, table73p2)]⟩
def relation18 : LinearTest := ⟨64, [(1, table11p2), (62, table13p2)]⟩
def relation19 : LinearTest := ⟨64, [(1, table13p2)]⟩
def relation20 : LinearTest := ⟨64, [(1, table13p2), (63, table9901p2)]⟩
def relation21 : LinearTest := ⟨64, [(1, table17p2), (22, table256p2), (58, table449p2)]⟩
def relation22 : LinearTest := ⟨64, [(1, table17p2), (34, table256p2)]⟩
def relation23 : LinearTest := ⟨64, [(1, table17p2), (46, table97p2), (20, table449p2)]⟩
def relation24 : LinearTest := ⟨64, [(1, table37p2)]⟩
def relation25 : LinearTest := ⟨64, [(1, table73p2), (44, table256p2)]⟩
def relation26 : LinearTest := ⟨64, [(1, table9901p2)]⟩
def relation27 : LinearTest := ⟨64, [(60, table5p2), (2, table37p2)]⟩
def relation28 : LinearTest := ⟨64, [(60, table32p2), (1, table37p2)]⟩
def relation29 : LinearTest := ⟨64, [(60, table73p2), (1, table137p2), (40, table256p2)]⟩
def relation30 : LinearTest := ⟨64, [(62, table5p2), (1, table8p2)]⟩
def relation31 : LinearTest := ⟨64, [(62, table5p2), (1, table8p2), (6, table13p2)]⟩
def relation32 : LinearTest := ⟨64, [(62, table5p2), (1, table11p2)]⟩
def relation33 : LinearTest := ⟨64, [(62, table5p2), (1, table16p2)]⟩
def relation34 : LinearTest := ⟨64, [(62, table16p2), (1, table37p2)]⟩
def relation35 : LinearTest := ⟨64, [(62, table17p2), (1, table73p2), (8, table256p2)]⟩
def relation36 : LinearTest := ⟨81, [(1, table13p3), (3, table37p3), (78, table9901p3)]⟩
def relation37 : LinearTest := ⟨81, [(1, table13p3), (75, table37p3)]⟩
def relation38 : LinearTest := ⟨81, [(1, table13p3), (78, table37p3)]⟩
def relation39 : LinearTest := ⟨81, [(1, table37p3), (79, table9901p3)]⟩
def relation40 : LinearTest := ⟨81, [(75, table37p3), (1, table97p3)]⟩
def relation41 : LinearTest := ⟨81, [(78, table37p3), (1, table73p3)]⟩
def relation42 : LinearTest := ⟨121, [(1, table353p11)]⟩
def relation43 : LinearTest := ⟨121, [(1, table353p11), (115, table9901p11)]⟩
def relation44 : LinearTest := ⟨121, [(1, table9901p11)]⟩
def relation45 : LinearTest := ⟨125, [(1, table11p5), (35, table101p5), (110, table125p5)]⟩
def relation46 : LinearTest := ⟨125, [(1, table11p5), (35, table101p5), (110, table9901p5)]⟩
def relation47 : LinearTest := ⟨125, [(1, table11p5), (105, table9901p5)]⟩
def relation48 : LinearTest := ⟨125, [(1, table11p5), (110, table101p5)]⟩
def relation49 : LinearTest := ⟨125, [(1, table11p5), (115, table101p5)]⟩
def relation50 : LinearTest := ⟨125, [(1, table11p5), (121, table25p5)]⟩
def relation51 : LinearTest := ⟨125, [(1, table11p5), (124, table125p5)]⟩
def relation52 : LinearTest := ⟨125, [(1, table25p5)]⟩
def relation53 : LinearTest := ⟨125, [(1, table25p5), (120, table9901p5)]⟩
def relation54 : LinearTest := ⟨125, [(1, table101p5), (103, table625p5)]⟩
def relation55 : LinearTest := ⟨125, [(1, table101p5), (108, table125p5)]⟩
def relation56 : LinearTest := ⟨125, [(1, table101p5), (108, table9901p5)]⟩
def relation57 : LinearTest := ⟨125, [(15, table101p5), (1, table125p5), (119, table9901p5)]⟩
def relation58 : LinearTest := ⟨125, [(110, table101p5), (20, table625p5), (1, table9901p5)]⟩
def stage2t1b0 : StageFilter := ⟨false, false, [relation1], [], []⟩
def stage2t1b1 : StageFilter := ⟨false, false, [relation1], [], []⟩
def stage2t3b0 : StageFilter := ⟨true, false, [], [], []⟩
def stage2t3b1 : StageFilter := ⟨true, false, [relation27], [relation24], []⟩
def stage3t1b2 : StageFilter := ⟨false, false, [relation1], [], []⟩
def stage3t3b0 : StageFilter := ⟨true, false, [], [], []⟩
def stage3t3b1 : StageFilter := ⟨true, false, [relation15], [relation52, relation14], []⟩
def stage3t3b2 : StageFilter := ⟨true, false, [relation15], [relation24], []⟩
def stage3t6b0 : StageFilter := ⟨true, true, [], [], []⟩
def stage3t6b1 : StageFilter := ⟨true, true, [relation18, relation31], [relation9, relation38, relation32], [relation19, relation16, relation50, relation30, relation37]⟩
def stage3t6b2 : StageFilter := ⟨true, true, [relation18, relation31], [relation9, relation38, relation32], [relation19, relation30]⟩
def stage4t1b3 : StageFilter := ⟨false, false, [relation1], [], []⟩
def stage4t3b3 : StageFilter := ⟨true, false, [relation34], [relation24, relation33], []⟩
def stage4t6b0 : StageFilter := ⟨true, true, [], [], []⟩
def stage4t6b1 : StageFilter := ⟨true, true, [relation11], [relation51], [relation12]⟩
def stage4t6b2 : StageFilter := ⟨true, true, [relation11], [relation52, relation33], []⟩
def stage4t6b3 : StageFilter := ⟨true, true, [relation18, relation11], [], [relation19, relation16, relation37, relation12]⟩
def stage4t12b0 : StageFilter := ⟨true, true, [], [], []⟩
def stage4t12b1 : StageFilter := ⟨true, true, [relation20, relation45, relation4, relation57, relation36], [relation44, relation13, relation48, relation39], [relation55, relation10, relation56]⟩
def stage4t12b2 : StageFilter := ⟨true, true, [relation53, relation20, relation4, relation46, relation36], [], []⟩
def stage4t12b3 : StageFilter := ⟨true, true, [relation4, relation20, relation46], [], [relation26, relation10, relation49, relation47]⟩
def stage5t1b4 : StageFilter := ⟨false, false, [relation1], [], []⟩
def stage5t3b4 : StageFilter := ⟨true, false, [relation28], [relation24, relation3], []⟩
def stage5t6b4 : StageFilter := ⟨true, true, [relation2], [], [relation19, relation16, relation0]⟩
def stage5t12b4 : StageFilter := ⟨true, true, [], [], []⟩
def stage6t12b0 : StageFilter := ⟨true, true, [], [], []⟩
def stage6t12b1 : StageFilter := ⟨true, true, [], [relation54], []⟩
def stage6t12b2 : StageFilter := ⟨true, true, [relation58], [], []⟩
def stage6t12b3 : StageFilter := ⟨true, true, [relation45], [], [relation55]⟩
def stage6t12b4 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t12b0 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t12b1 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t12b2 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t12b3 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t12b4 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t24b0 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t24b1 : StageFilter := ⟨true, true, [relation41, relation17, relation29, relation8], [relation41, relation25], []⟩
def stage8t24b2 : StageFilter := ⟨true, true, [relation41, relation8], [], []⟩
def stage8t24b3 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t24b4 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t48b0 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t48b1 : StageFilter := ⟨true, true, [relation7, relation35], [relation22], []⟩
def stage8t48b2 : StageFilter := ⟨true, true, [relation7, relation35], [], []⟩
def stage8t48b3 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t48b4 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t96b0 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t96b1 : StageFilter := ⟨true, true, [relation5, relation43, relation23, relation21], [relation42, relation6], []⟩
def stage8t96b2 : StageFilter := ⟨true, true, [relation5, relation21, relation40], [], []⟩
def stage8t96b3 : StageFilter := ⟨true, true, [], [], []⟩
def stage8t96b4 : StageFilter := ⟨true, true, [], [], []⟩

end FiveFilter

namespace OMA.S_oeis_a371561.Sieve

open FiveFilter

def stages (b : ℕ) : List Stage :=
  [⟨max (b+1) 2,1⟩, ⟨max (b+1) 2,3⟩, ⟨max (b+1) 3,3⟩, ⟨max (b+1) 3,6⟩, ⟨max (b+1) 4,6⟩, ⟨max (b+1) 4,12⟩, ⟨max (b+1) 6,12⟩, ⟨max (b+1) 8,12⟩, ⟨max (b+1) 8,24⟩, ⟨max (b+1) 8,48⟩, ⟨max (b+1) 8,96⟩]

def filterFor (b : ℕ) (s : Stage) : StageFilter :=
  match b, s.k, s.t with
  | 0, 2, 1 => stage2t1b0
  | 1, 2, 1 => stage2t1b1
  | 0, 2, 3 => stage2t3b0
  | 1, 2, 3 => stage2t3b1
  | 2, 3, 1 => stage3t1b2
  | 0, 3, 3 => stage3t3b0
  | 1, 3, 3 => stage3t3b1
  | 2, 3, 3 => stage3t3b2
  | 0, 3, 6 => stage3t6b0
  | 1, 3, 6 => stage3t6b1
  | 2, 3, 6 => stage3t6b2
  | 3, 4, 1 => stage4t1b3
  | 3, 4, 3 => stage4t3b3
  | 0, 4, 6 => stage4t6b0
  | 1, 4, 6 => stage4t6b1
  | 2, 4, 6 => stage4t6b2
  | 3, 4, 6 => stage4t6b3
  | 0, 4, 12 => stage4t12b0
  | 1, 4, 12 => stage4t12b1
  | 2, 4, 12 => stage4t12b2
  | 3, 4, 12 => stage4t12b3
  | 4, 5, 1 => stage5t1b4
  | 4, 5, 3 => stage5t3b4
  | 4, 5, 6 => stage5t6b4
  | 4, 5, 12 => stage5t12b4
  | 0, 6, 12 => stage6t12b0
  | 1, 6, 12 => stage6t12b1
  | 2, 6, 12 => stage6t12b2
  | 3, 6, 12 => stage6t12b3
  | 4, 6, 12 => stage6t12b4
  | 0, 8, 12 => stage8t12b0
  | 1, 8, 12 => stage8t12b1
  | 2, 8, 12 => stage8t12b2
  | 3, 8, 12 => stage8t12b3
  | 4, 8, 12 => stage8t12b4
  | 0, 8, 24 => stage8t24b0
  | 1, 8, 24 => stage8t24b1
  | 2, 8, 24 => stage8t24b2
  | 3, 8, 24 => stage8t24b3
  | 4, 8, 24 => stage8t24b4
  | 0, 8, 48 => stage8t48b0
  | 1, 8, 48 => stage8t48b1
  | 2, 8, 48 => stage8t48b2
  | 3, 8, 48 => stage8t48b3
  | 4, 8, 48 => stage8t48b4
  | 0, 8, 96 => stage8t96b0
  | 1, 8, 96 => stage8t96b1
  | 2, 8, 96 => stage8t96b2
  | 3, 8, 96 => stage8t96b3
  | 4, 8, 96 => stage8t96b4
  | _, _, _ => ⟨s.modulus % (5^b*3) == 0, s.modulus % (5^b*7) == 0, [], [], []⟩

def accepts (b : ℕ) (_ds : List ℕ) (s : Stage) (r : ℕ) := (filterFor b s).check (5^b) r

end OMA.S_oeis_a371561.Sieve

namespace FiveFilter

lemma rangeAnd_of_forall {n : ℕ} {f : ℕ → Bool} (h : ∀ i < n, f i = true) :
    rangeAnd f n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Bool.and_eq_true_iff.mpr ⟨h _ (by omega), ih (fun i hi => h _ (by omega))⟩

lemma LinearRow.relax {s : LinearRow} (h : s.valid true true = true) (p q : Bool) :
    s.valid p q = true := by
  obtain ⟨hm, hr⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨hm, rangeAnd_of_forall ?_⟩
  intro i hi
  have h := rangeAnd_implies hr hi
  dsimp only at h ⊢
  cases p <;> cases q <;> simp_all <;> tauto

end FiveFilter
namespace FiveFilter

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table4p2s_valid (p q : Bool) : table4p2s.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table5p2_valid (p q : Bool) : table5p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table8p2_valid (p q : Bool) : table8p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table11p2_valid (p q : Bool) : table11p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table11p5_valid (p q : Bool) : table11p5.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table13p2_valid (p q : Bool) : table13p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table13p3_valid (p q : Bool) : table13p3.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table16p2_valid (p q : Bool) : table16p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table17p2_valid (p q : Bool) : table17p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table25p5_valid (p q : Bool) : table25p5.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table32p2_valid (p q : Bool) : table32p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table37p2_valid (p q : Bool) : table37p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table37p3_valid (p q : Bool) : table37p3.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table73p2_valid (p q : Bool) : table73p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table73p3_valid (p q : Bool) : table73p3.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table97p2_valid (p q : Bool) : table97p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table97p3_valid (p q : Bool) : table97p3.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table101p2_valid (p q : Bool) : table101p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table101p5_valid (p q : Bool) : table101p5.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table125p5_valid (p q : Bool) : table125p5.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table137p2_valid (p q : Bool) : table137p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table256p2_valid (p q : Bool) : table256p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table353p2_valid (p q : Bool) : table353p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table353p11_valid (p q : Bool) : table353p11.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table449p2_valid (p q : Bool) : table449p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table625p5_valid (p q : Bool) : table625p5.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table641p2_valid (p q : Bool) : table641p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table9901p2_valid (p q : Bool) : table9901p2.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table9901p3_valid (p q : Bool) : table9901p3.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table9901p5_valid (p q : Bool) : table9901p5.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma table9901p11_valid (p q : Bool) : table9901p11.valid p q = true := by
  apply LinearRow.relax
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage2t1b0_valid : stage2t1b0.valid (10^2 * ((10^1-1)/9)) (5^0) = true := by
  simp only [stage2t1b0, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation1, table4p2s_valid, table5p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage2t1b1_valid : stage2t1b1.valid (10^2 * ((10^1-1)/9)) (5^1) = true := by
  simp only [stage2t1b1, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation1, table4p2s_valid, table5p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage2t3b0_valid : stage2t3b0.valid (10^2 * ((10^3-1)/9)) (5^0) = true := by
  simp only [stage2t3b0, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage2t3b1_valid : stage2t3b1.valid (10^2 * ((10^3-1)/9)) (5^1) = true := by
  simp only [stage2t3b1, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation24, relation27, table37p2_valid, table5p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage3t1b2_valid : stage3t1b2.valid (10^3 * ((10^1-1)/9)) (5^2) = true := by
  simp only [stage3t1b2, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation1, table4p2s_valid, table5p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage3t3b0_valid : stage3t3b0.valid (10^3 * ((10^3-1)/9)) (5^0) = true := by
  simp only [stage3t3b0, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage3t3b1_valid : stage3t3b1.valid (10^3 * ((10^3-1)/9)) (5^1) = true := by
  simp only [stage3t3b1, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation14, relation15, relation52, table25p5_valid, table37p2_valid, table8p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage3t3b2_valid : stage3t3b2.valid (10^3 * ((10^3-1)/9)) (5^2) = true := by
  simp only [stage3t3b2, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation15, relation24, table37p2_valid, table8p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage3t6b0_valid : stage3t6b0.valid (10^3 * ((10^6-1)/9)) (5^0) = true := by
  simp only [stage3t6b0, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage3t6b1_valid : stage3t6b1.valid (10^3 * ((10^6-1)/9)) (5^1) = true := by
  simp only [stage3t6b1, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation16, relation18, relation19, relation30, relation31, relation32, relation37, relation38, relation50, relation9, table11p2_valid, table11p5_valid, table13p2_valid, table13p3_valid, table25p5_valid, table37p3_valid, table5p2_valid, table8p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage3t6b2_valid : stage3t6b2.valid (10^3 * ((10^6-1)/9)) (5^2) = true := by
  simp only [stage3t6b2, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation18, relation19, relation30, relation31, relation32, relation38, relation9, table11p2_valid, table13p2_valid, table13p3_valid, table37p3_valid, table5p2_valid, table8p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage4t1b3_valid : stage4t1b3.valid (10^4 * ((10^1-1)/9)) (5^3) = true := by
  simp only [stage4t1b3, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation1, table4p2s_valid, table5p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage4t3b3_valid : stage4t3b3.valid (10^4 * ((10^3-1)/9)) (5^3) = true := by
  simp only [stage4t3b3, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation24, relation33, relation34, table16p2_valid, table37p2_valid, table5p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage4t6b0_valid : stage4t6b0.valid (10^4 * ((10^6-1)/9)) (5^0) = true := by
  simp only [stage4t6b0, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage4t6b1_valid : stage4t6b1.valid (10^4 * ((10^6-1)/9)) (5^1) = true := by
  simp only [stage4t6b1, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation11, relation12, relation51, table11p5_valid, table125p5_valid, table13p2_valid, table16p2_valid, table5p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage4t6b2_valid : stage4t6b2.valid (10^4 * ((10^6-1)/9)) (5^2) = true := by
  simp only [stage4t6b2, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation11, relation33, relation52, table13p2_valid, table16p2_valid, table25p5_valid, table5p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage4t6b3_valid : stage4t6b3.valid (10^4 * ((10^6-1)/9)) (5^3) = true := by
  simp only [stage4t6b3, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation11, relation12, relation16, relation18, relation19, relation37, table11p2_valid, table13p2_valid, table13p3_valid, table16p2_valid, table37p3_valid, table5p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage4t12b0_valid : stage4t12b0.valid (10^4 * ((10^12-1)/9)) (5^0) = true := by
  simp only [stage4t12b0, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage4t12b1_valid : stage4t12b1.valid (10^4 * ((10^12-1)/9)) (5^1) = true := by
  simp only [stage4t12b1, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation10, relation13, relation20, relation36, relation39, relation4, relation44, relation45, relation48, relation55, relation56, relation57, table101p2_valid, table101p5_valid, table11p5_valid, table125p5_valid, table13p2_valid, table13p3_valid, table37p3_valid, table5p2_valid, table9901p11_valid, table9901p2_valid, table9901p3_valid, table9901p5_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage4t12b2_valid : stage4t12b2.valid (10^4 * ((10^12-1)/9)) (5^2) = true := by
  simp only [stage4t12b2, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation20, relation36, relation4, relation46, relation53, table101p2_valid, table101p5_valid, table11p5_valid, table13p2_valid, table13p3_valid, table25p5_valid, table37p3_valid, table5p2_valid, table9901p2_valid, table9901p3_valid, table9901p5_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage4t12b3_valid : stage4t12b3.valid (10^4 * ((10^12-1)/9)) (5^3) = true := by
  simp only [stage4t12b3, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation10, relation20, relation26, relation4, relation46, relation47, relation49, table101p2_valid, table101p5_valid, table11p5_valid, table13p2_valid, table5p2_valid, table9901p2_valid, table9901p5_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage5t1b4_valid : stage5t1b4.valid (10^5 * ((10^1-1)/9)) (5^4) = true := by
  simp only [stage5t1b4, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation1, table4p2s_valid, table5p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage5t3b4_valid : stage5t3b4.valid (10^5 * ((10^3-1)/9)) (5^4) = true := by
  simp only [stage5t3b4, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation24, relation28, relation3, table32p2_valid, table37p2_valid, table4p2s_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage5t6b4_valid : stage5t6b4.valid (10^5 * ((10^6-1)/9)) (5^4) = true := by
  simp only [stage5t6b4, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation0, relation16, relation19, relation2, table11p2_valid, table13p2_valid, table32p2_valid, table4p2s_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage5t12b4_valid : stage5t12b4.valid (10^5 * ((10^12-1)/9)) (5^4) = true := by
  simp only [stage5t12b4, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage6t12b0_valid : stage6t12b0.valid (10^6 * ((10^12-1)/9)) (5^0) = true := by
  simp only [stage6t12b0, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage6t12b1_valid : stage6t12b1.valid (10^6 * ((10^12-1)/9)) (5^1) = true := by
  simp only [stage6t12b1, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation54, table101p5_valid, table625p5_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage6t12b2_valid : stage6t12b2.valid (10^6 * ((10^12-1)/9)) (5^2) = true := by
  simp only [stage6t12b2, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation58, table101p5_valid, table625p5_valid, table9901p5_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage6t12b3_valid : stage6t12b3.valid (10^6 * ((10^12-1)/9)) (5^3) = true := by
  simp only [stage6t12b3, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation45, relation55, table101p5_valid, table11p5_valid, table125p5_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage6t12b4_valid : stage6t12b4.valid (10^6 * ((10^12-1)/9)) (5^4) = true := by
  simp only [stage6t12b4, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t12b0_valid : stage8t12b0.valid (10^8 * ((10^12-1)/9)) (5^0) = true := by
  simp only [stage8t12b0, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t12b1_valid : stage8t12b1.valid (10^8 * ((10^12-1)/9)) (5^1) = true := by
  simp only [stage8t12b1, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t12b2_valid : stage8t12b2.valid (10^8 * ((10^12-1)/9)) (5^2) = true := by
  simp only [stage8t12b2, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t12b3_valid : stage8t12b3.valid (10^8 * ((10^12-1)/9)) (5^3) = true := by
  simp only [stage8t12b3, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t12b4_valid : stage8t12b4.valid (10^8 * ((10^12-1)/9)) (5^4) = true := by
  simp only [stage8t12b4, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t24b0_valid : stage8t24b0.valid (10^8 * ((10^24-1)/9)) (5^0) = true := by
  simp only [stage8t24b0, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t24b1_valid : stage8t24b1.valid (10^8 * ((10^24-1)/9)) (5^1) = true := by
  simp only [stage8t24b1, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation17, relation25, relation29, relation41, relation8, table11p2_valid, table137p2_valid, table256p2_valid, table37p3_valid, table5p2_valid, table73p2_valid, table73p3_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t24b2_valid : stage8t24b2.valid (10^8 * ((10^24-1)/9)) (5^2) = true := by
  simp only [stage8t24b2, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation41, relation8, table256p2_valid, table37p3_valid, table5p2_valid, table73p2_valid, table73p3_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t24b3_valid : stage8t24b3.valid (10^8 * ((10^24-1)/9)) (5^3) = true := by
  simp only [stage8t24b3, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t24b4_valid : stage8t24b4.valid (10^8 * ((10^24-1)/9)) (5^4) = true := by
  simp only [stage8t24b4, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t48b0_valid : stage8t48b0.valid (10^8 * ((10^48-1)/9)) (5^0) = true := by
  simp only [stage8t48b0, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t48b1_valid : stage8t48b1.valid (10^8 * ((10^48-1)/9)) (5^1) = true := by
  simp only [stage8t48b1, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation22, relation35, relation7, table17p2_valid, table256p2_valid, table5p2_valid, table73p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t48b2_valid : stage8t48b2.valid (10^8 * ((10^48-1)/9)) (5^2) = true := by
  simp only [stage8t48b2, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation35, relation7, table17p2_valid, table256p2_valid, table5p2_valid, table73p2_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t48b3_valid : stage8t48b3.valid (10^8 * ((10^48-1)/9)) (5^3) = true := by
  simp only [stage8t48b3, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t48b4_valid : stage8t48b4.valid (10^8 * ((10^48-1)/9)) (5^4) = true := by
  simp only [stage8t48b4, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t96b0_valid : stage8t96b0.valid (10^8 * ((10^96-1)/9)) (5^0) = true := by
  simp only [stage8t96b0, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t96b1_valid : stage8t96b1.valid (10^8 * ((10^96-1)/9)) (5^1) = true := by
  simp only [stage8t96b1, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation21, relation23, relation42, relation43, relation5, relation6, table17p2_valid, table256p2_valid, table353p11_valid, table353p2_valid, table449p2_valid, table5p2_valid, table641p2_valid, table97p2_valid, table9901p11_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t96b2_valid : stage8t96b2.valid (10^8 * ((10^96-1)/9)) (5^2) = true := by
  simp only [stage8t96b2, StageFilter.valid, List.all_nil, List.all_cons, LinearTest.valid, relation21, relation40, relation5, table17p2_valid, table256p2_valid, table353p2_valid, table37p3_valid, table449p2_valid, table5p2_valid, table97p3_valid]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t96b3_valid : stage8t96b3.valid (10^8 * ((10^96-1)/9)) (5^3) = true := by
  simp only [stage8t96b3, StageFilter.valid, List.all_nil]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma stage8t96b4_valid : stage8t96b4.valid (10^8 * ((10^96-1)/9)) (5^4) = true := by
  simp only [stage8t96b4, StageFilter.valid, List.all_nil]
  decide +kernel

end FiveFilter

namespace OMA.S_oeis_a371561.Sieve

open FiveFilter

lemma steps_ok (b : ℕ) (hb : b ≤ 4) : Steps ⟨0,1⟩ (stages b) := by
  interval_cases b <;> norm_num [stages, Steps]

lemma bounds_ok (b : ℕ) (hb : b ≤ 4) (s : Stage) (hs : s ∈ stages b) : b < s.k ∧ s.k ≤ 8 := by
  have h : (stages b).all (fun t => decide (b < t.k ∧ t.k ≤ 8)) = true := by
    interval_cases b <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h s hs)

lemma filters_ok (b : ℕ) (hb : b ≤ 4) (s : Stage) (hs : s ∈ stages b) :
    (filterFor b s).valid s.modulus (5^b) = true := by
  have h : (stages b).all (fun u => (filterFor b u).valid u.modulus (5^b)) = true := by
    interval_cases b
    · change (stage2t1b0.valid (10^2*((10^1-1)/9)) (5^0) && (stage2t3b0.valid (10^2*((10^3-1)/9)) (5^0) && (stage3t3b0.valid (10^3*((10^3-1)/9)) (5^0) && (stage3t6b0.valid (10^3*((10^6-1)/9)) (5^0) && (stage4t6b0.valid (10^4*((10^6-1)/9)) (5^0) && (stage4t12b0.valid (10^4*((10^12-1)/9)) (5^0) && (stage6t12b0.valid (10^6*((10^12-1)/9)) (5^0) && (stage8t12b0.valid (10^8*((10^12-1)/9)) (5^0) && (stage8t24b0.valid (10^8*((10^24-1)/9)) (5^0) && (stage8t48b0.valid (10^8*((10^48-1)/9)) (5^0) && (stage8t96b0.valid (10^8*((10^96-1)/9)) (5^0) && true))))))))))) = true
      rw [stage2t1b0_valid, stage2t3b0_valid, stage3t3b0_valid, stage3t6b0_valid, stage4t6b0_valid, stage4t12b0_valid, stage6t12b0_valid, stage8t12b0_valid, stage8t24b0_valid, stage8t48b0_valid, stage8t96b0_valid]
      rfl
    · change (stage2t1b1.valid (10^2*((10^1-1)/9)) (5^1) && (stage2t3b1.valid (10^2*((10^3-1)/9)) (5^1) && (stage3t3b1.valid (10^3*((10^3-1)/9)) (5^1) && (stage3t6b1.valid (10^3*((10^6-1)/9)) (5^1) && (stage4t6b1.valid (10^4*((10^6-1)/9)) (5^1) && (stage4t12b1.valid (10^4*((10^12-1)/9)) (5^1) && (stage6t12b1.valid (10^6*((10^12-1)/9)) (5^1) && (stage8t12b1.valid (10^8*((10^12-1)/9)) (5^1) && (stage8t24b1.valid (10^8*((10^24-1)/9)) (5^1) && (stage8t48b1.valid (10^8*((10^48-1)/9)) (5^1) && (stage8t96b1.valid (10^8*((10^96-1)/9)) (5^1) && true))))))))))) = true
      rw [stage2t1b1_valid, stage2t3b1_valid, stage3t3b1_valid, stage3t6b1_valid, stage4t6b1_valid, stage4t12b1_valid, stage6t12b1_valid, stage8t12b1_valid, stage8t24b1_valid, stage8t48b1_valid, stage8t96b1_valid]
      rfl
    · change (stage3t1b2.valid (10^3*((10^1-1)/9)) (5^2) && (stage3t3b2.valid (10^3*((10^3-1)/9)) (5^2) && (stage3t3b2.valid (10^3*((10^3-1)/9)) (5^2) && (stage3t6b2.valid (10^3*((10^6-1)/9)) (5^2) && (stage4t6b2.valid (10^4*((10^6-1)/9)) (5^2) && (stage4t12b2.valid (10^4*((10^12-1)/9)) (5^2) && (stage6t12b2.valid (10^6*((10^12-1)/9)) (5^2) && (stage8t12b2.valid (10^8*((10^12-1)/9)) (5^2) && (stage8t24b2.valid (10^8*((10^24-1)/9)) (5^2) && (stage8t48b2.valid (10^8*((10^48-1)/9)) (5^2) && (stage8t96b2.valid (10^8*((10^96-1)/9)) (5^2) && true))))))))))) = true
      rw [stage3t1b2_valid, stage3t3b2_valid, stage3t6b2_valid, stage4t6b2_valid, stage4t12b2_valid, stage6t12b2_valid, stage8t12b2_valid, stage8t24b2_valid, stage8t48b2_valid, stage8t96b2_valid]
      rfl
    · change (stage4t1b3.valid (10^4*((10^1-1)/9)) (5^3) && (stage4t3b3.valid (10^4*((10^3-1)/9)) (5^3) && (stage4t3b3.valid (10^4*((10^3-1)/9)) (5^3) && (stage4t6b3.valid (10^4*((10^6-1)/9)) (5^3) && (stage4t6b3.valid (10^4*((10^6-1)/9)) (5^3) && (stage4t12b3.valid (10^4*((10^12-1)/9)) (5^3) && (stage6t12b3.valid (10^6*((10^12-1)/9)) (5^3) && (stage8t12b3.valid (10^8*((10^12-1)/9)) (5^3) && (stage8t24b3.valid (10^8*((10^24-1)/9)) (5^3) && (stage8t48b3.valid (10^8*((10^48-1)/9)) (5^3) && (stage8t96b3.valid (10^8*((10^96-1)/9)) (5^3) && true))))))))))) = true
      rw [stage4t1b3_valid, stage4t3b3_valid, stage4t6b3_valid, stage4t12b3_valid, stage6t12b3_valid, stage8t12b3_valid, stage8t24b3_valid, stage8t48b3_valid, stage8t96b3_valid]
      rfl
    · change (stage5t1b4.valid (10^5*((10^1-1)/9)) (5^4) && (stage5t3b4.valid (10^5*((10^3-1)/9)) (5^4) && (stage5t3b4.valid (10^5*((10^3-1)/9)) (5^4) && (stage5t6b4.valid (10^5*((10^6-1)/9)) (5^4) && (stage5t6b4.valid (10^5*((10^6-1)/9)) (5^4) && (stage5t12b4.valid (10^5*((10^12-1)/9)) (5^4) && (stage6t12b4.valid (10^6*((10^12-1)/9)) (5^4) && (stage8t12b4.valid (10^8*((10^12-1)/9)) (5^4) && (stage8t24b4.valid (10^8*((10^24-1)/9)) (5^4) && (stage8t48b4.valid (10^8*((10^48-1)/9)) (5^4) && (stage8t96b4.valid (10^8*((10^96-1)/9)) (5^4) && true))))))))))) = true
      rw [stage5t1b4_valid, stage5t3b4_valid, stage5t6b4_valid, stage5t12b4_valid, stage6t12b4_valid, stage8t12b4_valid, stage8t24b4_valid, stage8t48b4_valid, stage8t96b4_valid]
      rfl
  exact List.all_eq_true.mp h _ hs

lemma sound_all (a b c : ℕ) (hlarge : 10^7 ≤ 3^a*5^b*7^c)
    (hb : b ≤ 4) (s : Stage) (hs : s ∈ stages b) (r : ℕ)
    (hr : 3^a*5^b*7^c ≡ r [MOD s.modulus]) (ds : List ℕ) : accepts b ds s r = true := by
  have eq : 3^a*5^b*7^c = 5^b*(3^a*7^c) := by ac_rfl
  rw [eq] at hlarge hr
  have hd : 5^b < 10000000 := by
    calc 5^b ≤ 5^4 := Nat.pow_le_pow_right (by decide) hb
         _ < 10000000 := by decide
  exact StageFilter.sound (by positivity) hd hlarge hr (filters_ok b hb s hs)

end OMA.S_oeis_a371561.Sieve

namespace OMA.S_oeis_a371561.Sieve

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust0 : (List.range 5).all (fun b => let ds : List ℕ := [5]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust1 : (List.range 5).all (fun b => let ds : List ℕ := [3, 5]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust2 : (List.range 5).all (fun b => let ds : List ℕ := [5, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust3 : (List.range 5).all (fun b => let ds : List ℕ := [3, 5, 5]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust4 : (List.range 5).all (fun b => let ds : List ℕ := [3, 3, 3, 5]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust5 : (List.range 5).all (fun b => let ds : List ℕ := [9, 3, 5]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust6 : (List.range 5).all (fun b => let ds : List ℕ := [5, 5, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust7 : (List.range 5).all (fun b => let ds : List ℕ := [3, 3, 5, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust8 : (List.range 5).all (fun b => let ds : List ℕ := [9, 5, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust9 : (List.range 5).all (fun b => let ds : List ℕ := [3, 3, 5, 5, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust10 : (List.range 5).all (fun b => let ds : List ℕ := [9, 5, 5, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust11 : (List.range 5).all (fun b => let ds : List ℕ := [5, 7, 7, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust12 : (List.range 5).all (fun b => let ds : List ℕ := [3, 3, 3, 5, 5, 5]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust13 : (List.range 5).all (fun b => let ds : List ℕ := [9, 3, 5, 5, 5]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust14 : (List.range 5).all (fun b => let ds : List ℕ := [3, 3, 3, 3, 3, 5, 7, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust15 : (List.range 5).all (fun b => let ds : List ℕ := [9, 3, 3, 3, 5, 7, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust16 : (List.range 5).all (fun b => let ds : List ℕ := [9, 9, 3, 5, 7, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust17 : (List.range 5).all (fun b => let ds : List ℕ := [3, 3, 5, 5, 7, 7, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma exhaust18 : (List.range 5).all (fun b => let ds : List ℕ := [9, 5, 5, 7, 7, 7]
    (tailShape b ds).length + b != ds.length || !search (accepts b ds) b
      (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape b ds))) = true := by
  decide +kernel

/- Combine the checked finite searches for all possible input digit multisets. -/
lemma closed_all (b : ℕ) (hb : b ≤ 4) (ds : List ℕ) (hd : ds ∈ digitShapes)
    (hlen : (tailShape b ds).length + b = ds.length) :
    search (accepts b ds) b (forbiddenDigit b) (fixedValue b) (stages b) ⟨0,1⟩
      (firstAxes 1 (0 :: tailShape b ds)) = false := by
  have tab : digitShapes.all (fun l => (List.range 5).all (fun j =>
      (tailShape j l).length+j != l.length || !search (accepts j l) j (forbiddenDigit j)
        (fixedValue j) (stages j) ⟨0,1⟩ (firstAxes 1 (0 :: tailShape j l)))) = true := by
    simp only [digitShapes, List.all_cons, List.all_nil, exhaust0, exhaust1, exhaust2, exhaust3, exhaust4, exhaust5, exhaust6, exhaust7, exhaust8, exhaust9, exhaust10, exhaust11, exhaust12, exhaust13, exhaust14, exhaust15, exhaust16, exhaust17, exhaust18, Bool.and_self]
  have he := List.all_eq_true.mp (List.all_eq_true.mp tab ds hd) b (List.mem_range.mpr (by omega))
  simpa only [hlen, bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] using he

end OMA.S_oeis_a371561.Sieve

open OMA.S_oeis_a371561 OMA.S_oeis_a371561.Sieve

theorem OMA.solution : type_of% @OMA.S_oeis_a371561.main := by
  apply catalogue_conclusion
  apply exclude_of_search stages accepts steps_ok bounds_ok _ closed_all
  exact fun a b c hlarge ds _ hb _ s hs r hr => sound_all a b c hlarge hb s hs r hr ds
