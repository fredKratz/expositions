import OMAStatements.S_oeis_a282535

-- Credit: @rleshner

/- Invert the normalized operation by assigning distinct positive labels
   the multiplicities left after one occurrence of 1 is removed. -/
namespace InventorySmall

def F (M : Multiset ℕ) : Multiset ℕ := 1 ::ₘ M.toFinset.val.map (fun i => M.count i)

private def label (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun i => i.val + 1, fun _ _ h => Fin.ext (Nat.succ_inj.mp h)⟩

private def build (l : List ℕ) : Multiset ℕ :=
  (Finset.univ : Finset (Fin l.length)).val.bind (fun i => Multiset.replicate (l.get i) (label l.length i))

private theorem member (l : List ℕ) (hl : ∀ i ∈ l, 0 < i) {x : ℕ} :
    x ∈ build l ↔ ∃ i : Fin l.length, label l.length i = x := by
  simp only [build, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and, Multiset.mem_replicate]
  constructor
  · rintro ⟨i,_,h⟩; exact ⟨i,h.symm⟩
  · rintro ⟨i,h⟩; exact ⟨i, (hl _ (List.get_mem _ _)).ne', h.symm⟩

private theorem freq (l : List ℕ) (i : Fin l.length) : (build l).count (label l.length i) = l.get i := by
  rw [build, Multiset.count_bind]
  change ∑ j : Fin l.length, (Multiset.replicate (l.get j) (label l.length j)).count (label l.length i) = l.get i
  simp only [Multiset.count_replicate, Function.Embedding.apply_eq_iff_eq]
  simp

private theorem build_card (l : List ℕ) : (build l).card = l.sum := by
  rw [build, Multiset.card_bind]
  simp only [Function.comp_def, Multiset.card_replicate]
  rw [Fin.univ_val_map, List.ofFn_get]; rfl

theorem inverse (M : Multiset ℕ) (hpos : ∀ i ∈ M, 0 < i) (h1 : 1 ∈ M) (hcard : 4 ≤ M.card)
    (hsum : 6 ≤ M.sum) :
    ∃ N : Multiset ℕ, (∀ i ∈ N,0 < i) ∧ 1 ∈ N ∧ 4 ≤ N.card ∧ 6 ≤ N.sum ∧ F N = M := by
  classical
  let l := (M.erase 1).toList
  have hl : (l : Multiset ℕ) = M.erase 1 := Multiset.coe_toList _
  have hM : 1 ::ₘ (l : Multiset ℕ) = M := by simpa only [hl] using Multiset.cons_erase h1
  have hc := congrArg Multiset.card hM
  simp only [Multiset.card_cons, Multiset.coe_card] at hc
  have hs := congrArg Multiset.sum hM
  simp only [Multiset.sum_cons, Multiset.sum_coe] at hs
  have hp (i) (hi : i ∈ l) : 0 < i := hpos i (by rw [← hM]; exact Multiset.mem_cons_of_mem hi)
  have supp : (build l).toFinset = Finset.univ.map (label l.length) := by
    ext x; simp only [Multiset.mem_toFinset, member l hp, Finset.mem_map, Finset.mem_univ, true_and]
  have hsmall (i : ℕ) (hi : i<l.length) : i+1 ∈ build l :=
    (member l hp).mpr ⟨⟨i,hi⟩,rfl⟩
  have hsub : ({1,2,3} : Multiset ℕ) ≤ build l := by
    apply Multiset.le_iff_count.mpr
    intro a
    have hu (i : ℕ) (hi : i<3) : 1 ≤ (build l).count (i+1) :=
      Nat.succ_le_of_lt (Multiset.count_pos.mpr (hsmall i (by omega)))
    by_cases h : a=1 ∨ a=2 ∨ a=3
    · rcases h with rfl|rfl|rfl
      · simpa using hu 0 (by decide)
      · simpa using hu 1 (by decide)
      · simpa using hu 2 (by decide)
    · have h₁ : a ≠ 1 := by tauto
      have h₂ : a ≠ 2 := by tauto
      have h₃ : a ≠ 3 := by tauto
      simp [h₁,h₂,h₃]
  obtain ⟨t,ht⟩ := exists_add_of_le hsub
  refine ⟨build l, ?_, hsmall 0 (by omega), ?_, ?_, ?_⟩
  · intro i hi; obtain ⟨j,rfl⟩ := (member l hp).mp hi; exact Nat.succ_pos _
  · rw [build_card]; omega
  · rw [ht]; simp; omega
  · unfold F
    rw [supp, Finset.map_val, Multiset.map_map]
    have hf : (fun i => (build l).count i) ∘ (label l.length) = l.get := funext (freq l)
    rw [hf, Fin.univ_val_map, List.ofFn_get]; exact hM

end InventorySmall

namespace InventoryOrbit
open InventorySmall OMA.S_oeis_a282535

/-- A length-n multiset containing a large marker, small positive entries
and as many zeros as are needed to fill the remaining positions. -/
def pack (n d : ℕ) (M : Multiset ℕ) : Multiset ℕ :=
  Multiset.replicate (n-(M.card+1)) 0 + (d ::ₘ M)

def action (n : ℕ) (X : Multiset ℕ) := ((Finset.range n).val).map (fun i => X.count i)
def shape (n B : ℕ) (M X : Multiset ℕ) := ∃ d, B<d ∧ d<n ∧ X=pack n d M

theorem sum_single (s : Finset ℕ) (f : ℕ→ℕ) :
    (∑ i ∈ s, ({f i} : Multiset ℕ)) = s.val.map f := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi,Finset.insert_val_of_notMem hi,ih]

theorem shape_next {n B : ℕ} {M X : Multiset ℕ} (hx : shape n B M X)
    (hm : M.sum ≤ B) (hp : ∀ i ∈ M, 0 < i) (hn : B+M.card+1 < n) :
    shape n B (F M) (action n X) := by
  obtain ⟨d,hd,hdn,rfl⟩ := hx
  let z := n-(M.card+1)
  let S := insert 0 (insert d M.toFinset)
  let R := Finset.range n
  let X := pack n d M
  have zpos : 0<z := by dsimp [z]; omega
  have dpos : d≠0 := by omega
  have hm0 : 0 ∉ M := fun h => (hp 0 h).false
  have hmd : d ∉ M := fun h => (show d≤B from (Multiset.le_sum_of_mem h).trans hm).not_gt hd
  have hs0 : 0 ∉ insert d M.toFinset := by simp [Ne.symm dpos,hm0]
  have hsd : d ∉ M.toFinset := by simpa
  have sub : S ⊆ R := by
    intro i hi; simp only [S,Finset.mem_insert,Multiset.mem_toFinset] at hi
    rcases hi with rfl|rfl|h
    · exact Finset.mem_range.mpr (by omega)
    · exact Finset.mem_range.mpr hdn
    · exact Finset.mem_range.mpr (by have := (Multiset.le_sum_of_mem h).trans hm; omega)
  have count0 : X.count 0 = z := by simp [X,pack,z,Ne.symm dpos,hm0]
  have countd : X.count d = 1 := by simp [X,pack,Multiset.count_replicate,Ne.symm dpos,hmd]
  have countMem (i : ℕ) (hi : i ∈ M.toFinset) : X.count i=M.count i := by
    have hiM := Multiset.mem_toFinset.mp hi
    have hi0 : 0≠i := fun e => hm0 (e ▸ hiM)
    have hid : d≠i := fun e => hmd (e ▸ hiM)
    simp [X,pack,Multiset.count_replicate,hi0,Ne.symm hid]
  have countOut (i : ℕ) (hi : i ∉ S) : X.count i=0 := by
    simp only [S,Finset.mem_insert,Multiset.mem_toFinset,not_or] at hi
    simp [X,pack,Multiset.count_replicate,Ne.symm hi.1,hi.2.1,hi.2.2]
  have ordinary : (∑ i ∈ M.toFinset, ({X.count i} : Multiset ℕ)) =
      M.toFinset.val.map (fun i => M.count i) := by
    rw [← sum_single]
    exact Finset.sum_congr rfl fun i hi => by rw [countMem i hi]
  have included : (∑ i ∈ S, ({X.count i} : Multiset ℕ)) = z ::ₘ F M := by
    rw [show S = insert 0 (insert d M.toFinset) from rfl,
      Finset.sum_insert hs0, Finset.sum_insert hsd,count0,countd,ordinary]
    rfl
  have hcard : (R \ S).card = n - (F M).card - 1 := by
    rw [Finset.card_sdiff_of_subset sub]
    rw [show R.card=n by simp [R]]
    rw [show S=insert 0 (insert d M.toFinset) from rfl, Finset.card_insert_of_notMem hs0,
      Finset.card_insert_of_notMem hsd]
    have hc : (F M).card = M.toFinset.card+1 := by simp only [F,Multiset.card_cons,Multiset.card_map];rfl
    omega
  have omitted : (∑ i ∈ R \ S, ({X.count i} : Multiset ℕ)) =
      Multiset.replicate (n-((F M).card+1)) 0 := by
    have h := Finset.sum_congr (s₁:=R \ S) (s₂:=R \ S) rfl (fun i hi =>
      congrArg (fun j : ℕ => ({j} : Multiset ℕ)) (countOut i (Finset.mem_sdiff.mp hi).2))
    rw [h, sum_single,Multiset.map_const']
    rw [show (R \ S).val.card = (R \ S).card from rfl,hcard,Nat.sub_sub]
  refine ⟨z,by dsimp [z];omega, by dsimp [z];omega,?_⟩
  change R.val.map (fun i => X.count i) = _
  rw [← sum_single,← Finset.sum_sdiff sub,omitted,included]
  rfl

theorem describes (n : ℕ) (x : List ℕ) : (↑(describe n x) : Multiset ℕ) = action n (↑x) := by
  change (↑((List.range n).map (fun i => x.count i)) : Multiset ℕ) = _
  rw [← Multiset.map_coe, Multiset.coe_range]; simp [action]


private def seed : Multiset ℕ := Multiset.replicate 6 1
private def first : Multiset ℕ := {1,6}
private def second : Multiset ℕ := {1,1,1}
private def third : Multiset ℕ := {1,3}

private theorem shift {n B : ℕ} {M X : Multiset ℕ} (h : shape n B M X) (hb : 7 ≤ B)
    (hn : 2*B+2 < n) (hs : M = seed ∨ M=first ∨ M=second ∨ M=third) :
    shape n B (F M) (action n X) := by
  apply shape_next h
  · rcases hs with rfl|rfl|rfl|rfl <;> norm_num [seed,first,second,third] at * <;> omega
  · rcases hs with rfl|rfl|rfl|rfl <;> decide
  · rcases hs with rfl|rfl|rfl|rfl <;> norm_num [seed,first,second,third] at * <;> omega

private theorem one_count {n B : ℕ} {M X : Multiset ℕ} (h : shape n B M X) (hb : 6 ≤ B) :
    X.count 1=M.count 1 := by
  obtain ⟨d,hd,_,rfl⟩ := h
  have h1 : d ≠ 1 := by omega
  simp [pack,Multiset.count_replicate,Ne.symm h1]

/-- The six ones in the seed never reappear together once iteration starts. -/
private theorem never_returns {n B : ℕ} {X : Multiset ℕ} (h : shape n B seed X)
    (hb : 7 ≤ B) (hn : 2*B+2 < n) (p : ℕ) (hp : 0 < p) : (action n)^[p] X ≠ X := by
  have hb6 : 6 ≤ B := by omega
  have loop (t : ℕ) : shape n B first ((action n)^[t+1] X) ∨
      shape n B second ((action n)^[t+1] X) ∨ shape n B third ((action n)^[t+1] X) := by
    induction t with
    | zero =>
      exact Or.inl ((show F seed=first by decide) ▸ shift h hb hn (Or.inl rfl))
    | succ t ih =>
      rw [Function.iterate_succ_apply' (action n) (t+1)]
      rcases ih with h'|h'|h'
      · exact Or.inr (Or.inl ((show F first=second by decide) ▸ shift h' hb hn (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr ((show F second=third by decide) ▸ shift h' hb hn (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inl ((show F third=second by decide) ▸ shift h' hb hn (Or.inr (Or.inr (Or.inr rfl)))))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  intro e
  have c := one_count h hb6
  rcases loop t with h'|h'|h' <;> rw [e] at h' <;>
    have cc := (one_count h' hb6).symm.trans c <;> revert cc <;> decide

private def rich (M : Multiset ℕ) : Prop :=
  (∀ i ∈ M, 0 < i) ∧ 1 ∈ M ∧ 4 ≤ M.card ∧ 6 ≤ M.sum

private theorem ancestors (k : ℕ) :
    ∃ M : Multiset ℕ, F^[k] M = seed ∧ ∀ t ≤ k, rich (F^[t] M) := by
  induction k with
  | zero =>
    refine ⟨seed,rfl,?_⟩
    intro t ht
    obtain rfl : t=0 := by omega
    unfold rich
    decide
  | succ k ih =>
    obtain ⟨M,hm,hr⟩ := ih
    obtain ⟨hp,h1,hc,hs⟩ := hr 0 (Nat.zero_le _)
    obtain ⟨N,np,n1,nc,ns,hn⟩ := InventorySmall.inverse M hp h1 hc hs
    refine ⟨N,by rw [Function.iterate_succ_apply,hn,hm],?_⟩
    intro t ht
    cases t with
    | zero => exact ⟨np,n1,nc,ns⟩
    | succ t =>
      rw [Function.iterate_succ_apply,hn]
      exact hr t (by omega)

private theorem pack_admiss {n B d : ℕ} {M : Multiset ℕ} (hp : ∀ i ∈ M, 0 < i)
    (hs : M.sum ≤ B) (hc : M.card ≤ B) (hd : B < d) (hdn : d < n) (hn : 2*B+4 < n) :
    admissible n (pack n d M).toList := by
  have dpos : d≠0 := by omega
  have pos : 0<n-(M.card+1) := by omega
  have hmem : (pack n d M).toFinset = insert 0 (insert d M.toFinset) := by
    ext i
    simp only [pack,Multiset.mem_toFinset,Multiset.mem_add,Multiset.mem_replicate,Multiset.mem_cons,Finset.mem_insert]
    have hn0 : n-(M.card+1) ≠ 0 := by omega
    tauto
  have h0 : 0 ∉ insert d M.toFinset := by
    simp [Ne.symm dpos,show 0 ∉ M from fun h => (hp 0 h).false]
  have hd' : d ∉ M.toFinset := fun h =>
    (show d ≤ B from (Multiset.le_sum_of_mem (Multiset.mem_toFinset.mp h)).trans hs).not_gt hd
  constructor
  · rw [← Multiset.coe_card,Multiset.coe_toList]; simp [pack]; omega
  constructor
  · intro i hi
    have hi' : i ∈ (pack n d M).toFinset := by simpa using hi
    rw [hmem] at hi'
    simp only [Finset.mem_insert,Multiset.mem_toFinset] at hi'
    rcases hi' with rfl|rfl|h <;> first | omega | exact (lt_of_le_of_lt ((Multiset.le_sum_of_mem h).trans hs) (by omega))
  · rw [← List.toFinset_coe,Multiset.coe_toList,hmem,Finset.card_insert_of_notMem h0,
      Finset.card_insert_of_notMem hd']
    have := M.toFinset_card_le
    omega


theorem solve (k : ℕ) : ∃ n ≥ 4, ∃ x : List ℕ, admissible n x ∧
    ∀ t < k, ∀ p > 0, (describe n)^[t+p] x ≠ (describe n)^[t] x := by
  obtain ⟨M,back,good⟩ := ancestors k
  let size (t : ℕ) := (F^[t] M).sum + (F^[t] M).card
  let B := 7 + (Finset.range (k+1)).sup size
  let n := 3*B+8
  have hb : 7 ≤ B := by dsimp [B];omega
  have big : 2*B+4 < n := by dsimp [n];omega
  have htB (t : ℕ) (ht : t ≤ k) : (F^[t] M).sum+(F^[t] M).card ≤ B := by
    have h := Finset.le_sup (f:=size) (Finset.mem_range.mpr (show t<k+1 by omega))
    exact h.trans (show (Finset.range (k+1)).sup size ≤ B by dsimp [B];omega)
  let d := B+1
  let X := pack n d M
  have dx : d<n := by dsimp [d];omega
  have initial : shape n B M X := ⟨d,by dsimp [d];omega,dx,rfl⟩
  have sim (t : ℕ) (ht : t ≤ k) : shape n B (F^[t] M) ((action n)^[t] X) := by
    induction t with
    | zero => exact initial
    | succ t ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      have h := htB t (by omega)
      exact shape_next (ih (by omega)) (by omega) (good t (by omega)).1 (by omega)
  have hk := sim k le_rfl
  rw [back] at hk
  have bs : M.sum+M.card ≤ B := htB 0 (by omega)
  refine ⟨n,by omega,X.toList,pack_admiss (good 0 (by omega)).1 (by omega) (by omega)
    (show B<d by dsimp [d];omega) dx big,?_⟩
  intro t ht p hp hloop
  have semi : Function.Semiconj (fun x : List ℕ => (x : Multiset ℕ)) (describe n) (action n) :=
    describes n
  have h1 := congrArg (fun x : List ℕ => (↑x : Multiset ℕ)) hloop
  change (↑((describe n)^[t+p] X.toList) : Multiset ℕ) = ↑((describe n)^[t] X.toList) at h1
  have transport (j : ℕ) : (↑((describe n)^[j] X.toList) : Multiset ℕ) = (action n)^[j] X := by
    simpa only [Multiset.coe_toList] using semi.iterate_right j X.toList
  rw [transport,transport] at h1
  have h2 := congrArg ((action n)^[k-t]) h1
  simp only [← Function.iterate_add_apply] at h2
  have same : (action n)^[p] ((action n)^[k] X) = (action n)^[k] X := by
    rw [← Function.iterate_add_apply]
    convert h2 using 2 <;> omega
  exact never_returns hk hb (by omega) p hp same

end InventoryOrbit

theorem OMA.solution : type_of% @OMA.S_oeis_a282535.main := by
  intro M _
  exact InventoryOrbit.solve M
