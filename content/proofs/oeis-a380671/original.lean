import OMAStatements.S_oeis_a380671

/-!
# oeis-a380671

Shortened from the previously accepted proof by removing declarations it does not use.
-/
namespace GreedyDigits
open OMA.S_oeis_a380671
private theorem common {i m k j : ℕ} (hi : 10^k ≤ i) (hm : 10^j ≤ m)
    (he : i/10^k%10=m/10^j%10) : share i m := by
  have hk := Nat.lt_pow_self (n:=k) (show 1 < 10 by decide)
  have hj := Nat.lt_pow_self (n:=j) (show 1 < 10 by decide)
  exact ⟨⟨k,by omega⟩,⟨j,by omega⟩,hi,hm,he⟩

private def testRow (m t : ℕ) := 1+m*10^(t+1)

private lemma trial (m t : ℕ) (hm : 0 < m) : eligible m (testRow m t) := by
  have H : 1 < 10^(t+1) := one_lt_pow₀ (by decide) (by omega)
  have w := Nat.mul_le_mul_right (10^(t+1)) hm
  simp only [Nat.one_mul] at w
  refine ⟨by unfold testRow; omega,(Nat.coprime_add_mul_left_right _ _ _).2 (by simp),?_⟩
  apply common (k:=0) (j:=t+1) (by simp; omega) (by unfold testRow; omega)
  simp [testRow,Nat.add_mul_div_right,_root_.pow_pos (show 0 < 10 by decide),
    Nat.div_eq_of_lt H]

private theorem admissible_exists (n : ℕ) (hn : 0 < n) (l : List ℕ) :
    ∃ m, eligible n m ∧ m ∉ l := by
  refine ⟨testRow n l.sum,trial _ _ hn,?_⟩
  intro h
  have u := List.le_sum_of_mem h
  have v := Nat.lt_pow_self (n:=l.sum+1) (show 1 < 10 by decide)
  have w := Nat.mul_le_mul_right (10^(l.sum+1)) hn
  simp [testRow] at u
  omega

private theorem history (m t : ℕ) : m∈used t ↔ ∃j, 0 < j ∧ j ≤ t ∧ a j=m := by
  induction t with
  | zero => simp [used]
  | succ t ih =>
    rw [used,List.mem_cons,ih]
    change m=a (t+1) ∨ _ ↔ _
    constructor
    · rintro (e|⟨j,hj,he,hv⟩)
      · exact ⟨t+1,by omega,by omega,e.symm⟩
      · exact ⟨j,hj,by omega,hv⟩
    · rintro ⟨j,hj,he,hv⟩
      by_cases f : j=t+1
      · exact Or.inl (f ▸ hv.symm)
      · exact Or.inr ⟨j,hj,by omega,hv⟩

private def unused (i m : ℕ) : Prop := ∀j, 0 < j → j < i → a j ≠ m

private theorem rule (i : ℕ) (hi : 0 < i) :
    IsLeast {m | eligible i m ∧ unused i m} (a i) := by
  obtain ⟨k,rfl⟩ : ∃k, i=k+1 := ⟨i-1,by omega⟩
  have e : {m | eligible (k+1) m ∧ unused (k+1) m} =
      {m | eligible (k+1) m ∧ m ∉ used k} := by
    ext m; simp [unused,history]
  rw [e]
  exact ⟨Nat.sInf_mem (admissible_exists _ hi _),fun _ hw => Nat.sInf_le hw⟩

private lemma positive {i} (h : 0 < i) : 0 < a i := (rule i h).1.1.1
private theorem inj : Function.Injective a := by
  intro i j e
  by_contra ne
  wlog h : i < j generalizing i j
  · exact this e.symm (Ne.symm ne) (by omega)
  by_cases hi : i=0
  · rw [hi] at e
    have H := positive (i:=j) (by omega)
    change 0=a j at e
    omega
  exact (rule j (by omega)).1.2 i (by omega) h e

private lemma early (i m : ℕ) (hi : 0 < i) (hm : eligible i m) (hf : unused i m)
    (hsmall : ∀y < m, ¬eligible i y) : a i=m := by
  have h := rule i hi
  have hle := h.2 ⟨hm,hf⟩
  by_contra ne
  exact (hsmall (a i) (by omega)) h.1.1

private lemma a1 : a 1=1 := by
  apply early 1 1 (by decide) (by unfold eligible share; decide) (by intro j hj h; omega)
  intro y hy h; have := h.1; omega

private lemma a3 : a 3=13 := by
  have a2 : a 2=21 := by
    apply early 2 21 (by decide) (by unfold eligible share; decide) ?_ ?_
    · intro j hj h; have : j=1 := by omega
      simp [this,a1]
    · intro y hy; interval_cases y <;> unfold eligible share <;> decide
  apply early 3 13 (by decide) (by unfold eligible share; decide) ?_ ?_
  · intro j hj h; interval_cases j <;> simp_all [a1]
  · intro y hy; interval_cases y <;> unfold eligible share <;> decide

/-- A decimal prefix shared by a whole interval. -/
private lemma blockDigit {M L e x : ℕ} (hL : L=10^e) (hm : 1 ≤ M)
    (lo : M*L ≤ x) (hi : x < (M+1)*L) : 10^e ≤ x ∧ x/10^e=M := by
  subst L
  have p : 0 < 10^e := by positivity
  have w := Nat.mul_le_mul_right (10^e) hm
  simp only [one_mul] at w
  refine ⟨by omega,?_⟩
  have l := (Nat.le_div_iff_mul_le p).2 lo
  have u := (Nat.div_lt_iff_lt_mul p).2 hi
  omega

private lemma barrier (B M e : ℕ) (big : 15 ≤ B) (hg : B+2 ≤ M)
    (space : M+B+2 < 10^e) (divisors : ∀d, 0 < d → d ≤ B+1 → d ∣ M) :
    ∃i, 0 < i ∧ i ≤ M*(10^e+1) ∧ B ≤ Nat.dist i (a i) := by
  let N := M*(10^e+1)
  have Nm : N=M*10^e+M := by dsimp [N]; ring
  have large : B+2 ≤ N := by omega
  have dvdN (d : ℕ) (h : 0 < d) (hd : d ≤ B+1) : d∣N :=
    dvd_trans (divisors d h hd) (dvd_mul_right M _)
  have evenN : 2∣N := dvdN 2 (by decide) (by omega)
  by_contra! H
  have bd (i : ℕ) (hi : 0 < i) (hu : i ≤ N) : Nat.dist i (a i) < B := H i hi hu
  let m := a N
  have cop : N.Coprime m := (rule N (by omega)).1.1.2.1
  have dm := bd N (by omega) le_rfl
  change Nat.dist N m < B at dm
  have neighbor : m+1=N ∨ m=N+1 := by
    unfold Nat.dist at dm
    have one {d : ℕ} (hd : d∣N) (hm : d∣m) : d=1 := Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd hd hm)
    rcases lt_trichotomy m N with h|h|h
    · have dvd := dvdN (N-m) (by omega) (by omega)
      have hm : N-m∣m := by
        exact (congrArg (fun t => N-m∣t) (show N-(N-m)=m by omega)).mp
          (Nat.dvd_sub dvd (dvd_refl _))
      have := one dvd hm
      omega
    · have := one (d:=N) (dvd_refl _) (h ▸ dvd_refl _)
      omega
    · have dvd := dvdN (m-N) (by omega) (by omega)
      have hsum : m=N+(m-N) := by omega
      have hm := (congrArg (fun t => m-N∣t) hsum.symm).mp (Nat.dvd_add dvd (dvd_refl _))
      have := one dvd hm
      omega
  have before (i : ℕ) (hi : 0 < i) (hu : i < N) (he : 2∣i) : a i < m := by
    have hb := bd i hi (by omega)
    unfold Nat.dist at hb
    by_cases far : i+B ≤ m
    · omega
    have diff : i < m := by omega
    have md := dvdN (m-i) (by omega) (by omega)
    have gc : i.Coprime m := by
      have d := Nat.dvd_sub (Nat.gcd_dvd_right i m) (Nat.gcd_dvd_left i m)
      exact Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans d md) (Nat.gcd_dvd_right i m))
    have shared (j : ℕ) (l : N ≤ j+B+1) (u : j ≤ N+1) :
        10^e ≤ j ∧ j/10^e=M := by
      apply blockDigit (M:=M) (L:=10^e) rfl (by omega) (by omega)
      rw [add_mul,one_mul]; omega
    have h1 := shared i (by omega) (by omega)
    have h2 := shared m (by omega) (by omega)
    have s : share i m := common h1.1 h2.1 (by rw [h1.2,h2.2])
    have hu' : unused i m := by
      intro j _ hj hv
      have := inj hv
      omega
    have H' := (rule i hi).2 ⟨⟨by omega,gc,s⟩,hu'⟩
    have ne : a i≠m := fun hv => (by omega : i≠N) (inj hv)
    omega
  let row (k : ℕ) := if k=0 then 1 else if k=1 then 3 else 2*(k-1)
  have rows_inj : Function.Injective row := by
    intro p q eq; dsimp [row] at eq; split_ifs at eq <;> omega
  have imageBounds (k : ℕ) (hk : k ≤ N/2) :
      a (row k)%2=1 ∧ a (row k) < N+1 := by
    by_cases h0 : k=0
    · simp [row,h0,a1]; omega
    by_cases h1 : k=1
    · simp [row,h1,a3]; omega
    have hr : row k=2*(k-1) := by simp [row,h0,h1]
    have even : 2∣row k := ⟨k-1,hr⟩
    have rp : 0 < row k := by omega
    have step := before (row k) rp (by omega) even
    have oddP : a (row k)%2=1 := by
      by_contra ne
      exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) even (by omega))
        (rule (row k) rp).1.1.2.1
    exact ⟨oddP,by omega⟩
  let f : Fin (N/2+1) → Fin (N/2) := fun k =>
    ⟨a (row k)/2, by have := imageBounds k (by omega); omega⟩
  have fi : Function.Injective f := by
    intro k j eq
    have h1 := (imageBounds k (by omega)).1
    have h2 := (imageBounds j (by omega)).1
    have hv := congrArg Fin.val eq
    change a (row k)/2=a (row j)/2 at hv
    exact Fin.ext (rows_inj (inj (by omega)))
  have c := Fintype.card_le_of_injective f fi
  simp at c

theorem finite_counterexample : ∃i, 0 < i ∧ i ≤ cutoff ∧ 100 ≤ Nat.dist i (a i) := by
  apply barrier 100 (Nat.factorial 102) 200 (by decide) (Nat.self_le_factorial _)
    (by decide)
  intro d hd h; exact Nat.dvd_factorial hd (by omega)

theorem refutation : ¬ Statement := by
  intro claim
  obtain ⟨n,hn,_,hd⟩ := finite_counterexample
  exact (Nat.not_lt_of_ge hd) (claim.2 n hn)

end GreedyDigits

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380671.main) := GreedyDigits.refutation
