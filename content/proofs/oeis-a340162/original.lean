import OMAStatements.S_oeis_a340162

-- Credit: Robert Leshner (@rleshner)
namespace OMA.S_oeis_a340162

private abbrev w (n : ℕ) := n.bitIndices.length

private theorem digit (n : ℕ) : w n = w (n / 2) + n % 2 := by
  have h := Nat.mod_add_div n 2
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [e] at h ⊢
    conv_lhs => rw [show n = 2*(n/2) by omega]
    simp [w]
  · rw [e] at h ⊢
    conv_lhs => rw [show n = 2*(n/2)+1 by omega]
    simp [w]

private theorem splitWeight (k n : ℕ) :
    w n = w (n % 2^k) + w (n / 2^k) := by
  induction k generalizing n with
  | zero => simp [w, Nat.mod_one]
  | succ k ih =>
    have hp : 0 < 2^k := by positivity
    have hdiv : (n % (2^(k+1))) / 2 = (n/2) % 2^k := by
      rw [pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    have hmod : (n % (2^(k+1))) % 2 = n%2 := by
      rw [Nat.mod_mod_of_dvd]; simp [pow_succ]
    rw [digit n, ih (n/2), digit (n % 2^(k+1)), hdiv, hmod,
      Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 2]
    omega

private theorem wpos {n : ℕ} (hn : 0 < n) : 0 < w n := by
  by_contra! h
  have he : n.bitIndices = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have z := Nat.sum_map_two_pow_bitIndices n
  simp [he] at z
  omega

private def core (p x : ℕ) : Prop :=
  (p = 7 ∧ (x = 7 ∨ x = 19 ∨ x = 37)) ∨ ((p = 19 ∨ p = 37) ∧ x = 7)

-- A large odd x and its product both have a nonzero part above their seven
-- lowest bits. Weight three would leave at most two set low bits in each.
-- The second finite table rules this out. The first classifies small x.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private theorem odd_class {p x : ℕ} (hp : p=7 ∨ p=19 ∨ p=37) (hx : Odd x) :
    allowed p x ↔ core p x := by
  have hw : x%2=1 := Nat.odd_iff.mp hx
  by_cases small : x < 128
  · have tab : ∀ u : Fin 128, ∀ v : Fin 38,
        ((v:ℕ)=7 ∨ (v:ℕ)=19 ∨ (v:ℕ)=37) → (u:ℕ)%2=1 →
        (allowed v u ↔ core v u) := by unfold allowed core; decide +kernel
    exact tab ⟨x,small⟩ ⟨p,by omega⟩ hp hw
  · have tab : ∀ u : Fin 128, ∀ v : Fin 38,
        ((v:ℕ)=7 ∨ (v:ℕ)=19 ∨ (v:ℕ)=37) → (u:ℕ)%2=1 →
        2 < w u ∨ 2 < w ((v*u) % 128 : ℕ) := by decide +kernel
    constructor
    · rintro ⟨h1,h2⟩
      have t := tab ⟨x%128, Nat.mod_lt _ (by decide)⟩ ⟨p,by omega⟩ hp
        (by simpa [Nat.mod_mod_of_dvd _ (show 2 ∣ 128 by decide)] using hw)
      have e1 := splitWeight 7 x
      have e2 := splitWeight 7 (p*x)
      norm_num at e1 e2
      have a1 := wpos (n:=x/128) (by omega)
      have pbig : 128 ≤ p*x := by rcases hp with rfl|rfl|rfl <;> omega
      have a2 := wpos (n:=(p*x)/128) (by omega)
      change 2 < w (x%128) ∨ 2 < w ((p*(x%128))%128) at t
      rw [Nat.mul_mod_mod] at t
      change w x = 3 at h1
      change w (p*x) = 3 at h2
      omega
    · simp [core] at *; omega

private def val (b i : ℕ) := 2^i * b

private theorem allowed_val {p x : ℕ} (e i : ℕ) :
    allowed (val p e) (val x i) ↔ allowed p x := by
  simp [val, allowed, show (2^e*p)*(2^i*x) = 2^(e+i)*(p*x) by rw [pow_add]; ring]

private theorem classify {p x e : ℕ} (hp : p=7 ∨ p=19 ∨ p=37) :
    allowed (val p e) x ↔ ∃ b i, core p b ∧ x = val b i := by
  constructor
  · intro h
    have hn : x ≠ 0 := by rintro rfl; simp [allowed] at h
    obtain ⟨i,b,hb,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
    exact ⟨b,i,(odd_class hp hb).mp ((allowed_val e i).mp h),rfl⟩
  · rintro ⟨b,i,hb,rfl⟩
    have ho : Odd b := by rcases hb with ⟨_,rfl|rfl|rfl⟩|⟨_,rfl⟩ <;> decide
    exact (allowed_val e i).mpr ((odd_class hp ho).mpr hb)

private theorem uniqueVal {b c : ℕ} (hb : Odd b) (hc : Odd c) (i j : ℕ) :
    val b i = val c j ↔ i = j ∧ b = c := by
  constructor
  · intro eq
    have bc := congrArg (fun n : ℕ => ordCompl[2] n) eq
    simp only [val, Nat.ordCompl_pow_mul_of_not_dvd i Nat.prime_two hb.not_two_dvd_nat,
      Nat.ordCompl_pow_mul_of_not_dvd j Nat.prime_two hc.not_two_dvd_nat] at bc
    subst c
    exact ⟨(Nat.pow_right_inj (by decide : 1 < 2)).mp (mul_right_cancel₀ (show b ≠ 0 by rintro rfl; simp at hb) eq), rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

-- The used elements of each of the three disjoint doubling families form a prefix.
private def seen (i j k : ℕ) : Set ℕ :=
  {x | (∃ t < i, x = val 7 t) ∨ (∃ t < j, x = val 19 t) ∨ (∃ t < k, x = val 37 t)}

private theorem memFamily (b c n t : ℕ) (hb : Odd b) (hc : Odd c) :
    (∃ s < n, val b t = val c s) ↔ b=c ∧ t<n := by
  simp_rw [uniqueVal hb hc]
  aesop

private theorem mem7 (t i j k : ℕ) : val 7 t ∈ seen i j k ↔ t < i := by
  simp (disch := decide) [seen, memFamily]
private theorem mem19 (t i j k : ℕ) : val 19 t ∈ seen i j k ↔ t < j := by
  simp (disch := decide) [seen, memFamily]
private theorem mem37 (t i j k : ℕ) : val 37 t ∈ seen i j k ↔ t < k := by
  simp (disch := decide) [seen, memFamily]

private theorem fam_succ (x b i : ℕ) :
    (∃ t < i+1, x=val b t) ↔ x=val b i ∨ ∃ t < i, x=val b t := by
  simp [le_iff_lt_or_eq, or_and_right, exists_or, eq_comm, or_comm]

private theorem ins7 (i j k : ℕ) : insert (val 7 i) (seen i j k) = seen (i+1) j k := by
  ext x; simp only [Set.mem_insert_iff,seen,Set.mem_ofPred,fam_succ, or_assoc]
private theorem ins19 (i j k : ℕ) : insert (val 19 j) (seen i j k) = seen i (j+1) k := by
  ext x; simp only [Set.mem_insert_iff,seen,Set.mem_ofPred,fam_succ, or_assoc, or_left_comm]
private theorem ins37 (i j k : ℕ) : insert (val 37 k) (seen i j k) = seen i j (k+1) := by
  ext x; simp only [Set.mem_insert_iff,seen,Set.mem_ofPred,fam_succ, or_left_comm]

private theorem val_mono (b : ℕ) {i j : ℕ} (h : i ≤ j) : val b i ≤ val b j := by
  unfold val
  gcongr
  norm_num

private theorem take {p e b t i j k : ℕ} (hp : p=7 ∨ p=19 ∨ p=37)
    (hb : core p b) (new : val b t ∉ seen i j k)
    (h7 : core p 7 → val b t ≤ val 7 i)
    (h19 : core p 19 → val b t ≤ val 19 j)
    (h37 : core p 37 → val b t ≤ val 37 k) :
    step (seen i j k, val p e) = (insert (val b t) (seen i j k), val b t) := by
  have mem : val b t ∈ {x : ℕ | x ∉ seen i j k ∧ allowed (val p e) x} :=
    ⟨new,(classify hp).mpr ⟨b,t,hb,rfl⟩⟩
  have least : IsLeast {x : ℕ | x ∉ seen i j k ∧ allowed (val p e) x} (val b t) := by
    refine ⟨mem, ?_⟩
    rintro x ⟨fresh,ok⟩
    obtain ⟨c,u,hc,rfl⟩ := (classify hp).mp ok
    have cset : c=7 ∨ c=19 ∨ c=37 := by unfold core at hc; tauto
    rcases cset with rfl|rfl|rfl
    · exact (h7 hc).trans (val_mono 7 (by simpa [mem7] using fresh))
    · exact (h19 hc).trans (val_mono 19 (by simpa [mem19] using fresh))
    · exact (h37 hc).trans (val_mono 37 (by simpa [mem37] using fresh))
  change (insert (sInf _) _,sInf _) = _
  rw [least.csInf_eq]

private theorem only7 {p : ℕ} (hp : p=19 ∨ p=37) (e i j k : ℕ) :
    step (seen i j k, val p e) = (seen (i+1) j k, val 7 i) := by
  rw [take (b:=7) (t:=i) (Or.inr hp) (by unfold core; tauto)
    (by simp [mem7]) (by simp)
    (by unfold core; omega) (by unfold core; omega), ins7]

private theorem choose19 (e i j k : ℕ) (h7 : val 19 j ≤ val 7 i) (h37 : val 19 j ≤ val 37 k) :
    step (seen i j k, val 7 e) = (seen i (j+1) k, val 19 j) := by
  rw [take (b:=19) (t:=j) (Or.inl rfl) (by simp [core]) (by simp [mem19])
    (fun _ => h7) (by simp) (fun _ => h37), ins19]

private theorem choose37 (e i j k : ℕ) (h7 : val 37 k ≤ val 7 i) (h19 : val 37 k ≤ val 19 j) :
    step (seen i j k, val 7 e) = (seen i j (k+1), val 37 k) := by
  rw [take (b:=37) (t:=k) (Or.inl rfl) (by simp [core]) (by simp [mem37])
    (fun _ => h7) (fun _ => h19) (by simp), ins37]

private theorem base : state 1 = (seen 2 0 0, val 7 1) := by
  have start : state 0 = (seen 1 0 0, val 7 0) := by
    simp only [state, val, pow_zero, one_mul, Prod.mk.injEq, and_true]
    ext x
    simp [seen, val]
  rw [show state 1 = step (state 0) from rfl,start,
    take (b:=7) (t:=1) (Or.inl rfl) (by simp [core]) (by simp [mem7])
      (by intro; rfl) (by unfold core val; decide) (by unfold core val; decide), ins7]

private theorem bound19 (j : ℕ) : val 19 j ≤ val 7 (2*j+2) := by
  have h := val_mono 7 (show j+2 ≤ 2*j+2 by omega)
  apply le_trans _ h
  simp [val, pow_add]
  omega

private theorem bound37 (j : ℕ) : val 37 j ≤ val 7 (2*j+3) := by
  have h := val_mono 7 (show j+3 ≤ 2*j+3 by omega)
  apply le_trans _ h
  simp [val, pow_add]
  omega

-- After a seven-family term, the next unused 19- and 37-family terms
-- interleave. Each of these forces a return to the seven-family.
private theorem cycle (q : ℕ) :
    state (4*q+1) = (seen (2*q+2) q q, val 7 (2*q+1)) ∧
    state (4*q+2) = (seen (2*q+2) (q+1) q, val 19 q) ∧
    state (4*q+3) = (seen (2*q+3) (q+1) q, val 7 (2*q+2)) ∧
    state (4*q+4) = (seen (2*q+3) (q+1) (q+1), val 37 q) := by
  suffices build : ∀ q, state (4*q+1) = (seen (2*q+2) q q, val 7 (2*q+1)) →
      state (4*q+2) = (seen (2*q+2) (q+1) q, val 19 q) ∧
      state (4*q+3) = (seen (2*q+3) (q+1) q, val 7 (2*q+2)) ∧
      state (4*q+4) = (seen (2*q+3) (q+1) (q+1), val 37 q) by
    induction q with
    | zero => exact ⟨base,build 0 base⟩
    | succ q ih =>
      have h := congrArg step ih.2.2.2
      rw [only7 (Or.inr rfl)] at h
      change state (4*q+5) = _ at h
      have e : state (4*(q+1)+1) = (seen (2*(q+1)+2) (q+1) (q+1), val 7 (2*(q+1)+1)) := by
        simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using h
      exact ⟨e,build _ e⟩
  intro q h
  have a1 := congrArg step h
  rw [choose19 _ _ _ _ (bound19 q) (by unfold val; omega)] at a1
  change state (4*q+2) = _ at a1
  have a2 := congrArg step a1
  rw [only7 (Or.inl rfl)] at a2
  change state (4*q+3) = _ at a2
  have a3 := congrArg step a2
  rw [choose37 _ _ _ _ (bound37 q) (by simp [val,pow_succ]; omega)] at a3
  exact ⟨a1,a2,a3⟩

private theorem terms (q : ℕ) :
    a (4*q+2) = val 7 (2*q+1) ∧ a (4*q+3) = val 19 q ∧
    a (4*q+4) = val 7 (2*q+2) ∧ a (4*q+5) = val 37 q := by
  obtain ⟨h1,h2,h3,h4⟩ := cycle q
  exact ⟨congrArg Prod.snd h1, congrArg Prod.snd h2, congrArg Prod.snd h3, congrArg Prod.snd h4⟩

private theorem small (n : ℕ) (hn : n < 8) :
    (a n : ℤ) - 2*(a (n-2) : ℤ) - 2*(a (n-4) : ℤ) + 4*(a (n-6) : ℤ) = numerator n := by
  obtain ⟨h2,h3,h4,h5⟩ := terms 0
  obtain ⟨h6,h7,-,-⟩ := terms 1
  norm_num [val] at h2 h3 h4 h5 h6 h7
  have h0 : a 0 = 0 := rfl
  have h1 : a 1 = 7 := rfl
  interval_cases n <;> norm_num [numerator, h0,h1,h2,h3,h4,h5,h6,h7]

private theorem bigBlock (q r : ℕ) (hr : r<4) :
    (a (4*q+8+r) : ℤ) - 2*(a (4*q+6+r) : ℤ) - 2*(a (4*q+4+r) : ℤ) +
    4*(a (4*q+2+r) : ℤ) = 0 := by
  obtain ⟨a2,a3,a4,a5⟩ := terms q
  obtain ⟨a6,a7,a8,a9⟩ := terms (q+1)
  obtain ⟨a10,a11,-,-⟩ := terms (q+2)
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] at a6 a7 a8 a9 a10 a11
  interval_cases r <;> norm_num [Nat.add_assoc] at * <;>
    simp only [a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,val,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] <;> ring

theorem solved : ∀ n : ℕ, (a n : ℤ) - 2*(a (n-2) : ℤ) - 2*(a (n-4) : ℤ)
    + 4*(a (n-6) : ℤ) = numerator n := by
  intro n
  by_cases hn : n < 8
  · exact small n hn
  · let q := (n-8)/4
    let r := (n-8)%4
    have hr : r < 4 := Nat.mod_lt _ (by decide)
    have h := bigBlock q r hr
    have eq : n = 4*q+8+r := by dsimp [q,r]; omega
    have hnumer : numerator n = 0 := by
      obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (by omega : 8 ≤ n)
      rw [hm, Nat.add_comm]; rfl
    rw [hnumer, show n-2 = 4*q+6+r by omega, show n-4 = 4*q+4+r by omega,
      show n-6 = 4*q+2+r by omega, eq]
    exact h

end OMA.S_oeis_a340162

theorem OMA.solution : type_of% @OMA.S_oeis_a340162.main := OMA.S_oeis_a340162.solved
