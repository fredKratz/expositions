import OMAStatements.S_mo_207078

open OMA.S_mo_207078

lemma mo207078_inf_fil {V : Type} [AddCommGroup V] [Module ℂ V] (H : ℤ → Submodule ℂ V)
    (hI : iSupIndep H) (p : ℤ) (x : V)
    (h1 : x ∈ ⨆ a ∈ Set.Ici p, H a) (h2 : x ∈ ⨆ a ∈ Set.Iic p, H a) : x ∈ H p := by
  have hF : (⨆ a ∈ Set.Ici p, H a) = H p ⊔ ⨆ a ∈ Set.Ioi p, H a := by
    apply le_antisymm
    · refine iSup₂_le fun a ha => ?_
      rcases eq_or_lt_of_le (Set.mem_Ici.1 ha) with h | h
      · subst h
        exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le a h le_rfl)
    · exact sup_le (le_iSup₂_of_le p (Set.mem_Ici.2 le_rfl) le_rfl)
        (iSup₂_mono' fun a ha => ⟨a, Set.mem_Ici.2 (le_of_lt ha), le_rfl⟩)
  have hG : (⨆ a ∈ Set.Iic p, H a) = H p ⊔ ⨆ a ∈ Set.Iio p, H a := by
    apply le_antisymm
    · refine iSup₂_le fun a ha => ?_
      rcases eq_or_lt_of_le (Set.mem_Iic.1 ha) with h | h
      · subst h
        exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le a h le_rfl)
    · exact sup_le (le_iSup₂_of_le p (Set.mem_Iic.2 le_rfl) le_rfl)
        (iSup₂_mono' fun a ha => ⟨a, Set.mem_Iic.2 (le_of_lt ha), le_rfl⟩)
  rw [hF] at h1
  rw [hG] at h2
  obtain ⟨a, ha, f, hf, rfl⟩ := Submodule.mem_sup.1 h1
  obtain ⟨b, hb, g, hg, hab⟩ := Submodule.mem_sup.1 h2
  have hdis := hI.disjoint_biSup (x := p) (y := {j | j ≠ p}) (by simp)
  have hFle : (⨆ a ∈ Set.Ioi p, H a) ≤ ⨆ i ∈ {j | j ≠ p}, H i :=
    iSup₂_mono' fun a ha => ⟨a, ne_of_gt ha, le_rfl⟩
  have hGle : (⨆ a ∈ Set.Iio p, H a) ≤ ⨆ i ∈ {j | j ≠ p}, H i :=
    iSup₂_mono' fun a ha => ⟨a, ne_of_lt ha, le_rfl⟩
  have hd : a - b ∈ H p ⊓ ⨆ i ∈ {j | j ≠ p}, H i := by
    refine ⟨Submodule.sub_mem _ ha hb, ?_⟩
    have : a - b = g - f := by
      rw [sub_eq_sub_iff_add_eq_add, ← hab, add_comm]
    rw [this]
    exact Submodule.sub_mem _ (hGle hg) (hFle hf)
  have h0 : a - b = 0 := by
    have := (Submodule.disjoint_def.1 hdis) _ hd.1 hd.2
    exact this
  have hab' : a = b := sub_eq_zero.1 h0
  subst hab'
  have hfg : f = g := by
    exact (add_left_cancel hab).symm
  subst hfg
  have hdis2 : Disjoint (⨆ a ∈ Set.Ioi p, H a) (⨆ a ∈ Set.Iio p, H a) :=
    hI.disjoint_biSup_biSup (Set.disjoint_left.2 fun a ha hb =>
      lt_asymm (Set.mem_Ioi.1 ha) (Set.mem_Iio.1 hb))
  have hf0 : f = 0 := (Submodule.disjoint_def.1 hdis2) _ hf hg
  rw [hf0, add_zero]
  exact ha

lemma mo207078_conj {V : Type} [AddCommGroup V] [Module ℂ V] (k : ℤ)
    (c : V →ₛₗ[starRingEnd ℂ] V) (H : ℤ → Submodule ℂ V)
    (hc : ∀ p, ∀ v ∈ H p, c v ∈ H (k - p)) (q : ℤ) (w : V)
    (hw : w ∈ ⨆ b ∈ Set.Ici q, H b) : c w ∈ ⨆ a ∈ Set.Iic (k - q), H a := by
  refine Submodule.iSup_induction _ (motive := fun w => c w ∈ ⨆ a ∈ Set.Iic (k - q), H a) hw
    ?_ ?_ ?_
  · intro b x hx
    refine Submodule.iSup_induction _
      (motive := fun w => c w ∈ ⨆ a ∈ Set.Iic (k - q), H a) hx ?_ ?_ ?_
    · intro hb y hy
      exact Submodule.mem_iSup_of_mem (k - b)
        (Submodule.mem_iSup_of_mem (Set.mem_Iic.2 (by have := Set.mem_Ici.1 hb; omega)) (hc b y hy))
    · simp
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

theorem OMA.solution : type_of% @OMA.S_mo_207078.main := by
  intro V _ _ _ k c hc2 Q T hTc hTQ hunip H hH hflat hmono
  have hz : (0 : ℝ) < Complex.I.im := by simp
  have hz1 : (0 : ℝ) < (Complex.I + 1).im := by simp
  obtain ⟨hint, hcH, -, -, hpos⟩ := hH Complex.I hz
  have hI : iSupIndep (H Complex.I) := hint.submodule_iSupIndep
  have hTF : ∀ p, ∀ x ∈ Fil (H Complex.I) p, T x ∈ Fil (H Complex.I) p := by
    intro p x hx
    have h1 := hmono Complex.I hz p
    rw [hflat _ _ hz1 hz p] at h1
    rw [h1]
    exact Submodule.mem_map_of_mem hx
  have hstab : ∀ p, ∀ x ∈ H Complex.I p, T x ∈ H Complex.I p := by
    intro p x hx
    have hxF : x ∈ Fil (H Complex.I) p := Submodule.mem_iSup_of_mem p
      (Submodule.mem_iSup_of_mem (Set.mem_Ici.2 le_rfl) hx)
    have h1 : T x ∈ ⨆ a ∈ Set.Ici p, H Complex.I a := hTF p x hxF
    have hcx : c x ∈ Fil (H Complex.I) (k - p) := Submodule.mem_iSup_of_mem (k - p)
      (Submodule.mem_iSup_of_mem (Set.mem_Ici.2 le_rfl) (hcH p x hx))
    have h2 := hTF (k - p) _ hcx
    rw [hTc] at h2
    have h3 := mo207078_conj k c (H Complex.I) hcH (k - p) _ h2
    rw [hc2] at h3
    have : k - (k - p) = p := by ring
    rw [this] at h3
    exact mo207078_inf_fil (H Complex.I) hI p _ h1 h3
  set S : V →ₗ[ℂ] V := (T : V →ₗ[ℂ] V) - LinearMap.id with hS
  have hSx : ∀ x, S x = T x - x := by
    intro x
    simp [hS]
  have claim1 : ∀ p, ∀ x ∈ H Complex.I p, S (S x) = 0 → S x = 0 := by
    intro p x hx hSS
    have hw : S x ∈ H Complex.I p := by
      rw [hSx]
      exact Submodule.sub_mem _ (hstab p x hx) hx
    have hTw : T (S x) = S x := by
      have := hSS
      rw [hSx (S x), sub_eq_zero] at this
      exact this
    by_contra hne
    have hp := hpos p (S x) hw hne
    have hcw : T (c (S x)) = c (S x) := by
      rw [hTc, hTw]
    have hQ : Q (S x) (c (S x)) = 0 := by
      have e1 : Q (T x) (c (S x)) = Q x (c (S x)) := by
        have := hTQ x (c (S x))
        rw [hcw] at this
        exact this
      have e2 : ∀ y, Q (S x) y = Q (T x) y - Q x y := by
        intro y
        rw [hSx x]
        simp only [map_sub, LinearMap.sub_apply]
      rw [e2, e1, sub_self]
    rw [hQ] at hp
    simp at hp
  have claim2 : ∀ n : ℕ, ∀ p, ∀ x ∈ H Complex.I p, (S ^ (n + 1)) x = 0 → S x = 0 := by
    intro n
    induction n with
    | zero =>
      intro p x _ h
      simpa using h
    | succ n ih =>
      intro p x hx h
      have hw : S x ∈ H Complex.I p := by
        rw [hSx]
        exact Submodule.sub_mem _ (hstab p x hx) hx
      have h1 : (S ^ (n + 1)) (S x) = 0 := by
        rw [← Module.End.mul_apply, ← pow_succ]
        exact h
      have h2 := ih p (S x) hw h1
      exact claim1 p x hx h2
  obtain ⟨N, hN⟩ := hunip
  have hxS : ∀ p, ∀ x ∈ H Complex.I p, S x = 0 := by
    intro p x hx
    refine claim2 N p x hx ?_
    rw [pow_succ, Module.End.mul_apply]
    have : (S ^ N) (S x) = 0 := by
      have hN' : (S ^ N) = 0 := hN
      rw [hN']
      rfl
    simpa using this
  intro v
  have hv : v ∈ ⨆ p, H Complex.I p := by
    rw [hint.submodule_iSup_eq_top]
    trivial
  have : S v = 0 := by
    refine Submodule.iSup_induction _ (motive := fun w => S w = 0) hv ?_ ?_ ?_
    · intro p x hx
      exact hxS p x hx
    · simp
    · intro x y hx hy
      rw [map_add, hx, hy, add_zero]
  rw [hSx, sub_eq_zero] at this
  exact this
