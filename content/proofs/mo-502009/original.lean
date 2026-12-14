import OMAStatements.S_mo_502009

namespace OMA.FanGottesmanCounterexample

open Set Filter Topology
open OMA.S_mo_502009

abbrev Cube := ℝ × ℝ → Bool

abbrev Punctured := {p : Cube // ∀ i : ℝ, ∃ j : ℝ, p (i, j) = true}

abbrev Row := {b : ℝ → Bool // ∃ j : ℝ, b j = true}

abbrev Space := ℝ × Punctured

lemma finite_coordinates {U : Set Space} (hU : IsOpen U) {x : Space} (hx : x ∈ U) :
    ∃ D : Set (ℝ × ℝ), D.Finite ∧
      ∀ p : Punctured, (∀ k ∈ D, p.val k = x.2.val k) → (x.1, p) ∈ U := by
  obtain ⟨a, b, _, hb, ha, hxb, hab⟩ := isOpen_prod_iff.mp hU x.1 x.2 hx
  change IsOpen[TopologicalSpace.induced (Subtype.val : Punctured → Cube) inferInstance] b at hb
  obtain ⟨c, hc, rfl⟩ := isOpen_induced_iff.mp hb
  have hcn : c ∈ 𝓝 x.2.val := hc.mem_nhds hxb
  rw [nhds_pi] at hcn
  obtain ⟨D, hD, t, ht, htc⟩ := Filter.mem_pi.mp hcn
  refine ⟨D, hD, fun p hp => hab ⟨ha, htc ?_⟩⟩
  intro k hk
  rw [hp k hk]
  exact mem_of_mem_nhds (ht k)

lemma outside_countable {s : Set ℝ} (hs : s.Countable) : ∃ t, t ∉ s := by
  by_contra! h
  have he : s = univ := eq_univ_of_forall h
  exact Set.not_countable_univ (he ▸ hs)

lemma union_coordinates_countable (D : ℕ → Set (ℝ × ℝ)) (hD : ∀ n, (D n).Finite) :
    (⋃ n, D n).Countable :=
  Set.countable_iUnion fun n => (hD n).countable

-- A sequence of finite coordinate prescriptions fits inside a compact face:
-- one unused column can be set to true in every row.
lemma compact_face (u : Ultrafilter ℕ) (D : ℕ → Set (ℝ × ℝ))
    (hD : ∀ n, (D n).Finite) (p : ℕ → Cube) :
    ∃ q : ℕ → Punctured, (∀ n k, k ∈ D n → (q n).val k = p n k) ∧
      ∃ b : Punctured, Tendsto q (↑u : Filter ℕ) (𝓝 b) := by
  classical
  obtain ⟨j, hj⟩ := outside_countable ((union_coordinates_countable D hD).image Prod.snd)
  let K : Set Cube := ⋂ i : ℝ, (fun v : Cube => v (i, j)) ⁻¹' {true}
  have hK : IsClosed K := isClosed_iInter fun i =>
    isClosed_singleton.preimage (continuous_apply (i, j))
  let q : ℕ → Cube := fun n k => if k.2 = j then true else p n k
  have hq (n : ℕ) : q n ∈ K := by
    simp [K, q]
  have hvalid {v : Cube} (hv : v ∈ K) : ∀ i : ℝ, ∃ l : ℝ, v (i, l) = true :=
    fun i => ⟨j, mem_iInter.mp hv i⟩
  have hm : (↑(u.map q) : Filter Cube) ≤ 𝓟 K := by
    rw [Filter.le_principal_iff]
    change ∀ᶠ n in (↑u : Filter ℕ), q n ∈ K
    exact Filter.Eventually.of_forall hq
  obtain ⟨b, hb, hlim⟩ := hK.isCompact.ultrafilter_le_nhds (u.map q) hm
  refine ⟨fun n => ⟨q n, hvalid (hq n)⟩, ?_, ⟨b, hvalid hb⟩, ?_⟩
  · intro n k hk
    have hkj : k.2 ≠ j := by
      intro he
      exact hj ⟨k, mem_iUnion.mpr ⟨n, hk⟩, he⟩
    exact if_neg hkj
  · exact tendsto_subtype_rng.mpr hlim

noncomputable def replaceRow (i : ℝ) (b : ℝ → Bool) (p : Cube) : Cube :=
  fun k => if k.1 = i then b k.2 else p k

noncomputable def changeRow (i : ℝ) (b : Row) (p : Punctured) : Punctured :=
  ⟨replaceRow i b.val p.val, by
    intro l
    by_cases h : l = i
    · obtain ⟨j, hj⟩ := b.property
      exact ⟨j, by simp [replaceRow, h, hj]⟩
    · obtain ⟨j, hj⟩ := p.property l
      exact ⟨j, by simp [replaceRow, h, hj]⟩⟩

lemma continuous_replaceRow (i : ℝ) (b : ℝ → Bool) :
    Continuous (replaceRow i b) := by
  apply continuous_pi
  intro k
  by_cases hk : k.1 = i
  · simpa only [replaceRow, if_pos hk] using
      (continuous_const : Continuous fun _ : Cube => b k.2)
  · simpa only [replaceRow, if_neg hk] using (continuous_apply k : Continuous fun p : Cube => p k)

lemma continuous_changeRow (i : ℝ) (b : Row) : Continuous (changeRow i b) := by
  exact ((continuous_replaceRow i b.val).comp continuous_subtype_val).subtype_mk _

noncomputable def unitRow (n : ℕ) : Row :=
  ⟨fun j => if j = (n : ℝ) then true else false, ⟨(n : ℝ), by simp⟩⟩

lemma tendsto_unitRow :
    Tendsto (fun n => (unitRow n).val) atTop (𝓝 (fun _ : ℝ => false)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have hj : ∀ᶠ n : ℕ in atTop, j ≠ (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt j
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    exact ne_of_lt (hN.trans_le (by exact_mod_cast hn))
  apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => false) atTop (𝓝 false)).congr'
  filter_upwards [hj] with n hn
  simp [unitRow, hn]

noncomputable def obstruction (t : ℕ → ℝ) (i : ℝ) (p : Punctured) (n : ℕ) : Space :=
  (t n, changeRow i (unitRow n) p)

lemma isClosed_obstruction {t : ℕ → ℝ} {a : ℝ} (ht : Tendsto t atTop (𝓝 a))
    (i : ℝ) (p : Punctured) : IsClosed (range (obstruction t i p)) := by
  let e : Space → ℝ × Cube := fun x => (x.1, x.2.val)
  have he : Continuous e := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hinj : Function.Injective e := by
    intro x y h
    exact Prod.ext (congrArg (Prod.fst : ℝ × Cube → ℝ) h)
      (Subtype.ext (congrArg (Prod.snd : ℝ × Cube → Cube) h))
  let z : ℝ × Cube := (a, replaceRow i (fun _ => false) p.val)
  have hb : Tendsto (fun n => replaceRow i (unitRow n).val p.val) atTop (𝓝 z.2) := by
    apply tendsto_pi_nhds.mpr
    intro k
    by_cases hk : k.1 = i
    · simpa only [z, replaceRow, if_pos hk] using tendsto_pi_nhds.mp tendsto_unitRow k.2
    · simpa only [z, replaceRow, if_neg hk] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => p.val k) atTop (𝓝 (p.val k)))
  have hz : Tendsto (e ∘ obstruction t i p) atTop (𝓝 z) := ht.prodMk_nhds hb
  have heq : e ⁻¹' insert z (range (e ∘ obstruction t i p)) = range (obstruction t i p) := by
    ext x
    constructor
    · intro hx
      rcases (show e x = z ∨ e x ∈ range (e ∘ obstruction t i p) from hx) with h | ⟨n, hn⟩
      · obtain ⟨j, hj⟩ := x.2.property i
        have hbad := congrArg (fun v : ℝ × Cube => v.2 (i, j)) h
        simp [e, z, replaceRow, hj] at hbad
      · exact ⟨n, hinj hn⟩
    · rintro ⟨n, rfl⟩
      exact Or.inr ⟨n, rfl⟩
  rw [← heq]
  exact hz.isCompact_insert_range.isClosed.preimage he

def readRow (p : Punctured) (i : ℝ) : Row :=
  ⟨fun j => p.val (i, j), p.property i⟩

lemma continuous_copyRow (i : ℝ) (p : Punctured) :
    Continuous (fun q : Punctured => changeRow i (readRow q i) p) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  by_cases hk : k.1 = i
  · simp only [replaceRow, if_pos hk, readRow]
    exact (continuous_apply (i, k.2) : Continuous (fun v : Cube => v (i, k.2))).comp
      continuous_subtype_val
  · simpa only [replaceRow, if_neg hk] using
      (continuous_const : Continuous fun _ : Punctured => p.val k)

-- Near the supremum of its real projection, an open set has a full row
-- fiber in its closure. Closed points approaching that fiber from above
-- along the unit rows prevent separation.
lemma no_interpolation {V : Set Space} (ho : IsOpen V) (hne : V.Nonempty)
    (hu : BddAbove (Prod.fst '' V)) :
    ∃ U : Set Space, IsOpen U ∧ closure V ⊆ U ∧
      ∀ R : Set Space, IsOpen R → closure V ⊆ R → ¬ closure R ⊆ U := by
  classical
  let a := sSup (Prod.fst '' V)
  let d : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hdpos (n : ℕ) : 0 < d n := by
    dsimp [d]
    positivity
  have hx_exists (n : ℕ) : ∃ x ∈ V, a - d n < x.1 := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup (hne.image Prod.fst) (show a - d n < a from sub_lt_self _ (hdpos n))
    exact ⟨x, hx, hlt⟩
  choose x hx hxlt using hx_exists
  have hupper {y : Space} (hy : y ∈ V) : y.1 ≤ a := le_csSup hu ⟨y, hy, rfl⟩
  have hreal : Tendsto (fun n => (x n).1) atTop (𝓝 a) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      have hh : Tendsto (fun n => a - d n) atTop (𝓝 a) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub hd
      filter_upwards [hh.eventually (isOpen_Ioi.mem_nhds (show a ∈ Ioi l from hl))] with n hn
      exact hn.trans (hxlt n)
    · intro l hl
      exact Filter.Eventually.of_forall fun n => (hupper (hx n)).trans_lt hl
  choose D hD hbox using fun n => finite_coordinates ho (hx n)
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu' : (↑u : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let : (↑u : Filter ℕ).NeBot := u.neBot
  obtain ⟨q, hq, p, hlim⟩ := compact_face u D hD (fun n => (x n).2.val)
  obtain ⟨i, hi⟩ := outside_countable ((union_coordinates_countable D hD).image Prod.fst)
  have hfiber (b : Row) : (a, changeRow i b p) ∈ closure V := by
    apply mem_closure_of_tendsto
      ((hreal.mono_left hu').prodMk_nhds
        (((continuous_changeRow i b).tendsto p).comp hlim))
    apply Filter.Eventually.of_forall
    intro n
    apply hbox n
    intro k hk
    have hki : k.1 ≠ i := fun h =>
      hi ⟨k, mem_iUnion.mpr ⟨n, hk⟩, h⟩
    simpa only [Function.comp_apply, changeRow, replaceRow, if_neg hki] using hq n k hk
  let t : ℕ → ℝ := fun n => a + d n
  have ht : Tendsto t atTop (𝓝 a) := by
    simpa only [add_zero] using tendsto_const_nhds.add hd
  let F : Set Space := range (obstruction t i p)
  have hF : IsClosed F := isClosed_obstruction ht i p
  have hV : closure V ⊆ Fᶜ := by
    have hcl : closure V ⊆ Prod.fst ⁻¹' Iic a :=
      closure_minimal (fun _ hy => hupper hy) (isClosed_Iic.preimage continuous_fst)
    intro y hy hyF
    obtain ⟨n, rfl⟩ := hyF
    have hle : t n ≤ a := hcl hy
    exact (not_le_of_gt (lt_add_of_pos_right _ (hdpos n))) hle
  refine ⟨Fᶜ, hF.isOpen_compl, hV, ?_⟩
  intro R hR hRV hRF
  let W := (closure R)ᶜ
  have hW : IsOpen W := isClosed_closure.isOpen_compl
  have hz (n : ℕ) : obstruction t i p n ∈ W :=
    fun hn => hRF hn ⟨n, rfl⟩
  choose E hE hbox' using fun n => finite_coordinates hW (hz n)
  obtain ⟨q', hq', p', hlim'⟩ := compact_face u E hE
    (fun n => (obstruction t i p n).2.val)
  have hmem (n : ℕ) : (t n, changeRow i (readRow (q' n) i) p) ∈ W := by
    apply hbox' n
    rintro ⟨l, j⟩ hk
    by_cases hli : l = i
    · subst l
      simpa [changeRow, replaceRow, readRow, obstruction] using hq' n (i, j) hk
    · simp [obstruction, changeRow, replaceRow, hli]
  have hconv := (ht.mono_left hu').prodMk_nhds
    (((continuous_copyRow i p).tendsto p').comp hlim')
  have hout : (a, changeRow i (readRow p' i) p) ∈ Rᶜ :=
    hR.isClosed_compl.mem_of_tendsto hconv
      (Filter.Eventually.of_forall fun n hn => hmem n (subset_closure hn))
  exact hout (hRV (hfiber (readRow p' i)))

end OMA.FanGottesmanCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_502009.main) := by
  open Set OMA.FanGottesmanCounterexample in
  intro h
  obtain ⟨B, hB, _, _, _, _, hshrink⟩ := h Space
  let x : Space := (0, ⟨fun _ => true, fun _ => ⟨0, rfl⟩⟩)
  let U : Set Space := Prod.fst ⁻¹' Iio (1 : ℝ)
  have hU : IsOpen U := isOpen_Iio.preimage continuous_fst
  have hx : x ∈ U := by
    change (0 : ℝ) < 1
    norm_num
  obtain ⟨V, hVB, hxV, hVU⟩ := hB.exists_subset_of_mem_open hx hU
  have hV : BddAbove (Prod.fst '' V) := by
    refine ⟨1, ?_⟩
    rintro t ⟨y, hy, rfl⟩
    exact le_of_lt (hVU hy : y.1 < 1)
  obtain ⟨G, hG, hVG, hobs⟩ := no_interpolation (hB.isOpen hVB) ⟨x, hxV⟩ hV
  obtain ⟨R, hRB, hVR, hRG⟩ := hshrink V hVB G hG hVG
  exact hobs R (hB.isOpen hRB) hVR hRG
