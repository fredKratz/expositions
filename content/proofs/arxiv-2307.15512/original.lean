import OMAStatements.S_arxiv_2307_15512

/-!
For each positive integer `t` we construct a connected hypergraph on `s^10` vertices
with hyperedges of size `s^8` that defeats `t*s` cops. A vertex is a word over
an alphabet of size `s^2`. Two vertices can move to one another when their words
agree in some coordinate. Simultaneously translating every letter of each sampled
word produces coordinate classes of equal size.
-/

open private shadow legalMove occupied canForceCapture copNumber from OMAStatements.S_arxiv_2307_15512

namespace HypergraphConstruction

open Finset

private def Safe {V : Type} (G : SimpleGraph V) {m : ℕ} (p : Fin m → V) (x : V) :=
  ∀ i, ¬ legalMove G (p i) x

private theorem avoid_capture {V : Type} {G : SimpleGraph V} {m : ℕ}
    (escape : ∀ (p : Fin m → V) (x : V), (∀ i, p i ≠ x) →
      ∃ y, legalMove G x y ∧ Safe G p y) :
    ∀ rounds (p : Fin m → V) (x : V), Safe G p x → ¬ canForceCapture G rounds p x := by
  intro rounds
  induction rounds with
  | zero =>
    intro p x h ⟨i, hi⟩
    exact h i (Or.inl hi)
  | succ rounds ih =>
    intro p x h hc
    rcases hc with ⟨i, hi⟩ | ⟨p', hp', hcap⟩
    · exact h i (Or.inl hi)
    have hne (i : Fin m) : p' i ≠ x := fun e => h i (e ▸ hp' i)
    rcases hcap with ⟨i, hi⟩ | hnext
    · exact hne i hi
    obtain ⟨y, hy, hs⟩ := escape p' x hne
    exact ih p' y hs (hnext y hy)

private theorem lower_bound {n c : ℕ} (G : SimpleGraph (Fin n))
    (start : ∀ m ≤ c, ∀ p : Fin m → Fin n, ∃ x, Safe G p x)
    (escape : ∀ m ≤ c, ∀ (p : Fin m → Fin n) (x : Fin n), (∀ i, p i ≠ x) →
      ∃ y, legalMove G x y ∧ Safe G p y) :
    c < copNumber G := by
  classical
  have hex : {m | ∃ p : Fin m → Fin n, ∀ x : Fin n, ∃ d, canForceCapture G d p x}.Nonempty :=
    ⟨n, id, fun x => ⟨0, x, rfl⟩⟩
  by_contra! h
  obtain ⟨p, hp⟩ := Nat.sInf_mem hex
  obtain ⟨x, hs⟩ := start _ h p
  obtain ⟨d, hd⟩ := hp x
  exact avoid_capture (escape _ h) d p x hs hd

/-- Each cop can block at most `D` coordinates of the current robber word. At a free
coordinate, choose a word agreeing with the robber there and avoiding every cop everywhere. -/
private theorem code_lower {n q r c D : ℕ} [NeZero r]
    (code : Fin n → Fin r → Fin q) (G : SimpleGraph (Fin n))
    (adj : ∀ x y, legalMove G x y ↔ ∃ j, code x j = code y j)
    (overlap : ∀ x y, x ≠ y → (Finset.univ.filter fun j => code x j = code y j).card ≤ D)
    (escape : ∀ (F : Fin r → Finset (Fin q)), (∀ j, (F j).card ≤ c) →
      ∀ j v, v ∉ F j → ∃ x, code x j = v ∧ ∀ l, code x l ∉ F l)
    (hc : c * D < r) (hq : c < q) :
    c < copNumber G := by
  classical
  apply lower_bound
  · intro m hm p
    let F (j : Fin r) := Finset.univ.image fun i : Fin m => code (p i) j
    have hF (j) : (F j).card ≤ c := (Finset.card_image_le.trans (by simpa using hm))
    obtain ⟨v, hv⟩ : ∃ v, v ∉ F 0 := by
      by_contra! h
      have hh : F 0 = Finset.univ := Finset.eq_univ_of_forall h
      have := hF 0
      rw [hh, Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨x, _, hx⟩ := escape F hF 0 v hv
    refine ⟨x, fun i h => ?_⟩
    obtain ⟨l, hl⟩ := (adj _ _).mp h
    exact hx l (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hl⟩)
  · intro m hm p x hne
    let S (i : Fin m) := Finset.univ.filter fun j => code (p i) j = code x j
    have hcard : (Finset.univ.biUnion S).card < r := by
      have h := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin m)) S D
        (fun i _ => overlap _ _ (hne i))
      simp only [Finset.card_univ, Fintype.card_fin] at h
      exact lt_of_le_of_lt (h.trans (Nat.mul_le_mul_right D hm)) hc
    obtain ⟨j, hj⟩ : ∃ j, j ∉ Finset.univ.biUnion S := by
      by_contra! ha
      rw [Finset.eq_univ_of_forall ha, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    let F (l : Fin r) := Finset.univ.image fun i : Fin m => code (p i) l
    have hF (l) : (F l).card ≤ c := Finset.card_image_le.trans (by simpa using hm)
    have hfree : code x j ∉ F j := by
      intro hh
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hh
      exact hj (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩)
    obtain ⟨y, hy, hs⟩ := escape F hF j (code x j) hfree
    refine ⟨y, (adj _ _).mpr ⟨j, hy.symm⟩, fun i h => ?_⟩
    obtain ⟨l, hl⟩ := (adj _ _).mp h
    exact hs l (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hl⟩)


/-- Taking every additive translate of each row makes each coordinate-value class have
exactly one vertex per original row. Two prescribed coordinates suffice for connectivity. -/
private theorem word_graph {k q r c D : ℕ} [NeZero q] [NeZero r]
    (word : Fin k → Fin r → Fin q)
    (overlap : ∀ i i', i ≠ i' → ∀ u v : Fin q,
      (Finset.univ.filter fun j => word i j + u = word i' j + v).card ≤ D)
    (avoid : ∀ (F : Fin r → Finset (Fin q)), (∀ j, (F j).card ≤ c) →
      ∀ j v, v ∉ F j → ∃ i, word i j = v ∧ ∀ l, word i l ∉ F l)
    (crossing : ∀ u v : Fin q, ∃ i, word i 0 = u ∧ word i (1 : Fin r) = v)
    (hc : c * D < r) (hq : c < q) :
    ∃ H : Set (Finset (Fin (k*q))), (∀ e ∈ H, e.card = k) ∧ (shadow H).Connected ∧
        c < copNumber (shadow H) := by
  classical
  let e : Fin k × Fin q ≃ Fin (k*q) := finProdFinEquiv
  let code (x : Fin (k*q)) (j : Fin r) := word (e.symm x).1 j + (e.symm x).2
  let star (j : Fin r) (v : Fin q) := Finset.univ.image (fun i : Fin k => e (i, v - word i j))
  let H : Set (Finset (Fin (k*q))) := {s | ∃ j v, s = star j v}
  have memstar (x j v) : x ∈ star j v ↔ code x j = v := by
    obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective x
    simp [star, code, eq_sub_iff_add_eq, add_comm, eq_comm]
  have hadj (x y) : legalMove (shadow H) x y ↔ ∃ j, code x j = code y j := by
    change (x = y ∨ (SimpleGraph.fromRel _).Adj x y) ↔ _
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro (rfl | ⟨_, h | h⟩)
      · exact ⟨0, rfl⟩
      · obtain ⟨_, ⟨j,v,rfl⟩, hx, hy⟩ := h
        exact ⟨j, ((memstar _ _ _).mp hx).trans ((memstar _ _ _).mp hy).symm⟩
      · obtain ⟨_, ⟨j,v,rfl⟩, hy, hx⟩ := h
        exact ⟨j, ((memstar _ _ _).mp hx).trans ((memstar _ _ _).mp hy).symm⟩
    · rintro ⟨j, h⟩
      by_cases hxy : x = y
      · exact Or.inl hxy
      exact Or.inr ⟨hxy, Or.inl ⟨star j (code y j), ⟨j, _, rfl⟩,
        (memstar _ _ _).mpr h, (memstar _ _ _).mpr rfl⟩⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · rintro s ⟨j,v,rfl⟩
    have hinj : Function.Injective (fun i : Fin k => e (i, v - word i j)) :=
      fun i i' hh => congrArg Prod.fst (e.injective hh)
    simp [star, Finset.card_image_of_injective _ hinj]
  · have reach {x y} (h : legalMove (shadow H) x y) : (shadow H).Reachable x y := by
      rcases h with rfl | ha
      · exact SimpleGraph.Reachable.rfl
      · exact ha.reachable
    obtain ⟨i, -, -⟩ := crossing 0 0
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y => ?_, ⟨e (i,0)⟩⟩
    obtain ⟨l, hl, hr⟩ := crossing (code x 0) (code y 1)
    have h1 := reach ((hadj x (e (l, 0))).mpr ⟨0, by simp [code, hl]⟩)
    have h2 := reach ((hadj (e (l, 0)) y).mpr ⟨1, by simp [code, hr]⟩)
    exact h1.trans h2
  · apply code_lower code _ hadj _ _ hc hq
    · intro x y hne
      obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective x
      obtain ⟨⟨i',v⟩,rfl⟩ := e.surjective y
      by_cases hi : i = i'
      · subst i'
        have : u ≠ v := fun h => hne (h ▸ rfl)
        simp [code, this]
      · simpa [code] using overlap i i' hi u v
    · intro F hF j v hv
      obtain ⟨i, hi, hai⟩ := avoid F hF j v hv
      exact ⟨e (i,0), by simpa [code] using hi, by simpa [code] using hai⟩

end HypergraphConstruction


namespace HypergraphConstruction
open Finset
noncomputable section

private def density {α : Type} [Fintype α] (s : Finset α) : ℝ := s.card / Fintype.card α

private lemma density_pi {ι A : Type} [Fintype ι] [Fintype A] [DecidableEq ι]
    (s : ι → Finset A) :
    density (Fintype.piFinset s) = ∏ i, density (s i) := by
  simp [density, Fintype.card_piFinset, Finset.prod_div_distrib]

private lemma density_univ {A : Type} [Fintype A] [Nonempty A] :
    density (Finset.univ : Finset A) = 1 := by
  simp [density, Fintype.card_ne_zero]

private lemma density_single {A : Type} [Fintype A] (a : A) :
    density ({a} : Finset A) = (Fintype.card A : ℝ)⁻¹ := by simp [density]

private lemma density_compl {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] (s : Finset A) :
    density sᶜ = 1 - density s := by
  rw [density, Finset.card_compl, Nat.cast_sub s.card_le_univ, density, sub_div]
  simp [Fintype.card_ne_zero]

private lemma density_union {A I : Type} [Fintype A] [DecidableEq A]
    (s : Finset I) (f : I → Finset A) :
    density (s.biUnion f) ≤ ∑ i ∈ s, density (f i) := by
  simp only [density, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_biUnion_le

private lemma density_prod_at {I A : Type} [Fintype I] [Fintype A] [Nonempty A]
    [DecidableEq I] (s : Finset I) (v : I → A) :
    density (Fintype.piFinset fun i => if i ∈ s then {v i} else Finset.univ) =
      (Fintype.card A : ℝ)⁻¹ ^ s.card := by
  classical
  rw [density_pi]
  simp only [apply_ite density, density_univ, density_single, Finset.prod_ite_mem,
    Finset.univ_inter, Finset.prod_const]

private lemma density_miss {A I : Type} [Fintype A] [Nonempty A] [Fintype I]
    [DecidableEq I] [DecidableEq A] (s : Finset A) :
    density (Fintype.piFinset (fun _ : I => sᶜ)) = (1 - density s)^Fintype.card I := by
  rw [density_pi]
  simp [density_compl]


private lemma density_one_row {I A : Type} [Fintype I] [Fintype A] [Nonempty A] [DecidableEq I]
    (j : I) (s : Finset A) :
    density (Fintype.piFinset fun i => if i = j then s else Finset.univ) = density s := by
  classical
  rw [density_pi]
  simp [apply_ite density, density_univ]

private def diffRows {I W : Type} [DecidableEq I] [AddCommGroup W]
    (a b : I) (h : a ≠ b) : (I → W) ≃ (I → W) where
  toFun x i := if i = b then x i - x a else x i
  invFun x i := if i = b then x i + x a else x i
  left_inv x := by ext i; by_cases hi : i = b <;> simp [hi,h]
  right_inv x := by ext i; by_cases hi : i = b <;> simp [hi,h]

/-- Sample the rows independently. A pair of rows that agree up to a shift at `d`
coordinates contributes to the first union bound. A coordinate box of density at least
`p` missed by every row contributes to the second. There are at most `2^(q*r)` boxes. -/
private theorem code_sample {k q r d : ℕ} [NeZero q]
    (p : ℝ) (_hp : 0 ≤ p) (hp1 : p ≤ 1)
    (bound : (k : ℝ)^2 * q * (r : ℝ)^d * (q : ℝ)⁻¹^d +
      (2 : ℝ)^(q*r) * (1-p)^k < 1) :
    ∃ B : Fin k → Fin r → Fin q,
      (∀ a b, a ≠ b → ∀ u v : Fin q,
        (Finset.univ.filter fun j => B a j + u = B b j + v).card < d) ∧
      ∀ A : Fin r → Finset (Fin q), p ≤ density (Fintype.piFinset A) →
        ∃ i, ∀ j, B i j ∈ A j := by
  classical
  let W := Fin r → Fin q
  let Ω := Fin k → W
  let mask := Finset.powersetCard d (Finset.univ : Finset (Fin r))
  let collision (a b : Fin k) (t : Fin q) (S : Finset (Fin r)) : Finset Ω :=
    if h : a = b then ∅ else
      (Fintype.piFinset (fun l : Fin k => if l = b then
        Fintype.piFinset (fun j => if j ∈ S then {t} else Finset.univ)
        else Finset.univ)).map (diffRows (W := W) a b h).symm.toEmbedding
  have collbound (a b t S) (hS : S ∈ mask) :
      density (collision a b t S) ≤ (q : ℝ)⁻¹ ^ d := by
    have hcS := (Finset.mem_powersetCard.mp hS).2
    by_cases h : a = b
    · simp [collision, h, density]
    · simp only [collision, dif_neg h]
      change (↑(_ : Finset Ω).card : ℝ) / _ ≤ _
      rw [Finset.card_map]
      change density (Fintype.piFinset _) ≤ _
      rw [density_one_row, density_prod_at S (fun _ => t), hcS, Fintype.card_fin]
  let anyColl := Finset.univ.biUnion fun a => Finset.univ.biUnion fun b =>
    Finset.univ.biUnion fun t => mask.biUnion (collision a b t)
  have hc : density anyColl ≤ (k : ℝ)^2 * q * (r : ℝ)^d * (q : ℝ)⁻¹^d := by
    have hm : mask.card ≤ r^d := by
      simp only [mask, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_le_pow _ _
    calc
      _ ≤ ∑ a : Fin k, ∑ b : Fin k, ∑ t : Fin q, ∑ _S ∈ mask, (q : ℝ)⁻¹ ^ d := by
        apply (density_union _ _).trans
        apply Finset.sum_le_sum; intro a _
        apply (density_union _ _).trans
        apply Finset.sum_le_sum; intro b _
        apply (density_union _ _).trans
        apply Finset.sum_le_sum; intro t _
        exact (density_union _ _).trans (Finset.sum_le_sum (collbound a b t))
      _ = (k : ℝ)^2 * q * (mask.card : ℝ) * (q : ℝ)⁻¹^d := by simp; ring
      _ ≤ _ := by gcongr; exact_mod_cast hm
  let req := (Finset.univ : Finset (Fin r → Finset (Fin q))).filter
    (fun A => p ≤ density (Fintype.piFinset A))
  let miss (A : Fin r → Finset (Fin q)) : Finset Ω :=
    Fintype.piFinset (fun _ => (Fintype.piFinset A)ᶜ)
  let anyMiss := req.biUnion miss
  have hm : density anyMiss ≤ (2 : ℝ)^(q*r) * (1-p)^k := by
    calc
      _ ≤ ∑ _A ∈ req, (1-p)^k := by
        apply (density_union _ _).trans
        apply Finset.sum_le_sum
        intro A h
        rw [show density (miss A) = (1-density (Fintype.piFinset A))^k by
          simpa [miss] using density_miss (I := Fin k) (Fintype.piFinset A)]
        apply pow_le_pow_left₀
        · rw [← density_compl]; unfold density; positivity
        · linarith [(Finset.mem_filter.mp h).2]
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
        have h := req.card_le_univ
        simp [Fintype.card_finset, ← pow_mul] at h
        exact_mod_cast h
  have hsum : density (anyColl ∪ anyMiss) < 1 := by
    apply lt_of_le_of_lt _ (lt_of_le_of_lt (add_le_add hc hm) bound)
    unfold density
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_union_le _ _
  obtain ⟨B,hB⟩ : ∃ B : Ω, B ∉ anyColl ∪ anyMiss := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h, density_univ] at hsum
    exact (lt_irrefl _ hsum)
  refine ⟨B, ?_, ?_⟩
  · intro a b hab u v
    by_contra! hh
    obtain ⟨S,hsub,hcard⟩ := Finset.exists_subset_card_eq hh
    have hs : S ∈ mask := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hcard⟩
    apply hB
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr ⟨u-v, Finset.mem_univ _, ?_⟩
    apply Finset.mem_biUnion.mpr ⟨S,hs,?_⟩
    simp only [collision, dif_neg hab]
    refine Finset.mem_map.mpr ⟨diffRows a b hab B, ?_, (diffRows a b hab).symm_apply_apply _⟩
    apply Fintype.mem_piFinset.mpr; intro l
    split_ifs with hl
    · subst l
      apply Fintype.mem_piFinset.mpr; intro j
      split_ifs with hj
      · have he := (Finset.mem_filter.mp (hsub hj)).2
        simp [diffRows]
        calc
          B b j - B a j = (B b j + v) - (B a j + v) := by abel
          _ = u-v := by rw [← he]; abel
      · exact Finset.mem_univ _
    · exact Finset.mem_univ _
  · intro A hA
    by_contra! hh
    apply hB
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr; intro i
    apply Finset.mem_compl.mpr; intro h
    obtain ⟨j,hj⟩ := hh i
    exact hj (Fintype.mem_piFinset.mp h j)

end
end HypergraphConstruction


namespace HypergraphConstruction
/-- Choose a square alphabet and a sample size for which the two exceptional events have total density less than one. -/
private theorem choose_size (t : ℕ) (ht : 0 < t) :
    ∃ (s u : ℕ) (p : ℝ), 0 < u ∧ 2 ≤ s ∧ s = 2*t*u ∧
      0 ≤ p ∧ p ≤ 1 ∧ p = (1/2 : ℝ)^(48*t^2) / (s : ℝ)^4 ∧
      ((s^8 : ℕ) : ℝ)^2 * (s^2 : ℕ) * ((24*(t*s) : ℕ) : ℝ)^24 *
          ((s^2 : ℕ) : ℝ)⁻¹ ^ 24 + 2 ^ (s^2*(24*(t*s))) * (1-p)^(s^8) < 1 := by
  let B : ℝ := (1/2 : ℝ)^(48*t^2)
  have hB : 0 < B := by dsimp [B]; positivity
  have hB1 : B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨u,hu⟩ := exists_nat_gt (max (2*(24*(t : ℝ))^24 + 2) ((24*t+3)/B))
  have hu₁ : 2*(24*(t : ℝ))^24 + 2 < u := lt_of_le_of_lt (le_max_left _ _) hu
  have hu₂ : (24*(t : ℝ)+3)/B < u := lt_of_le_of_lt (le_max_right _ _) hu
  have hup : 0 < u := by exact_mod_cast (show (0:ℝ) < u by linarith [sq_nonneg ((24*(t:ℝ))^12), pow_nonneg (by positivity : 0 ≤ 24*(t:ℝ)) 24])
  let s := 2*t*u
  have hs : 2 ≤ s := by dsimp [s]; nlinarith
  have hus : u ≤ s := by dsimp [s]; nlinarith
  have hs₁ : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hsu : (u:ℝ) ≤ s := by exact_mod_cast hus
  let p := B/(s:ℝ)^4
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ (s:ℝ)) (n := 4)]
  refine ⟨s,u,p,hup,hs,rfl,hp,hp1,rfl,?_⟩
  have hs0 : (s:ℝ) ≠ 0 := by linarith
  have hcollision : ((s^8 : ℕ) : ℝ)^2 * (s^2 : ℕ) * ((24*(t*s) : ℕ):ℝ)^24 *
      ((s^2 : ℕ) : ℝ)⁻¹ ^ 24 < 1/2 := by
    push_cast
    change ((s:ℝ)^8)^2 * _ * _ * _ < _
    have he' : ((s:ℝ)^8)^2 * (s:ℝ)^2 * (24*((t:ℝ)*(s:ℝ)))^24 * ((s:ℝ)^2)⁻¹^24 =
        (24*(t:ℝ))^24/(s:ℝ)^6 := by field_simp
    rw [he']
    apply (div_lt_iff₀ (by positivity)).mpr
    have := le_self_pow₀ (by linarith : 1 ≤ (s:ℝ)) (by decide : 6 ≠ 0)
    linarith
  have hexp : (2:ℝ) ^ (s^2*(24*(t*s))) * (1-p)^(s^8) ≤ Real.exp (-2) := by
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have he : 1-p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc
      _ ≤ (Real.exp 1)^(s^2*(24*(t*s))) * (Real.exp (-p))^(s^8) :=
        mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 _)
          (pow_le_pow_left₀ (by linarith) he _) (pow_nonneg (by linarith) _) (by positivity)
      _ = Real.exp ((s:ℝ)^2*(24*(t*s)) - p*(s:ℝ)^8) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have hbs : 24*(t:ℝ)+3 ≤ B*s := le_trans (le_of_lt ((div_lt_iff₀ hB).mp hu₂))
          (by nlinarith)
        have hmul := mul_le_mul_of_nonneg_right hbs (show 0 ≤ (s:ℝ)^3 by positivity)
        have hpow : 1 ≤ (s:ℝ)^3 := one_le_pow₀ (by linarith) 
        have hps : p*(s:ℝ)^8 = B*s^4 := by dsimp [p]; field_simp
        rw [hps]
        nlinarith
  have hsmall : Real.exp (-2) < 1/2 := by
    rw [Real.exp_neg]
    have := Real.add_one_le_exp (2:ℝ)
    simpa only [one_div] using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 2) (by linarith : 2 < Real.exp 2)
  linarith
end HypergraphConstruction

namespace HypergraphConstruction
open Finset
noncomputable section

private theorem escape_density {q r c : ℕ} [NeZero q]
    (hc : c ≤ q) (F : Fin r → Finset (Fin q)) (hF : ∀ j, (F j).card ≤ c)
    (j : Fin r) (v : Fin q) :
    (q:ℝ)⁻¹ * (1-(c:ℝ)/q)^r ≤
      density (Fintype.piFinset fun l => if l=j then {v} else (F l)ᶜ) := by
  classical
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hz : 0 ≤ 1 - (c:ℝ)/q := by rw [sub_nonneg,div_le_one hq]; exact_mod_cast hc
  rw [density_pi]
  calc
    _ = ∏ l : Fin r, (if l=j then (q:ℝ)⁻¹ else 1) * (1-(c:ℝ)/q) := by
      rw [Finset.prod_mul_distrib]; simp
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro l _; split_ifs <;> positivity
      · intro l _
        by_cases hl : l=j
        · simp only [hl, if_true, density_single, Fintype.card_fin]
          exact mul_le_of_le_one_right (by positivity) (by linarith [div_nonneg (by positivity : 0 ≤ (c:ℝ)) hq.le])
        · simp only [if_neg hl, one_mul, density_compl]
          unfold density
          simp only [Fintype.card_fin]
          have : ((F l).card:ℝ) ≤ c := by exact_mod_cast hF l
          gcongr

private theorem base_mass {t s u : ℕ} (ht : 0<t) (hu : 0<u) (hs : s=2*t*u) :
    (1/2:ℝ)^(48*t^2) ≤ (1-((t*s:ℕ):ℝ)/(s^2:ℕ))^(24*(t*s)) := by
  have h : (0:ℝ)<u := by exact_mod_cast hu
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have he : 1-((t*s:ℕ):ℝ)/(s^2:ℕ) = 1+(-(1:ℝ)/(2*u)) := by
    rw [hs]; push_cast; field_simp; ring
  have hr : 24*(t*s) = u*(48*t^2) := by rw [hs]; ring
  rw [hr, he, pow_mul _ u (48*t^2)]
  apply pow_le_pow_left₀ (by norm_num)
  have he' : (1:ℝ)+u*(-1/(2*u)) = 1/2 := by field_simp; ring
  rw [← he']
  apply one_add_mul_le_pow
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*u)).mpr
  have : (1:ℝ)≤u := by exact_mod_cast hu
  linarith

end
end HypergraphConstruction

open HypergraphConstruction OMA.S_arxiv_2307_15512 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_15512.main) := by
  classical
  rintro ⟨C,hC,H⟩
  obtain ⟨t,ht⟩ := exists_nat_gt C
  have ht0 : 0 < t := by exact_mod_cast (lt_trans hC ht)
  obtain ⟨s,u,p,hu,hs,hsu,hp,hp1,hpdef,hsmall⟩ := choose_size t ht0
  let q := s^2
  let k := s^8
  let c := t*s
  let r := 24*c
  have hspos : 0 < s := by omega
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hr : 1 < r := by dsimp [r]; omega
  have : NeZero q := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  have : Fact (1 < r) := ⟨hr⟩
  have hq : c < q := by dsimp [c,q]; rw [hsu]; nlinarith
  obtain ⟨B,hcoll,hcover⟩ := code_sample (k:=k) (q:=q) (r:=r) (d:=24) p hp hp1 hsmall
  have hqreal : (0:ℝ)<q := by exact_mod_cast hqpos
  have hsreal : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hfrac : (1/2:ℝ)^(48*t^2) ≤ (1-(c:ℝ)/(q:ℝ))^r :=
    base_mass ht0 hu hsu
  have hpq : p ≤ (q:ℝ)⁻¹ ^ 2 := by
    rw [hpdef]
    dsimp [q]; push_cast
    have h := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=48*t^2)
    field_simp; nlinarith
  have hsingle : p ≤ (q:ℝ)⁻¹*(1-(c:ℝ)/q)^r := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hfrac (by positivity))
    rw [hpdef]; dsimp [q]; push_cast
    field_simp
    have hh : 1 ≤ (s:ℝ)^2 := one_le_pow₀ hsreal
    nlinarith [mul_nonneg (show 0 ≤ (1/2:ℝ)^(48*t^2) by positivity) (sub_nonneg.mpr hh)]
  have hevent : ∀ (F : Fin r → Finset (Fin q)), (∀ j, (F j).card ≤ c) →
      ∀ j v, v ∉ F j → ∃ i, B i j = v ∧ ∀ l, B i l ∉ F l := by
    intro F hF j v hv
    let A (l : Fin r) := if l=j then ({v} : Finset (Fin q)) else (F l)ᶜ
    obtain ⟨i,hi⟩ := hcover A (hsingle.trans (escape_density hq.le F hF j v))
    have hj : B i j = v := by simpa [A] using hi j
    refine ⟨i,hj,fun l => ?_⟩
    by_cases hl : l=j
    · simpa [hl,hj] using hv
    · simpa [A,hl] using hi l
  have h01 : (0:Fin r) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt hr] at hv
  have hcross : ∀ a b : Fin q, ∃ i, B i 0 = a ∧ B i 1 = b := by
    intro a b
    let S : Finset (Fin r) := {0,1}
    let v (j : Fin r) := if j=0 then a else b
    let A (j : Fin r) : Finset (Fin q) := if j ∈ S then {v j} else Finset.univ
    have hden : density (Fintype.piFinset A) = (q:ℝ)⁻¹ ^ 2 := by
      simpa [A,S,h01] using density_prod_at S v
    obtain ⟨i,hi⟩ := hcover A (hden ▸ hpq)
    exact ⟨i,by simpa [A,S,v] using hi 0, by simpa [A,S,v,h01.symm] using hi 1⟩
  obtain ⟨hyper, hreg, hconn, hlower⟩ := word_graph (D:=23) B
    (fun i j hij u v => Nat.le_of_lt_succ (hcoll i j hij u v)) hevent hcross
    (by dsimp [r]; omega) hq
  have hk : 2 ≤ k := by
    dsimp [k]; exact le_trans hs (Nat.le_self_pow (by decide) _)
  have hqn : 1 ≤ q := by omega
  have hub := H (k*q) k hk (by simpa using Nat.mul_le_mul_left k hqn) hyper hreg hconn
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ hk'] at hub
  dsimp [q] at hub
  rw [Nat.cast_pow, Real.sqrt_sq (by positivity : 0 ≤ (s:ℝ))] at hub
  have low : (c:ℝ) < copNumber (shadow hyper) := by exact_mod_cast hlower
  dsimp [c] at low
  push_cast at low
  nlinarith
