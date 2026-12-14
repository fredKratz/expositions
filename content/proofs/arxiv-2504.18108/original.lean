import OMAStatements.S_arxiv_2504_18108

/-!
# A unique normalized pseudo-length on each Aut(F₂) orbit

Kamil Orzechowski's Conjecture 4.8 in *Translation length formula for
two-generated groups acting on trees* (arXiv:2504.18108v3).

The three orbit invariants used for uniqueness are the minimum nonidentity
length, the least possible maximum of the two lengths of a generating pair,
and the minimum nonidentity length among elements with both exponent sums
zero. They recover β, α, and γ + δ respectively. The two regions in (32)
then determine γ and δ separately.

The proof also derives existence by Nielsen moves and verifies the cyclic
length formula directly from the real pseudo-length axioms. Repeated signed
letters split a cycle into two shorter cycles. Strict triangle inequalities
at the cuts and monotonicity under free reduction control the inverse product.
-/

/-!
Consequences of the real pseudo-length axioms in Orzechowski, §2–3.
The input predicate is the one used by the project statement of Conjecture 4.8.
-/

open OMA.S_arxiv_2504_18108

namespace OrzechowskiBasic

variable {l : F₂ → ℝ}

theorem length_one (h : IsPseudoLength l) : l 1 = 0 := by
  have hn := h.1 1
  by_contra hnz
  have hp : 0 < l 1 := lt_of_le_of_ne hn (Ne.symm hnz)
  have hh := h.2.2.2 1 1 hp hp
  simp only [inv_one, one_mul, max_self, true_and] at hh
  rcases hh with hh | hh <;> linarith

theorem length_inv (h : IsPseudoLength l) (g : F₂) : l g⁻¹ = l g := by
  have lower (x : F₂) : l x⁻¹ ≤ l x := by
    have hh := h.2.2.1 1 x
    simp only [one_mul, length_one h, zero_add] at hh
    rcases hh with he | hb
    · exact le_of_eq he.symm
    · exact (le_max_right _ _).trans hb
  exact le_antisymm (lower g) (by simpa using lower g⁻¹)

theorem length_mul_comm (h : IsPseudoLength l) (x y : F₂) : l (x * y) = l (y * x) := by
  simpa [mul_assoc] using h.2.1 x (y * x)

theorem length_mul_of_lt (h : IsPseudoLength l) {x y : F₂} (hx : 0 < l x)
    (hy : 0 < l y) (hs : l (x * y⁻¹) < l x + l y) : l (x * y) = l x + l y := by
  rcases h.2.2.2 x y hx hy with ⟨he, hh⟩ | hm
  · linarith
  · rcases le_total (l (x * y⁻¹)) (l (x * y)) with hle | hle
    · rwa [max_eq_left hle] at hm
    · rw [max_eq_right hle] at hm
      linarith

theorem length_sq (h : IsPseudoLength l) (g : F₂) : l (g * g) = 2 * l g := by
  rcases (h.1 g).eq_or_lt with hz | hp
  · have hh := h.2.2.1 g g
    simp only [mul_inv_cancel, length_one h, ← hz, add_zero] at hh
    have hg0 : l (g * g) = 0 := hh.elim id (fun hm => le_antisymm ((le_max_left _ _).trans hm) (h.1 _))
    linarith
  · have hs : l (g * g⁻¹) < l g + l g := by simp [length_one h]; linarith
    linarith [length_mul_of_lt h hp hp hs]

theorem length_pow_pos (h : IsPseudoLength l) (g : F₂) (hg : 0 < l g) (n : ℕ) :
    l (g ^ n) = (n : ℝ) * l g := by
  have successive (k : ℕ) : l (g ^ k) = (k : ℝ) * l g ∧
      l (g ^ (k + 1)) = ((k : ℝ) + 1) * l g := by
    induction k with
    | zero => simp [length_one h]
    | succ k ih =>
      obtain ⟨hprev, hcur⟩ := ih
      have hpos : 0 < l (g ^ (k + 1)) := hcur ▸ (by positivity)
      have hs : l (g ^ (k + 1) * g⁻¹) < l (g ^ (k + 1)) + l g := by
        rw [pow_succ, mul_inv_cancel_right, hprev, ← pow_succ, hcur]
        linarith
      have hadd := length_mul_of_lt h hpos hg hs
      constructor
      · simpa using hcur
      · rw [pow_succ, hadd, hcur, Nat.cast_succ]
        ring
  exact (successive n).1

def letter (a b : F₂) (generator sign : Bool) : F₂ :=
  let x := if generator then b else a
  if sign then x else x⁻¹

/-- A reduced two-letter word has one of four lengths. -/
theorem length_letters (h : IsPseudoLength l) (a b : F₂) (g s q t : Bool)
    (reduced : g = q → s = t) :
    l (letter a b g s * letter a b q t) =
      if g = q then (if g then 2 * l b else 2 * l a)
      else if s = t then l (a * b) else l (a * b⁻¹) := by
  have both (x y : F₂) : l (x⁻¹ * y⁻¹) = l (x * y) := by
    calc l (x⁻¹ * y⁻¹) = l (y * x) := by simpa using length_inv h (y * x)
         _ = l (x * y) := length_mul_comm h _ _
  have opposite (x y : F₂) : l (x⁻¹ * y) = l (x * y⁻¹) := by simpa using both x y⁻¹
  cases g <;> cases s <;> cases q <;> cases t <;> simp [letter] at reduced ⊢
  all_goals first
    | exact length_sq h _
    | exact (both _ _).trans (length_sq h _)
    | exact both _ _
    | exact opposite _ _
    | exact length_mul_comm h _ _
    | exact (both _ _).trans (length_mul_comm h _ _)
    | exact (length_mul_comm h _ _).trans (opposite _ _)

end OrzechowskiBasic

/-! Termination of subtractive Euclidean descent with a positive lower bound on its larger coordinate. -/
namespace OrzechowskiDescent

theorem cannot_continue (S : ℝ → ℝ → Prop) {c : ℝ} (hc : 0 < c)
    (start : ∃ x y, S x y)
    (step : ∀ x y, S x y → 0 < y ∧ c ≤ x ∧ S (max (x - y) y) (min (x - y) y)) : False := by
  have lower {x y : ℝ} (h : S x y) : c / 2 ≤ y := by
    by_contra! hsmall
    have hy := (step x y h).1
    have repeated (n : ℕ) : S (x - n * y) y := by
      induction n with
      | zero => simpa using h
      | succ n ih =>
        obtain ⟨_, hx, hs⟩ := step _ _ ih
        have hle : y ≤ x - n * y - y := by linarith
        rw [max_eq_left hle, min_eq_right hle] at hs
        convert hs using 1
        push_cast
        ring
    obtain ⟨n, hn⟩ := exists_nat_gt (x / y)
    have hx := (step _ _ (repeated n)).2.1
    have := (div_lt_iff₀ hy).mp hn
    linarith
  obtain ⟨x, y, h⟩ := start
  have iterate (n : ℕ) : ∃ u v, S u v ∧ u + v ≤ x + y - n * (c/2) := by
    induction n with
    | zero => exact ⟨x, y, h, by simp⟩
    | succ n ih =>
      obtain ⟨u, v, huv, hb⟩ := ih
      obtain ⟨_, _, ht⟩ := step _ _ huv
      refine ⟨_, _, ht, ?_⟩
      rw [max_add_min]
      push_cast
      linarith [lower huv]
  obtain ⟨n, hn⟩ := exists_nat_gt ((x+y)/(c/2))
  obtain ⟨u, v, huv, hb⟩ := iterate n
  obtain ⟨hv, hu, _⟩ := step _ _ huv
  have := (div_lt_iff₀ (by linarith : 0 < c/2)).mp hn
  linarith

end OrzechowskiDescent

/-! Existence of an orbit representative satisfying (32) of Orzechowski's paper. -/

open OMA.S_arxiv_2504_18108 OrzechowskiBasic
open scoped commutatorElement

namespace OrzechowskiExistence

abbrev a : F₂ := FreeGroup.of (0 : Fin 2)
abbrev b : F₂ := FreeGroup.of (1 : Fin 2)

private def involution (f : F₂ →* F₂) (h : f.comp f = MonoidHom.id _) : F₂ ≃* F₂ where
  toFun := f
  invFun := f
  left_inv := DFunLike.congr_fun h
  right_inv := DFunLike.congr_fun h
  map_mul' := f.map_mul

private def swapHom : F₂ →* F₂ := FreeGroup.lift ![b, a]
private def flipHom : F₂ →* F₂ := FreeGroup.lift ![a, b⁻¹]
private def slideFlipHom : F₂ →* F₂ := FreeGroup.lift ![a * b⁻¹, b⁻¹]

private def swap : F₂ ≃* F₂ := involution swapHom <| by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [swapHom, a, b]

private def flip : F₂ ≃* F₂ := involution flipHom <| by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [flipHom, a, b]

private def slideFlip : F₂ ≃* F₂ := involution slideFlipHom <| by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [slideFlipHom, a, b]

private theorem generators_ne : a ≠ 1 ∧ b ≠ 1 ∧ a * b⁻¹ ≠ 1 ∧ ⁅a, b⁆ ≠ 1 := by decide

def Reachable (l : F₂ → ℝ) (x y : F₂) : Prop :=
  (∃ e : F₂ ≃* F₂, e a = x ∧ e b = y) ∧ l ⁅x,y⁆ = l ⁅a,b⁆

private theorem initial (l : F₂ → ℝ) : Reachable l a b := ⟨⟨MulEquiv.refl _, rfl, rfl⟩, rfl⟩

variable {l : F₂ → ℝ} {x y : F₂}

private theorem comm_swap (h : IsPseudoLength l) (x y : F₂) : l ⁅y,x⁆ = l ⁅x,y⁆ := by
  calc l ⁅y,x⁆ = l ⁅x,y⁆⁻¹ := congrArg l (by simp [commutatorElement_def, mul_assoc])
       _ = _ := length_inv h _

private theorem comm_flip (h : IsPseudoLength l) (x y : F₂) : l ⁅x,y⁻¹⁆ = l ⁅x,y⁆ := by
  calc l ⁅x,y⁻¹⁆ = l (y⁻¹ * ⁅x,y⁆⁻¹ * (y⁻¹)⁻¹) := congrArg l (by simp [commutatorElement_def, mul_assoc])
       _ = l ⁅x,y⁆⁻¹ := h.2.1 _ _
       _ = _ := length_inv h _

private theorem reach_swap (h : IsPseudoLength l) (hr : Reachable l x y) : Reachable l y x := by
  obtain ⟨⟨e, rfl, rfl⟩, hc⟩ := hr
  refine ⟨⟨swap.trans e, ?_, ?_⟩, (comm_swap h _ _).trans hc⟩ <;> rfl

private theorem reach_flip (h : IsPseudoLength l) (hr : Reachable l x y) : Reachable l x y⁻¹ := by
  obtain ⟨⟨e, rfl, rfl⟩, hc⟩ := hr
  refine ⟨⟨flip.trans e, rfl, ?_⟩, (comm_flip h _ _).trans hc⟩
  exact e.map_inv b

private theorem reach_slide (hr : Reachable l x y) : Reachable l (x*y⁻¹) y := by
  obtain ⟨⟨e, rfl, rfl⟩, hc⟩ := hr
  refine ⟨⟨(flip.trans slideFlip).trans e, ?_, ?_⟩, ?_⟩
  · change e (a*b⁻¹) = e a * (e b)⁻¹
    simp
  · change e (slideFlip (b⁻¹)) = e b
    rw [map_inv]
    change e (b⁻¹)⁻¹ = e b
    simp
  · calc l ⁅e a * (e b)⁻¹, e b⁆ = l ⁅e a,e b⁆ := congrArg l (by simp [commutatorElement_def, mul_assoc])
         _ = _ := hc

private theorem lengths_pos (h : IsPurelyHyperbolic l) (hr : Reachable l x y) :
    0 < l x ∧ 0 < l y ∧ 0 < l (x*y⁻¹) := by
  obtain ⟨⟨e, rfl, rfl⟩, _⟩ := hr
  obtain ⟨ha, hb, hab, _⟩ := generators_ne
  have ne_one {g : F₂} (hg : g ≠ 1) : e g ≠ 1 := by
    simpa only [map_one] using e.injective.ne hg
  refine ⟨h.2 _ (ne_one ha), h.2 _ (ne_one hb), h.2 _ ?_⟩
  simpa only [map_mul, map_inv] using ne_one hab

private theorem comm_bound (h : IsPseudoLength l) (hx : 0 < l x) (hy : 0 < l y)
    (hxy : l y ≤ l x) (hdpos : 0 < l (x*y⁻¹)) (he : l (x*y⁻¹) = l x - l y) :
    l ⁅x,y⁆ ≤ 2 * l x := by
  have hplus := length_mul_of_lt h hx hy (show l (x*y⁻¹) < l x + l y by linarith)
  have hop : l (x⁻¹*y) = l (x*y⁻¹) := by
    calc l (x⁻¹*y) = l (y⁻¹*x) := by simpa using length_inv h (y⁻¹*x)
         _ = _ := length_mul_comm h _ _
  have hsq : l ((x*y)*(x⁻¹*y)⁻¹) = 2*l x := by simpa [mul_assoc] using length_sq h x
  have ht : l ((x*y)*(x⁻¹*y)) ≤ 2*l x := by
    rcases h.2.2.2 (x*y) (x⁻¹*y) (by linarith) (by linarith) with ⟨heq, hlt⟩ | hm
    · linarith
    · have hh := (le_max_left _ _).trans hm.le
      linarith
  have hc := h.2.2.1 (x*y*x⁻¹) y
  change l (x*y*x⁻¹*y⁻¹) ≤ 2*l x
  rcases hc with heq | hm
  · rw [← heq]
    simpa [mul_assoc] using ht
  · have hh := (le_max_right _ _).trans hm
    rw [h.2.1 x y] at hh
    linarith only [hh, hxy]

def OrderedPair (l : F₂ → ℝ) (x y : F₂) : Prop :=
  l y ≤ l x ∧ l (x*y⁻¹) ≤ l (x*y)

private theorem orient_second (h : IsPseudoLength l) (hr : Reachable l x y) (hyx : l y ≤ l x) :
    ∃ u v, Reachable l u v ∧ OrderedPair l u v ∧ l u = l x ∧ l v = l y ∧
      min (l (u*v)) (l (u*v⁻¹)) = min (l (x*y)) (l (x*y⁻¹)) := by
  by_cases hd : l (x*y⁻¹) ≤ l (x*y)
  · exact ⟨x, y, hr, ⟨hyx, hd⟩, rfl, rfl, rfl⟩
  · have hd' := le_of_not_ge hd
    refine ⟨x, y⁻¹, reach_flip h hr, ⟨?_, ?_⟩, rfl, length_inv h y, ?_⟩
    · simpa [length_inv h] using hyx
    · simpa using hd'
    · simp [min_comm]

private theorem orient (h : IsPseudoLength l) (hr : Reachable l x y) :
    ∃ u v, Reachable l u v ∧ OrderedPair l u v ∧ l u = max (l x) (l y) ∧
      l v = min (l x) (l y) ∧ min (l (u*v)) (l (u*v⁻¹)) = min (l (x*y)) (l (x*y⁻¹)) := by
  rcases le_total (l y) (l x) with hyx | hxy
  · simpa only [max_eq_left hyx, min_eq_right hyx] using orient_second h hr hyx
  · obtain ⟨u,v,hr',ho,hu,hv,hm⟩ := orient_second h (reach_swap h hr) hxy
    have hinv : l (y*x⁻¹) = l (x*y⁻¹) := by simpa using length_inv h (x*y⁻¹)
    refine ⟨u,v,hr',ho,hu.trans (max_eq_right hxy).symm,hv.trans (min_eq_left hxy).symm,?_⟩
    rwa [length_mul_comm h y x, hinv] at hm

private def HasRepresentative (l : F₂ → ℝ) : Prop := ∃ e : F₂ ≃* F₂, IsNormalized (l ∘ e)

private theorem representative_of_cross (h : IsPurelyHyperbolic l) (hr : Reachable l x y)
    (hcross : max (l x) (l y) ≤ min (l (x*y)) (l (x*y⁻¹))) : HasRepresentative l := by
  obtain ⟨u,v,hr',⟨hvu,hmix⟩,hu,_,hm⟩ := orient h.1 hr
  obtain ⟨hup,hvp,_⟩ := lengths_pos h hr'
  have hus : l u ≤ l (u*v⁻¹) := by
    rw [← min_eq_right hmix, hm, hu]
    exact hcross
  obtain ⟨⟨e,rfl,rfl⟩,_⟩ := hr'
  refine ⟨e, ?_⟩
  simp only [IsNormalized, Function.comp_apply, map_mul, map_inv]
  refine ⟨hvp,hvu,?_⟩
  rcases h.1.2.2.2 (e a) (e b) hup hvp with ⟨he, hh⟩ | he
  · exact Or.inr ⟨he, hh.le⟩
  · rw [max_eq_left hmix] at he
    rcases hmix.eq_or_lt with same | diff
    · exact Or.inr ⟨same.symm, he.ge⟩
    · exact Or.inl ⟨he,diff,hus⟩

private theorem equality_of_no_rep (h : IsPurelyHyperbolic l) (hr : Reachable l x y)
    (ho : OrderedPair l x y) (hn : ¬ HasRepresentative l) : l (x*y⁻¹) = l x - l y := by
  obtain ⟨hyx, hmix⟩ := ho
  obtain ⟨_,hy,hd⟩ := lengths_pos h hr
  have hdx : l (x*y⁻¹) < l x := by
    by_contra! hc
    exact hn (representative_of_cross h hr (by rwa [max_eq_left hyx, min_eq_right hmix]))
  let z := x*y⁻¹
  have hzy : z*y = x := by simp [z]
  have hmax : max (l z) (l y) ≤ l x := max_le hdx.le hyx
  have no_next : ¬ l x ≤ l (z*y⁻¹) := by
    intro hle
    apply hn (representative_of_cross h (reach_slide hr) ?_)
    change max (l z) (l y) ≤ min (l (z*y)) (l (z*y⁻¹))
    rw [hzy]
    exact le_min hmax (hmax.trans hle)
  have hlt : l (z*y⁻¹) < l x := lt_of_not_ge no_next
  have hh := h.1.2.2.2 z y hd hy
  rw [hzy] at hh
  rcases hh with ⟨he, _⟩ | he
  · linarith
  · rw [max_eq_left hlt.le] at he
    change l z = _
    linarith

theorem normalized_basis (h : IsPurelyHyperbolic l) : ∃ e : F₂ ≃* F₂, IsNormalized (l ∘ e) := by
  change HasRepresentative l
  by_contra hn
  let S (X Y : ℝ) := ∃ x y, Reachable l x y ∧ OrderedPair l x y ∧ l x = X ∧ l y = Y
  have hstart : ∃ X Y, S X Y := by
    obtain ⟨x,y,hr,ho,_⟩ := orient h.1 (initial l)
    exact ⟨_,_,x,y,hr,ho,rfl,rfl⟩
  have hcomm := h.2 _ generators_ne.2.2.2
  apply OrzechowskiDescent.cannot_continue S (c := l ⁅a,b⁆ / 2) (by linarith) hstart
  intro X Y hs
  obtain ⟨x,y,hr,ho,rfl,rfl⟩ := hs
  obtain ⟨hx,hy,hd⟩ := lengths_pos h hr
  have he := equality_of_no_rep h hr ho hn
  have hb := comm_bound h.1 hx hy ho.1 hd he
  rw [hr.2] at hb
  obtain ⟨u,v,hr',ho',hu,hv,_⟩ := orient h.1 (reach_slide hr)
  rw [he] at hu hv
  exact ⟨hy, by linarith, u,v,hr',ho',hu,hv⟩

theorem pure_comp (h : IsPurelyHyperbolic l) (e : F₂ ≃* F₂) : IsPurelyHyperbolic (l ∘ e) := by
  refine ⟨⟨fun g => h.1.1 _, ?_, ?_, ?_⟩, ?_⟩
  · intro g j
    simpa only [Function.comp_apply, map_mul, map_inv] using h.1.2.1 (e g) (e j)
  · intro g j
    simpa only [Function.comp_apply, map_mul, map_inv] using h.1.2.2.1 (e g) (e j)
  · intro g j hg hj
    simpa only [Function.comp_apply, map_mul, map_inv] using h.1.2.2.2 (e g) (e j) hg hj
  · intro g hg
    exact h.2 _ (by simpa only [map_one] using e.injective.ne hg)

theorem normalized_exists (h : IsPurelyHyperbolic l) :
    ∃ l' : F₂ → ℝ, IsPurelyHyperbolic l' ∧ IsNormalized l' ∧ ∃ e : F₂ ≃* F₂, l' = l ∘ e := by
  obtain ⟨e, he⟩ := normalized_basis h
  exact ⟨l ∘ e, pure_comp h e, he, e, rfl⟩

end OrzechowskiExistence

/-!
Combinatorial estimates for the cyclic-word formula in Theorem 3.4 of
Orzechowski, arXiv:2504.18108v3. The signs and generators are encoded by bits.
-/

open scoped BigOperators

namespace OrzechowskiCyclic

private theorem hasDirectedSwitch {n : ℕ} [NeZero n] (f : Fin n → Bool)
    (a b : Fin n) (s : Bool) (ha : f a = s) (hb : f b = !s) :
    ∃ i, f i = s ∧ f (finRotate n i) ≠ s := by
  by_contra! missing
  have same (k : ℕ) : f ((finRotate n)^[k] a) = s := by
    induction k with
    | zero => exact ha
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact missing _ ih
  have h := same (b - a).val
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply] at h
  have hab : a + (b - a) = b := by abel
  rw [hab, hb] at h
  cases s <;> contradiction

private def switches {n : ℕ} (f : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => f i ≠ f (finRotate n i)

private theorem two_switches {n : ℕ} [NeZero n] (f : Fin n → Bool)
    (a b : Fin n) (hne : f a ≠ f b) : 2 ≤ (switches f).card := by
  have hab : f b = !(f a) := by
    cases ha : f a <;> cases hb : f b <;> simp_all
  have hba : f a = !(f b) := by rw [hab]; simp
  obtain ⟨i, hi, hi'⟩ := hasDirectedSwitch f a b (f a) rfl hab
  obtain ⟨j, hj, hj'⟩ := hasDirectedSwitch f b a (f b) rfl hba
  have ij : i ≠ j := by rintro rfl; exact hne (hi.symm.trans hj)
  rw [← Finset.card_pair ij]
  apply Finset.card_le_card
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl | ht
  · simpa [switches, hi, ne_comm] using hi'
  · have eq := Finset.mem_singleton.mp ht
    subst t
    simpa [switches, hj, ne_comm] using hj'

private def changeCost (x : ℝ) (u v : Bool) : ℝ := if u ≠ v then x else 0

private theorem cost_of_not_constant {n : ℕ} [NeZero n] (x : ℝ) (hx : 0 ≤ x)
    (f : Fin n → Bool) (a b : Fin n) (h : f a ≠ f b) :
    2 * x ≤ ∑ i, changeCost x (f i) (f (finRotate n i)) := by
  have hc : (2 : ℝ) ≤ ((switches f).card : ℝ) := by
    exact_mod_cast two_switches f a b h
  calc
    2 * x ≤ ((switches f).card : ℝ) * x := mul_le_mul_of_nonneg_right hc hx
    _ = ∑ i ∈ switches f, x := by simp [nsmul_eq_mul]
    _ = _ := Finset.sum_filter _ _

/-- A bit that never changes while following the single cycle is constant. -/
theorem constant_of_no_change {n : ℕ} [NeZero n] (f : Fin n → Bool)
    (stable : ∀ i, f i = f (finRotate n i)) (a b : Fin n) : f a = f b := by
  by_contra h
  have count := two_switches f a b h
  have none : switches f = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i
    simp only [switches, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact stable i
  simp [none] at count

/-- False denotes generator a; true denotes generator b. -/
def edgeCost (α β γ δ : ℝ) (g s h t : Bool) : ℝ :=
  if g = h then (if g then 2 * β else 2 * α)
  else if s = t then γ else δ

/-- The right side of the source's cyclic formula is twice the length. -/
def twiceLength {n : ℕ} (α β γ δ : ℝ) (g s : Fin n → Bool) : ℝ :=
  ∑ i, edgeCost α β γ δ (g i) (s i) (g (finRotate n i)) (s (finRotate n i))

/-- A cyclic word using both generators has length at least the longer
generator length, for either normalized parameter region. -/
theorem mixed_bound {n : ℕ} [NeZero n] (g s : Fin n → Bool) (a b : Fin n)
    (hg : g a ≠ g b) (α β γ δ : ℝ) (hβ : 0 ≤ β) (hα : β ≤ α)
    (hγ : α ≤ γ) (hδ : α ≤ δ) :
    2 * α ≤ twiceLength α β γ δ g s := by
  apply (cost_of_not_constant α (hβ.trans hα) g a b hg).trans
  apply Finset.sum_le_sum
  intro i _
  by_cases he : g i = g (finRotate n i)
  · simp only [changeCost, he, ne_self_iff_false, if_false, edgeCost, if_true]
    split <;> linarith
  · by_cases hs : s i = s (finRotate n i)
    · simpa only [changeCost, edgeCost, if_pos he, if_neg he, if_pos hs] using hγ
    · simpa only [changeCost, edgeCost, if_pos he, if_neg he, if_neg hs] using hδ

private theorem two_costs (α β γ δ : ℝ) (hβ : 0 ≤ β) (hα : β ≤ α)
    (g s h t : Bool) (reduced : g = h → s = t) :
    changeCost δ s t + changeCost γ (s.xor g) (t.xor h) ≤
      edgeCost α β γ δ g s h t := by
  cases g <;> cases h <;> cases s <;> cases t <;>
    simp_all [edgeCost, changeCost] <;> linarith

/-- A cyclically reduced word containing both a-signs has at least two
equal-sign and two opposite-sign cost transitions. This applies in particular
to nonempty cyclically reduced words with both exponent sums zero. -/
theorem derived_bound {n : ℕ} [NeZero n] (g s : Fin n → Bool)
    (red : ∀ i, g i = g (finRotate n i) → s i = s (finRotate n i))
    (a b : Fin n) (hga : g a = false) (hgb : g b = false) (hs : s a ≠ s b)
    (α β γ δ : ℝ) (hβ : 0 ≤ β) (hα : β ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) :
    2 * (γ + δ) ≤ twiceLength α β γ δ g s := by
  have original := cost_of_not_constant δ hδ s a b hs
  let flipped (i : Fin n) := (s i).xor (g i)
  have hf : flipped a ≠ flipped b := by simpa [flipped, hga, hgb] using hs
  have flip := cost_of_not_constant γ hγ flipped a b hf
  calc
    2 * (γ + δ) ≤ (∑ i, changeCost δ (s i) (s (finRotate n i))) +
        ∑ i, changeCost γ (flipped i) (flipped (finRotate n i)) := by linarith
    _ = ∑ i, (changeCost δ (s i) (s (finRotate n i)) +
        changeCost γ (flipped i) (flipped (finRotate n i))) :=
      Finset.sum_add_distrib.symm
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      two_costs α β γ δ hβ hα _ _ _ _ (red i)

def Normalized (α β γ δ : ℝ) : Prop :=
  (γ = α + β ∧ δ < γ ∧ α ≤ δ) ∨ (γ = δ ∧ α + β ≤ γ)

/-- The length sum separates the two regions, including their shared limiting
boundary. Together with α and β it recovers both labeled product lengths. -/
theorem recover {α β γ δ γ' δ' : ℝ} (h : Normalized α β γ δ)
    (h' : Normalized α β γ' δ') (hz : γ + δ = γ' + δ') :
    γ = γ' ∧ δ = δ' := by
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2⟩ <;>
    rcases h' with ⟨h1',h2',h3'⟩ | ⟨h1',h2'⟩ <;> constructor <;> linarith

end OrzechowskiCyclic

/-! Free-group and cyclic-word parts of the orbit-invariant argument. -/

namespace OrzechowskiGroup

open OrzechowskiCyclic
open scoped BigOperators

abbrev F := FreeGroup (Fin 2)
abbrev Letter := Fin 2 × Bool
abbrev Word := List Letter

def generatorBits (w : Word) (i : Fin w.length) : Bool :=
  decide ((w.get i).1 = 1)

def signBits (w : Word) (i : Fin w.length) : Bool := (w.get i).2

theorem cyclicRepresentative (g : F) (hg : g ≠ 1) :
    ∃ w : Word, w ≠ [] ∧ FreeGroup.IsCyclicallyReduced w ∧
      ∃ u : F, g = u * FreeGroup.mk w * u⁻¹ := by
  let w := FreeGroup.reduceCyclically g.toWord
  let u : F := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator g.toWord)
  have hu : u * FreeGroup.mk w * u⁻¹ = g := by
    simp only [u, w, FreeGroup.mul_mk, FreeGroup.inv_mk,
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, FreeGroup.mk_toWord]
  refine ⟨w, ?_, FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord,
    u, hu.symm⟩
  intro he
  rw [he, ← FreeGroup.one_eq_mk] at hu
  exact hg (by simpa using hu.symm)

private theorem equal_gen_of_equal_bits {w : Word} {i j : Fin w.length}
    (he : generatorBits w i = generatorBits w j) : (w.get i).1 = (w.get j).1 := by
  have aux (x y : Fin 2) (h : decide (x = 1) = decide (y = 1)) : x = y := by
    revert h
    fin_cases x <;> fin_cases y <;> decide
  exact aux _ _ he

private theorem rotate_value {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases e : i = Fin.last n
    · subst i
      simp
    · have hi := Fin.val_lt_last e
      simp only [if_neg e, if_pos (show i.val + 1 < n + 1 by omega)]

theorem reduced_adjacent {w : Word} (h : FreeGroup.IsCyclicallyReduced w)
    (i : Fin w.length) :
    generatorBits w i = generatorBits w (finRotate w.length i) →
      signBits w i = signBits w (finRotate w.length i) := by
  intro hg
  have he := equal_gen_of_equal_bits hg
  let : NeZero w.length := i.neZero
  by_cases hi : i.val + 1 < w.length
  · have index : finRotate w.length i = ⟨i.val + 1, hi⟩ := by
      apply Fin.ext
      rw [rotate_value, if_pos hi]
    rw [index] at he ⊢
    exact (List.isChain_iff_getElem.mp h.1) i.val hi he
  · have hn : w ≠ [] := by
      intro hn
      have := i.isLt
      simp [hn] at this
    have last : i.val = w.length - 1 := by have := i.isLt; omega
    have wrap : finRotate w.length i = 0 := by
      apply Fin.ext
      rw [rotate_value, if_neg hi]
      rfl
    rw [wrap] at he ⊢
    apply h.2 (w.get i) _ (w.get 0) _ he
    · rw [List.getLast?_eq_some_getLast hn, Option.mem_some_iff]
      rw [List.getLast_eq_getElem]
      simp [List.get_eq_getElem, last]
    · rw [List.head?_eq_some_head hn, Option.mem_some_iff, List.head_eq_getElem]
      rfl

def exponent (j : Fin 2) : F →* Multiplicative ℤ :=
  FreeGroup.lift fun x => Multiplicative.ofAdd (if x = j then 1 else 0)

def digit (j : Fin 2) (x : Letter) : ℤ :=
  if x.1 = j then (if x.2 then 1 else -1) else 0

theorem exponent_mk (j : Fin 2) (w : Word) :
    (exponent j (FreeGroup.mk w)).toAdd = ∑ i : Fin w.length, digit j (w.get i) := by
  have aux : (exponent j (FreeGroup.mk w)).toAdd = (w.map (digit j)).sum := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      have he : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := rfl
      rw [he, map_mul, toAdd_mul, ih]
      have hx : (exponent j (FreeGroup.mk [x])).toAdd = digit j x := by
        rcases x with ⟨k,s⟩
        cases s <;> by_cases h : k = j <;> simp [exponent, FreeGroup.lift_mk, digit, h]
      simp [hx]
  rw [aux, ← Fin.sum_ofFn]
  congr 1
  exact (List.ofFn_getElem_eq_map w (digit j)).symm

theorem exponent_conj (j : Fin 2) (u v : F) :
    exponent j (u * v * u⁻¹) = exponent j v := by simp

private theorem signs_at_letter {w : Word} (j : Fin 2)
    (hz : (∑ i : Fin w.length, digit j (w.get i)) = 0)
    (a : Fin w.length) (ha : (w.get a).1 = j) :
    (∃ i, (w.get i).1 = j ∧ (w.get i).2 = true) ∧
    (∃ i, (w.get i).1 = j ∧ (w.get i).2 = false) := by
  constructor
  · by_contra! no
    have le (i : Fin w.length) : digit j (w.get i) ≤ 0 := by
      by_cases hi : (w.get i).1 = j
      · simp only [digit, if_pos hi, if_neg (no i hi)]; norm_num
      · simp only [digit, if_neg hi, le_refl]
    have neg := Finset.sum_neg' (s := Finset.univ) (f := fun i => digit j (w.get i))
      (fun i _ => le i) ⟨a, Finset.mem_univ _, by
        simp only [digit, if_pos ha, if_neg (no a ha)]; norm_num⟩
    linarith
  · by_contra! no
    have yes (i : Fin w.length) (hi : (w.get i).1 = j) : (w.get i).2 = true := by
      cases hb : (w.get i).2
      · exact False.elim (no i hi hb)
      · rfl
    have ge (i : Fin w.length) : 0 ≤ digit j (w.get i) := by
      by_cases hi : (w.get i).1 = j
      · simp only [digit, if_pos hi, if_pos (yes i hi)]; norm_num
      · simp only [digit, if_neg hi, le_refl]
    have pos := Finset.sum_pos' (s := Finset.univ) (f := fun i => digit j (w.get i))
      (fun i _ => ge i) ⟨a, Finset.mem_univ _, by
        simp only [digit, if_pos ha, if_pos (yes a ha)]; norm_num⟩
    linarith

def Formula (l : F → ℝ) (α β γ δ : ℝ) : Prop :=
  ∀ w : Word, FreeGroup.IsCyclicallyReduced w → w ≠ [] →
    2 * l (FreeGroup.mk w) = twiceLength α β γ δ (generatorBits w) (signBits w)

def a : F := FreeGroup.of (0 : Fin 2)
def b : F := FreeGroup.of (1 : Fin 2)
def comm : F := a * b * a⁻¹ * b⁻¹
def commWord : Word := [(0,true), (1,true), (0,false), (1,false)]

structure Parameters where
  α : ℝ
  β : ℝ
  γ : ℝ
  δ : ℝ

/-- Bookkeeping for a normalized length whose signed-letter formula is known. -/
structure Realizes (l : F → ℝ) (p : Parameters) : Prop where
  one : l 1 = 0
  conj : ∀ u v, l (u * v * u⁻¹) = l v
  genA : l a = p.α
  genB : l b = p.β
  pos : 0 < p.β
  sorted : p.β ≤ p.α
  normalized : Normalized p.α p.β p.γ p.δ
  formula : Formula l p.α p.β p.γ p.δ

private theorem product_bounds {l : F → ℝ} {p : Parameters} (h : Realizes l p) :
    p.α ≤ p.γ ∧ p.α ≤ p.δ := by
  have β := h.pos
  rcases h.normalized with ⟨g,d,le⟩ | ⟨e,le⟩ <;> constructor <;> linarith

private theorem pureWeight {n : ℕ} (g s : Fin n → Bool) {t : Bool}
    (ht : ∀ i, g i = t) (α β γ δ : ℝ) :
    twiceLength α β γ δ g s = (n : ℝ) * (if t then 2 * β else 2 * α) := by
  simp [twiceLength, edgeCost, ht, nsmul_eq_mul]

private theorem noAExponent {w : Word} (hall : ∀ i, generatorBits w i = true) :
    exponent 0 (FreeGroup.mk w) = 1 := by
  apply Multiplicative.toAdd.injective
  rw [exponent_mk]
  change (∑ i : Fin w.length, digit 0 (w.get i)) = 0
  apply Finset.sum_eq_zero
  intro i _
  have hg : (w.get i).1 = 1 := of_decide_eq_true (hall i)
  have he : (w.get i).1 ≠ 0 := by rw [hg]; decide
  simp only [digit, if_neg he]

private theorem word_lower_short {l : F → ℝ} {p : Parameters}
    (h : Realizes l p) (w : Word) (hw : FreeGroup.IsCyclicallyReduced w) (hne : w ≠ []) :
    p.β ≤ l (FreeGroup.mk w) ∧ (l (FreeGroup.mk w) < p.α → exponent 0 (FreeGroup.mk w) = 1) := by
  let : NeZero w.length := ⟨by simpa using hne⟩
  have hp := h.formula w hw hne
  have len : (1 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast List.length_pos_iff.mpr hne
  have hβ := h.pos
  have hα := h.sorted
  by_cases allB : ∀ i, generatorBits w i = true
  · have pure := pureWeight (generatorBits w) (signBits w) allB p.α p.β p.γ p.δ
    simp only [if_true] at pure
    have lb := mul_le_mul_of_nonneg_right len (show 0 ≤ 2 * p.β by linarith)
    exact ⟨by nlinarith only [lb, hp, pure], fun _ => noAExponent allB⟩
  by_cases allA : ∀ i, generatorBits w i = false
  · have pure := pureWeight (generatorBits w) (signBits w) allA p.α p.β p.γ p.δ
    simp only [Bool.false_eq_true, if_false] at pure
    have lb := mul_le_mul_of_nonneg_right len (show 0 ≤ 2 * p.α by linarith)
    have large : p.α ≤ l (FreeGroup.mk w) := by nlinarith only [lb, hp, pure]
    exact ⟨hα.trans large, fun small => (not_lt_of_ge large small).elim⟩
  obtain ⟨i, hi⟩ := not_forall.mp allB
  obtain ⟨j, hj⟩ := not_forall.mp allA
  have different : generatorBits w i ≠ generatorBits w j := by
    cases h1 : generatorBits w i <;> cases h2 : generatorBits w j <;> simp_all
  have mix := mixed_bound (generatorBits w) (signBits w) i j different
    p.α p.β p.γ p.δ hβ.le hα (product_bounds h).1 (product_bounds h).2
  have large : p.α ≤ l (FreeGroup.mk w) := by linarith only [mix, hp]
  exact ⟨hα.trans large, fun small => (not_lt_of_ge large small).elim⟩

theorem lower_short {l : F → ℝ} {p : Parameters} (h : Realizes l p) (g : F)
    (hg : g ≠ 1) :
    p.β ≤ l g ∧ (l g < p.α → exponent 0 g = 1) := by
  obtain ⟨w, hw, cyclic, u, rfl⟩ := cyclicRepresentative g hg
  rw [h.conj, exponent_conj]
  exact word_lower_short h w cyclic hw

def ZeroCharacters (g : F) : Prop := ∀ e : F →* Multiplicative ℤ, e g = 1

theorem zeroComm : ZeroCharacters comm := by
  intro χ
  simp [comm]

theorem eqCommWord : comm = FreeGroup.mk commWord := rfl
theorem commNontrivial : comm ≠ 1 := by decide
theorem nontrivialA : a ≠ 1 := by decide
theorem nontrivialB : b ≠ 1 := by decide

private theorem reachesA {w : Word} (hw : FreeGroup.IsCyclicallyReduced w)
    (hne : w ≠ []) (z : ZeroCharacters (FreeGroup.mk w)) :
    ∃ i j, generatorBits w i = false ∧ generatorBits w j = false ∧ signBits w i ≠ signBits w j := by
  let : NeZero w.length := ⟨by simpa using hne⟩
  have balanced (q : Fin 2) : (∑ i : Fin w.length, digit q (w.get i)) = 0 := by
    rw [← exponent_mk, z (exponent q)]
    rfl
  by_cases ex : ∃ i : Fin w.length, (w.get i).1 = 0
  · obtain ⟨u, hu⟩ := ex
    obtain ⟨⟨i,hi,si⟩,⟨j,hj,sj⟩⟩ := signs_at_letter 0 (balanced 0) u hu
    refine ⟨i,j,?_,?_,?_⟩
    · change decide ((w.get i).1 = 1) = false
      rw [hi]
      decide
    · change decide ((w.get j).1 = 1) = false
      rw [hj]
      decide
    · change (w.get i).2 ≠ (w.get j).2
      rw [si,sj]
      decide
  · have allB (i : Fin w.length) : (w.get i).1 = 1 := by
      have h0 : (w.get i).1 ≠ 0 := fun h => ex ⟨i,h⟩
      have aux : ∀ j : Fin 2, j ≠ 0 → j = 1 := by decide
      exact aux _ h0
    have gen (i : Fin w.length) : generatorBits w i = true := by
      change decide ((w.get i).1 = 1) = true
      exact decide_eq_true (allB i)
    have const (i : Fin w.length) := reduced_adjacent hw i ((gen i).trans (gen _).symm)
    obtain ⟨⟨i,_,si⟩,⟨j,_,sj⟩⟩ := signs_at_letter 1 (balanced 1) 0 (allB 0)
    have eq := constant_of_no_change (signBits w) const i j
    change (w.get i).2 = (w.get j).2 at eq
    rw [si,sj] at eq
    contradiction

theorem derived_lower {l : F → ℝ} {p : Parameters} (h : Realizes l p)
    (g : F) (hg : g ≠ 1) (z : ZeroCharacters g) : p.γ + p.δ ≤ l g := by
  obtain ⟨w, hne, hw, u, rfl⟩ := cyclicRepresentative g hg
  have zw : ZeroCharacters (FreeGroup.mk w) := by
    intro χ
    simpa [mul_right_comm] using z χ
  let : NeZero w.length := ⟨by simpa using hne⟩
  obtain ⟨i,j,hi,hj,hs⟩ := reachesA hw hne zw
  have hα := h.pos.le.trans h.sorted
  obtain ⟨hγ,hδ⟩ := product_bounds h
  have lb := derived_bound (generatorBits w) (signBits w) (reduced_adjacent hw) i j hi hj hs
    p.α p.β p.γ p.δ h.pos.le h.sorted (hα.trans hγ) (hα.trans hδ)
  have formula := h.formula w hw hne
  rw [h.conj]
  linarith only [lb, formula]

private theorem comm_cyclic : FreeGroup.IsCyclicallyReduced commWord := by
  simp [FreeGroup.IsCyclicallyReduced, FreeGroup.IsReduced, commWord, List.isChain_cons_cons]

theorem comm_length {l : F → ℝ} {p : Parameters} (h : Realizes l p) :
    l comm = p.γ + p.δ := by
  have hc := h.formula commWord comm_cyclic (by decide)
  have concrete : twiceLength p.α p.β p.γ p.δ (generatorBits commWord) (signBits commWord) =
      p.γ + p.δ + p.γ + p.δ := by
    change (∑ i : Fin 4, edgeCost p.α p.β p.γ p.δ (generatorBits commWord i)
      (signBits commWord i) (generatorBits commWord (finRotate 4 i))
      (signBits commWord (finRotate 4 i))) = _
    rw [Fin.sum_univ_four]
    rfl
  rw [concrete, ← eqCommWord] at hc
  linarith

private theorem transported_nontrivial (e : F ≃* F) {g : F} (hg : g ≠ 1) : e g ≠ 1 :=
  fun h => hg (e.injective (h.trans e.map_one.symm))

theorem generator_bound {l : F → ℝ} {p : Parameters} (h : Realizes l p) (e : F ≃* F) :
    p.α ≤ max (l (e a)) (l (e b)) := by
  by_contra! ht
  have ha := (lower_short h (e a) (transported_nontrivial e nontrivialA)).2
    (lt_of_le_of_lt (le_max_left _ _) ht)
  have hb := (lower_short h (e b) (transported_nontrivial e nontrivialB)).2
    (lt_of_le_of_lt (le_max_right _ _) ht)
  let χ := (exponent 0).comp e.toMonoidHom
  have vanish : χ = 1 := by
    apply FreeGroup.ext_hom
    intro j
    fin_cases j
    · exact ha
    · exact hb
  have eq := DFunLike.congr_fun vanish (e.symm a)
  change exponent 0 (e (e.symm a)) = 1 at eq
  rw [e.apply_symm_apply] at eq
  change Multiplicative.ofAdd (1 : ℤ) = 1 at eq
  exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) eq

/-- Each orbit comparison preserves the two generator minima and the
minimum over nontrivial elements whose integral characters all vanish. -/
private theorem compare_one_way {l l' : F → ℝ} {p q : Parameters}
    (h : Realizes l p) (h' : Realizes l' q) (e : F ≃* F)
    (orb : ∀ x, l' x = l (e x)) :
    p.α ≤ q.α ∧ p.β ≤ q.β ∧ p.γ + p.δ ≤ q.γ + q.δ := by
  have ha := generator_bound h e
  rw [← orb, ← orb, h'.genA, h'.genB, max_eq_left h'.sorted] at ha
  have hb := (lower_short h (e b) (transported_nontrivial e nontrivialB)).1
  rw [← orb, h'.genB] at hb
  have z : ZeroCharacters (e comm) := fun χ => zeroComm (χ.comp e.toMonoidHom)
  have hc := derived_lower h (e comm) (transported_nontrivial e commNontrivial) z
  rw [← orb, comm_length h'] at hc
  exact ⟨ha,hb,hc⟩

theorem orbit_uniqueness {l l' : F → ℝ} {p q : Parameters}
    (h : Realizes l p) (h' : Realizes l' q) (e : F ≃* F)
    (orb : ∀ x, l' x = l (e x)) : l = l' := by
  obtain ⟨ha,hb,hc⟩ := compare_one_way h h' e orb
  have rev (x : F) : l x = l' (e.symm x) := by rw [orb, e.apply_symm_apply]
  obtain ⟨ha',hb',hc'⟩ := compare_one_way h' h e.symm rev
  have eA := ha.antisymm ha'
  have eB := hb.antisymm hb'
  have eSum := hc.antisymm hc'
  have qnormal := h'.normalized
  rw [← eA, ← eB] at qnormal
  obtain ⟨eC,eD⟩ := recover h.normalized qnormal eSum
  funext g
  by_cases hg : g = 1
  · simpa [hg] using h.one.trans h'.one.symm
  obtain ⟨w, hw, hcyc, u, rfl⟩ := cyclicRepresentative g hg
  rw [h.conj, h'.conj]
  have f1 := h.formula w hcyc hw
  have f2 := h'.formula w hcyc hw
  rw [← eA, ← eB, ← eC, ← eD] at f2
  linarith only [f1,f2]

end OrzechowskiGroup

/-!
The reduction of the exact project goal to the two published inputs in
Orzechowski, arXiv:2504.18108v3. The existence input is Theorem 4.6 together
with Remark 4.7. The cyclic formula input is Theorem 3.4 restricted to the
normalized pairs, which satisfy Definition 2.6.
-/

namespace OrzechowskiFromPublished

open OMA.S_arxiv_2504_18108
open OrzechowskiGroup
open scoped BigOperators

def normalizedExists : Prop :=
  ∀ l : F₂ → ℝ, IsPurelyHyperbolic l →
    ∃ l' : F₂ → ℝ, IsPurelyHyperbolic l' ∧ IsNormalized l' ∧
      ∃ σ : F₂ ≃* F₂, l' = l ∘ σ

/-- Interpret a signed letter in the fixed basis of the free group. -/
def asGroup (x : Letter) : F :=
  if x.2 then FreeGroup.of x.1 else (FreeGroup.of x.1)⁻¹

def normalizedWordFormula : Prop :=
  ∀ l : F₂ → ℝ, IsPurelyHyperbolic l → IsNormalized l →
    ∀ w : Word, FreeGroup.IsCyclicallyReduced w → w ≠ [] →
      2 * l (FreeGroup.mk w) =
        ∑ i : Fin w.length, l (asGroup (w.get i) * asGroup (w.get (finRotate w.length i)))

theorem interpret (w : Word) (i : Fin w.length) :
    asGroup (w.get i) = OrzechowskiBasic.letter a b (generatorBits w i) (signBits w i) := by
  have aux : ∀ x : Letter, asGroup x = OrzechowskiBasic.letter a b (decide (x.1 = 1)) x.2 := by
    rintro ⟨j,s⟩
    fin_cases j <;> cases s <;> rfl
  exact aux _

theorem cyclicFormula (wordFormula : normalizedWordFormula)
    {l : F₂ → ℝ} (hl : IsPurelyHyperbolic l) (hn : IsNormalized l) :
    Formula l (l a) (l b) (l (a*b)) (l (a*b⁻¹)) := by
  intro w hw he
  rw [wordFormula l hl hn w hw he]
  apply Finset.sum_congr rfl
  intro i _
  rw [interpret, interpret]
  exact OrzechowskiBasic.length_letters hl.1 a b _ _ _ _ (reduced_adjacent hw i)

private def parameters (l : F₂ → ℝ) : Parameters := ⟨l a,l b,l (a*b),l (a*b⁻¹)⟩

theorem realizes (wordFormula : normalizedWordFormula) {l : F₂ → ℝ}
    (hl : IsPurelyHyperbolic l) (hn : IsNormalized l) : Realizes l (parameters l) := by
  exact ⟨OrzechowskiBasic.length_one hl.1, hl.1.2.1, rfl, rfl,
    hn.1, hn.2.1, hn.2.2, cyclicFormula wordFormula hl hn⟩

theorem exact_target (existence : normalizedExists) (wordFormula : normalizedWordFormula) :
    type_of% @OMA.S_arxiv_2504_18108.main := by
  intro l hl
  obtain ⟨q,hq⟩ := existence l hl
  refine ⟨q,hq,?_⟩
  intro p hp
  obtain ⟨hqPure,hqNorm,e,he⟩ := hq
  obtain ⟨hpPure,hpNorm,f,hf⟩ := hp
  apply (orbit_uniqueness (realizes wordFormula hqPure hqNorm)
    (realizes wordFormula hpPure hpNorm) (f.trans e.symm) ?_).symm
  intro x
  rw [he,hf]
  simp

end OrzechowskiFromPublished

/-!
Theorem 3.4 for cyclically reduced words without a repeated signed letter.
The four-letter case is the commutator calculation from Case 1 of its proof.
-/

namespace OrzechowskiDistinct

open OMA.S_arxiv_2504_18108 OrzechowskiGroup OrzechowskiFromPublished OrzechowskiBasic
open scoped BigOperators

def cycleSum (l : F → ℝ) (w : Word) : ℝ :=
  ∑ i : Fin w.length, l (asGroup (w.get i) * asGroup (w.get (finRotate w.length i)))

def FormulaAt (l : F → ℝ) (w : Word) : Prop := 2 * l (FreeGroup.mk w) = cycleSum l w

def invLetter (x : Letter) : Letter := (x.1, !x.2)

theorem asGroup_inv (x : Letter) : asGroup (invLetter x) = (asGroup x)⁻¹ := by
  rcases x with ⟨j,s⟩
  cases s <;> simp [asGroup,invLetter]

theorem mk_cons (x : Letter) (w : Word) :
    FreeGroup.mk (x :: w) = asGroup x * FreeGroup.mk w := by
  have h : FreeGroup.mk [x] = asGroup x := by
    rcases x with ⟨i,s⟩
    cases s <;> rfl
  rw [← h]
  rfl

theorem one_letter {l : F → ℝ} (hl : IsPseudoLength l) (x : Letter) :
    FormulaAt l [x] := by
  have h : FreeGroup.mk [x] = asGroup x := by simp only [mk_cons, ← FreeGroup.one_eq_mk, mul_one]
  change 2 * l (FreeGroup.mk [x]) = ∑ i : Fin 1, _
  rw [Fin.sum_univ_one, h]
  exact (length_sq hl (asGroup x)).symm

theorem two_letters {l : F → ℝ} (hl : IsPseudoLength l) (x y : Letter) :
    FormulaAt l [x,y] := by
  change 2 * l (FreeGroup.mk [x,y]) = ∑ i : Fin 2, _
  rw [Fin.sum_univ_two]
  change 2 * l (FreeGroup.mk [x,y]) = l (asGroup x * asGroup y) + l (asGroup y * asGroup x)
  simp only [mk_cons, ← FreeGroup.one_eq_mk, mul_one]
  rw [length_mul_comm hl (asGroup y) (asGroup x)]
  ring

private def good (w : Word) : Prop := ∀ i : Fin w.length,
  generatorBits w i = generatorBits w (finRotate w.length i) →
    signBits w i = signBits w (finRotate w.length i)

private theorem impossible_three (x y z : Letter) (d : [x,y,z].Nodup)
    (h : good [x,y,z]) : False := by
  have enumerate : ∀ x y z : Letter, [x,y,z].Nodup → good [x,y,z] → False := by
    unfold good
    decide
  exact enumerate x y z d h

set_option maxRecDepth 8192 in
private theorem classify_four (x y z t : Letter) (d : [x,y,z,t].Nodup)
    (h : good [x,y,z,t]) : x.1 ≠ y.1 ∧ z = invLetter x ∧ t = invLetter y := by
  have enumerate : ∀ x y z t : Letter, [x,y,z,t].Nodup → good [x,y,z,t] →
      x.1 ≠ y.1 ∧ z = invLetter x ∧ t = invLetter y := by
    unfold good
    decide
  exact enumerate x y z t d h

private theorem general_comm {l : F → ℝ} (hl : IsPseudoLength l) (x y : F)
    (hp : 0 < l (x * y)) (hq : 0 < l (x⁻¹ * y))
    (hx : 2*l x < l (x*y) + l (x⁻¹*y)) (hy : 2*l y < l (x*y) + l (x⁻¹*y)) :
    l (x*y*x⁻¹*y⁻¹) = l (x*y) + l (x⁻¹*y) := by
  have cancel : x*y*(x⁻¹*y)⁻¹ = x*x := by group
  have first := length_mul_of_lt hl hp hq (by rwa [cancel, length_sq hl x])
  have positive : l (x*y*x⁻¹*y) = l (x*y) + l (x⁻¹*y) := by
    simpa only [mul_assoc] using first
  rcases hl.2.2.1 (x*y*x⁻¹) y⁻¹ with eq | weak
  · rw [inv_inv] at eq
    exact eq.trans positive
  · rw [inv_inv, hl.2.1, length_inv hl] at weak
    have impossible := (le_max_right _ _).trans weak
    linarith

private def bit (x : Letter) : Bool := decide (x.1 = 1)

private theorem distinctBits {x y : Letter} (h : x.1 ≠ y.1) : bit x ≠ bit y := by
  have finite : ∀ x y : Letter, x.1 ≠ y.1 → bit x ≠ bit y := by decide
  exact finite _ _ h

private theorem asLetter (x : Letter) :
    asGroup x = OrzechowskiBasic.letter a b (bit x) x.2 := by
  rcases x with ⟨j,s⟩
  fin_cases j <;> cases s <;> rfl

private theorem letter_bound {l : F → ℝ} (hl : IsPseudoLength l) (hn : IsNormalized l)
    (x : Letter) : l (asGroup x) ≤ l a := by
  have hβ : l b ≤ l a := hn.2.1
  rcases x with ⟨j,s⟩
  fin_cases j <;> cases s <;> simp only [asGroup, Bool.false_eq_true,
    if_false, if_true, length_inv hl] <;> first | exact le_rfl | exact hβ

private theorem transition {l : F → ℝ} (hl : IsPseudoLength l) (x y : Letter)
    (diff : x.1 ≠ y.1) :
    l (asGroup x * asGroup y) = if x.2 = y.2 then l (a*b) else l (a*b⁻¹) := by
  have db := distinctBits diff
  rw [asLetter x, asLetter y, length_letters hl _ _ _ _ _ _ (fun e => (db e).elim), if_neg db]

theorem comm_word {l : F → ℝ} (h : IsPurelyHyperbolic l) (hn : IsNormalized l)
    (x y : Letter) (diff : x.1 ≠ y.1) :
    FormulaAt l [x,y,invLetter x,invLetter y] := by
  have hPosB : 0 < l b := hn.1
  have hBA : l b ≤ l a := hn.2.1
  have hnorm : OrzechowskiCyclic.Normalized (l a) (l b) (l (a*b)) (l (a*b⁻¹)) := hn.2.2
  have large : 2*l a < l (a*b)+l (a*b⁻¹) ∧ 0 < l (a*b) ∧ 0 < l (a*b⁻¹) := by
    rcases hnorm with ⟨he,_,hs⟩ | ⟨he,hs⟩ <;> refine ⟨?_,?_,?_⟩ <;> linarith
  have tr := transition h.1 x y diff
  have tri := transition h.1 (invLetter x) y diff
  rw [asGroup_inv] at tri
  change l ((asGroup x)⁻¹ * asGroup y) = if (!x.2) = y.2 then l (a*b) else l (a*b⁻¹) at tri
  have upper : l (asGroup x * asGroup y) + l ((asGroup x)⁻¹ * asGroup y) =
      l (a*b) + l (a*b⁻¹) := by
    rw [tr,tri]
    cases hx : x.2 <;> cases hy : y.2 <;> simp [add_comm]
  have p1 : 0 < l (asGroup x * asGroup y) := by rw [tr]; split <;> tauto
  have p2 : 0 < l ((asGroup x)⁻¹ * asGroup y) := by rw [tri]; split <;> tauto
  have boundX := letter_bound h.1 hn x
  have boundY := letter_bound h.1 hn y
  have comm := general_comm h.1 (asGroup x) (asGroup y) p1 p2
    (by linarith only [large.1,boundX,upper]) (by linarith only [large.1,boundY,upper])
  change 2 * l (FreeGroup.mk [x,y,invLetter x,invLetter y]) = ∑ i : Fin 4, _
  rw [Fin.sum_univ_four]
  change 2 * l (FreeGroup.mk [x,y,invLetter x,invLetter y]) =
    l (asGroup x * asGroup y) + l (asGroup y * asGroup (invLetter x)) +
    l (asGroup (invLetter x) * asGroup (invLetter y)) + l (asGroup (invLetter y) * asGroup x)
  simp only [mk_cons, ← FreeGroup.one_eq_mk, mul_one, asGroup_inv]
  let X := asGroup x
  let Y := asGroup y
  change 2 * l (X * (Y * (X⁻¹ * Y⁻¹))) =
    l (X*Y) + l (Y*X⁻¹) + l (X⁻¹*Y⁻¹) + l (Y⁻¹*X)
  have eq1 : l (Y*X⁻¹) = l (X⁻¹*Y) := length_mul_comm h.1 _ _
  have eq2 : l (X⁻¹*Y⁻¹) = l (X*Y) := by
    simpa using (length_inv h.1 (Y*X)).trans (length_mul_comm h.1 _ _)
  have eq3 : l (Y⁻¹*X) = l (X⁻¹*Y) := by simpa using length_inv h.1 (X⁻¹*Y)
  change l (X*Y*X⁻¹*Y⁻¹) = l (X*Y) + l (X⁻¹*Y) at comm
  rw [← mul_assoc, ← mul_assoc, comm,eq1,eq2,eq3]
  ring

theorem distinct_formula {l : F → ℝ} (h : IsPurelyHyperbolic l) (hn : IsNormalized l)
    (w : Word) (nd : w.Nodup) (red : FreeGroup.IsCyclicallyReduced w) (ne : w ≠ []) :
    FormulaAt l w := by
  have small : w.length ≤ 4 := by simpa using nd.length_le_card
  have ok : good w := reduced_adjacent red
  match w with
  | [] => contradiction
  | [x] => exact one_letter h.1 x
  | [x,y] => exact two_letters h.1 x y
  | [x,y,z] => exact (impossible_three x y z nd ok).elim
  | [x,y,z,t] =>
    obtain ⟨diff,rfl,rfl⟩ := classify_four x y z t nd ok
    exact comm_word h hn x y diff
  | _::_::_::_::_::_ => simp at small; omega

end OrzechowskiDistinct

/-! Rotate an arbitrary repeated signed letter to the start of two shorter
cyclically reduced blocks. -/

namespace OrzechowskiSplit

open OMA.S_arxiv_2504_18108 OrzechowskiGroup OrzechowskiBasic

theorem cyclic_iff_square (w : Word) :
    FreeGroup.IsCyclicallyReduced w ↔ FreeGroup.IsReduced (w ++ w) := by
  simp only [FreeGroup.IsCyclicallyReduced, FreeGroup.IsReduced, List.isChain_append]
  tauto

theorem rotate_cut {P S : Word} (h : FreeGroup.IsCyclicallyReduced (P ++ S)) :
    FreeGroup.IsCyclicallyReduced (S ++ P) := by
  rw [cyclic_iff_square]
  have long : FreeGroup.IsReduced ((P ++ ((S ++ P) ++ (S ++ P))) ++ S) := by
    simpa [List.replicate_succ, List.append_assoc] using (h.flatten_replicate 3).1
  exact (List.isChain_append.mp (List.isChain_append.mp long).1).2.1

theorem rotated_decompose {w v : Word} (rot : w.IsRotated v) :
    ∃ P S, w = P ++ S ∧ v = S ++ P := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp rot
  exact ⟨w.take n,w.drop n,(List.take_append_drop _ _).symm,
    List.rotate_eq_drop_append_take hn⟩

theorem rotated_cyclic {w v : Word} (rot : w.IsRotated v)
    (hw : FreeGroup.IsCyclicallyReduced w) : FreeGroup.IsCyclicallyReduced v := by
  obtain ⟨P,S,rfl,rfl⟩ := rotated_decompose rot
  exact rotate_cut hw

theorem rotated_conjugate {w v : Word} (rot : w.IsRotated v) :
    ∃ u : F, FreeGroup.mk w = u * FreeGroup.mk v * u⁻¹ := by
  obtain ⟨P,S,rfl,rfl⟩ := rotated_decompose rot
  refine ⟨FreeGroup.mk P, ?_⟩
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  group

theorem length_rotated {w v : Word} {l : F → ℝ} (h : IsPseudoLength l)
    (rot : w.IsRotated v) : l (FreeGroup.mk w) = l (FreeGroup.mk v) := by
  obtain ⟨u,e⟩ := rotated_conjugate rot
  rw [e,h.2.1]

private theorem cyclic_cons {t : Letter} {A : Word}
    (h : FreeGroup.IsReduced ((t :: A) ++ [t])) :
    FreeGroup.IsCyclicallyReduced (t :: A) := by
  obtain ⟨core,_,seam⟩ := List.isChain_append.mp h
  exact ⟨core,fun x hx y hy => seam x hx y hy⟩

theorem left_cyclic {t : Letter} {A B : Word}
    (h : FreeGroup.IsCyclicallyReduced ((t :: A) ++ (t :: B))) :
    FreeGroup.IsCyclicallyReduced (t :: A) := by
  apply cyclic_cons
  have long : FreeGroup.IsReduced (((t :: A) ++ [t]) ++ B) := by
    simpa only [List.append_assoc, List.singleton_append] using h.1
  exact (List.isChain_append.mp long).1

private theorem find_repeat (w : Word) (rep : ¬ w.Nodup) :
    ∃ P t A S, w = P ++ ((t :: A) ++ (t :: S)) := by
  induction w with
  | nil => simp at rep
  | cons u w ih =>
    by_cases h : u ∈ w
    · obtain ⟨A,S,rfl⟩ := List.append_of_mem h
      exact ⟨[],u,A,S,by simp⟩
    · have h' : ¬ w.Nodup := fun nd => rep (List.nodup_cons.mpr ⟨h,nd⟩)
      obtain ⟨P,t,A,S,ht⟩ := ih h'
      exact ⟨u::P,t,A,S,by simp [ht]⟩

theorem split_repeat (w : Word) (rep : ¬ w.Nodup) (cw : FreeGroup.IsCyclicallyReduced w) :
    ∃ t A B, FreeGroup.IsCyclicallyReduced (t :: A) ∧
      FreeGroup.IsCyclicallyReduced (t :: B) ∧ (t :: A).length < w.length ∧
      (t :: B).length < w.length ∧ (A ++ FreeGroup.invRev B).length < w.length ∧
      w.IsRotated ((t :: A) ++ (t :: B)) := by
  obtain ⟨P,t,A,S,rfl⟩ := find_repeat w rep
  have rot : (P ++ ((t :: A) ++ (t :: S))).IsRotated ((t :: A) ++ (t :: (S ++ P))) := by
    simpa only [List.append_assoc, List.cons_append] using
      (List.isRotated_append (l := P) (l' := (t :: A) ++ (t :: S)))
  have c := rotated_cyclic rot cw
  refine ⟨t,A,S++P,left_cyclic c,left_cyclic (rotate_cut c),?_,?_,?_,rot⟩ <;>
    simp [FreeGroup.invRev] <;> omega

end OrzechowskiSplit

/-! Closed edge costs on signed words, as used in Orzechowski's Theorem 3.4. -/

namespace OrzechowskiCost

open scoped BigOperators

abbrev Letter := Fin 2 × Bool
abbrev Word := List Letter

def bar (x : Letter) : Letter := (x.1, !x.2)

@[simp] theorem bar_bar (x : Letter) : bar (bar x) = x := by
  simp [bar]

def walk (e : Letter → Letter → ℝ) : Letter → Word → ℝ
  | _, [] => 0
  | x, y :: ys => e x y + walk e y ys

def loop (e : Letter → Letter → ℝ) : Word → ℝ
  | [] => 0
  | x :: xs => walk e x (xs ++ [x])

private def endpoint : Letter → Word → Letter
  | x, [] => x
  | _, y :: ys => endpoint y ys

private theorem walk_append (e : Letter → Letter → ℝ) (x : Letter) (u v : Word) :
    walk e x (u ++ v) = walk e x u + walk e (endpoint x u) v := by
  induction u generalizing x with
  | nil => simp [walk, endpoint]
  | cons y ys ih =>
    simp only [List.cons_append, walk, endpoint, ih, add_assoc]

private theorem endpoint_append (x : Letter) (u v : Word) :
    endpoint x (u ++ v) = endpoint (endpoint x u) v := by
  induction u generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

private theorem loop_cons (e : Letter → Letter → ℝ) (x : Letter) (xs : Word) :
    loop e (x :: xs) = walk e x xs + e (endpoint x xs) x := by
  simp [loop, walk_append, walk]

private theorem loop_parts (e : Letter → Letter → ℝ) (x y : Letter) (xs ys : Word) :
    loop e ((x :: xs) ++ (y :: ys)) =
      (walk e x xs + e (endpoint x xs) y) + (walk e y ys + e (endpoint y ys) x) := by
  simp [loop_cons, walk_append, endpoint_append, walk, endpoint, add_assoc]

/-- A cyclic rotation leaves the closed cost unchanged. -/
theorem loop_append_swap (e : Letter → Letter → ℝ) (u v : Word) :
    loop e (u ++ v) = loop e (v ++ u) := by
  cases u with
  | nil => simp
  | cons x xs =>
    cases v with
    | nil => simp
    | cons y ys => rw [loop_parts, loop_parts, add_comm]

/-- Removing two adjacent inverse letters can only decrease the closed cost. -/
theorem erase_pair_le (e : Letter → Letter → ℝ) (nonneg : ∀ x y, 0 ≤ e x y)
    (turn : ∀ x y z, e y z ≤ e y (bar x) + e x z) (x : Letter) (w : Word) :
    loop e w ≤ loop e (x :: bar x :: w) := by
  cases w with
  | nil =>
    simpa [loop, walk] using add_nonneg (nonneg x (bar x)) (nonneg (bar x) x)
  | cons y ys =>
    simp only [loop_cons, walk, endpoint]
    have h := turn (bar x) (endpoint y ys) y
    rw [bar_bar] at h
    linarith [nonneg x (bar x)]

theorem stepLoop_le (e : Letter → Letter → ℝ) (nonneg : ∀ x y, 0 ≤ e x y)
    (turn : ∀ x y z, e y z ≤ e y (bar x) + e x z) {u v : Word}
    (h : FreeGroup.Red.Step u v) : loop e v ≤ loop e u := by
  cases h with
  | @not l r g s =>
    rw [loop_append_swap e l r, loop_append_swap e l ((g,s) :: (g,!s) :: r)]
    exact erase_pair_le e nonneg turn (g,s) (r ++ l)

theorem redLoop_le (e : Letter → Letter → ℝ) (nonneg : ∀ x y, 0 ≤ e x y)
    (turn : ∀ x y z, e y z ≤ e y (bar x) + e x z) {u v : Word}
    (h : FreeGroup.Red u v) : loop e v ≤ loop e u := by
  induction h with
  | refl => exact le_rfl
  | tail _ step ih => exact (stepLoop_le e nonneg turn step).trans ih

theorem cyclicLoop_le (e : Letter → Letter → ℝ) (nonneg : ∀ x y, 0 ≤ e x y)
    (turn : ∀ x y z, e y z ≤ e y (bar x) + e x z) (w : Word) :
    loop e (FreeGroup.reduceCyclically w) ≤ loop e w := by
  induction w using List.bidirectionalRec with
  | nil => simp
  | singleton x => simp
  | cons_append a l b ih =>
    rw [FreeGroup.reduceCyclically.cons_append]
    split
    · rename_i h
      have inv : bar b = a := Prod.ext h.1 h.2
      apply ih.trans
      change loop e l ≤ loop e ((a :: l) ++ [b])
      rw [loop_append_swap]
      simpa only [inv, List.singleton_append] using erase_pair_le e nonneg turn b l
    · exact le_rfl

/-- Free reduction followed by cyclic reduction cannot increase closed edge cost. -/
theorem reduceLoop_le (e : Letter → Letter → ℝ) (nonneg : ∀ x y, 0 ≤ e x y)
    (turn : ∀ x y z, e y z ≤ e y (bar x) + e x z) (w : Word) :
    loop e (FreeGroup.reduceCyclically (FreeGroup.reduce w)) ≤ loop e w :=
  (cyclicLoop_le e nonneg turn _).trans (redLoop_le e nonneg turn FreeGroup.reduce.red)

private theorem walk_inv (e : Letter → Letter → ℝ) (symm : ∀ x y, e x y = e y x)
    (inv : ∀ x y, e (bar x) (bar y) = e x y) (x y : Letter) (w : Word) :
    walk e x (w ++ [y]) = walk e (bar y) (FreeGroup.invRev w ++ [bar x]) := by
  induction w generalizing x with
  | nil =>
    simp only [List.nil_append, FreeGroup.invRev_empty, walk, add_zero, inv]
    exact symm x y
  | cons b l ih =>
    rw [FreeGroup.invRev_cons]
    simp only [List.cons_append, walk, ih b]
    change e x b + walk e (bar y) (FreeGroup.invRev l ++ [bar b]) =
      walk e (bar y) ((FreeGroup.invRev l ++ [bar b]) ++ [bar x])
    simp only [walk_append, endpoint_append, walk, endpoint, add_zero, inv]
    linarith [symm x b]

/-- Simultaneously reversing the word and inverting its letters preserves the cost. -/
theorem loop_invRev (e : Letter → Letter → ℝ) (symm : ∀ x y, e x y = e y x)
    (inv : ∀ x y, e (bar x) (bar y) = e x y) (w : Word) :
    loop e (FreeGroup.invRev w) = loop e w := by
  cases w with
  | nil => rfl
  | cons x l =>
    rw [FreeGroup.invRev_cons, loop_append_swap]
    change walk e (bar x) (FreeGroup.invRev l ++ [bar x]) = walk e x (l ++ [x])
    exact (walk_inv e symm inv x x l).symm

private theorem endpoint_get (x : Letter) (xs : Word) :
    endpoint x xs = (x :: xs).get (Fin.last xs.length) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

private theorem walk_eq_sum (e : Letter → Letter → ℝ) (x : Letter) (xs : Word) :
    walk e x xs = ∑ i : Fin xs.length, e ((x :: xs).get i.castSucc) ((x :: xs).get i.succ) := by
  induction xs generalizing x with
  | nil => simp [walk]
  | cons y ys ih =>
    rw [walk, ih y]
    exact (Fin.sum_univ_succ (n := ys.length)
      (fun i => e ((x :: y :: ys).get i.castSucc) ((x :: y :: ys).get i.succ))).symm

/-- The recursive cost equals the cyclic sum over consecutive indices. -/
theorem loop_eq_sum (e : Letter → Letter → ℝ) (w : Word) :
    loop e w = ∑ i : Fin w.length, e (w.get i) (w.get (finRotate w.length i)) := by
  cases w with
  | nil => simp [loop]
  | cons x xs =>
    rw [loop_cons, walk_eq_sum, endpoint_get]
    have rot (i : Fin xs.length) : finRotate (xs.length + 1) i.castSucc = i.succ :=
      finRotate_of_lt i.isLt
    have split := Fin.sum_univ_castSucc (n := xs.length)
      (fun i => e ((x :: xs).get i) ((x :: xs).get (finRotate (xs.length + 1) i)))
    simpa only [List.length_cons, rot, finRotate_last, List.get_cons_zero] using split.symm

/-- Cutting at two identical letters adds the two resulting closed costs exactly. -/
theorem loop_split_at_repeat (e : Letter → Letter → ℝ) (t : Letter) (A B : Word) :
    loop e ((t :: A) ++ (t :: B)) = loop e (t :: A) + loop e (t :: B) := by
  rw [loop_parts, loop_cons, loop_cons]

private theorem bar_ne_self (x : Letter) : bar x ≠ x := by
  intro h
  exact Bool.not_ne_self _ (congrArg Prod.snd h)

private theorem bar_injective : Function.Injective bar := by
  intro x y h
  simpa only [bar_bar] using congrArg bar h

private theorem getLast?_endpoint (x : Letter) (xs : Word) :
    (x :: xs).getLast? = some (endpoint x xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

private theorem ends_of_reduced {t a : Letter} {as : Word}
    (h : FreeGroup.IsCyclicallyReduced (t :: a :: as)) :
    a ≠ bar t ∧ endpoint a as ≠ bar t := by
  constructor
  · rintro rfl
    have bad := (FreeGroup.isReduced_cons_cons.mp h.1).1 rfl
    exact Bool.not_ne_self _ bad.symm
  · intro he
    have last : endpoint a as ∈ (t :: a :: as).getLast? := by
      rw [getLast?_endpoint]
      rfl
    have hbits := h.2 _ last t (by simp) (by rw [he]; rfl)
    rw [he] at hbits
    exact Bool.not_ne_self _ hbits

private theorem inv_endpoints (b : Letter) (bs : Word) :
    ∃ v : Word, FreeGroup.invRev (b :: bs) = bar (endpoint b bs) :: v ∧
      endpoint (bar (endpoint b bs)) v = bar b := by
  induction bs generalizing b with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons c cs ih =>
    obtain ⟨v, h, _⟩ := ih c
    refine ⟨v ++ [bar b], ?_, ?_⟩
    · rw [FreeGroup.invRev_cons, h]
      rfl
    · rw [endpoint_append]
      rfl

private theorem seam_one (e : Letter → Letter → ℝ)
    (inv : ∀ x y, e (bar x) (bar y) = e x y)
    (turn : ∀ x y z, e y z ≤ e y (bar x) + e x z)
    (strictTurn : ∀ x y z, y ≠ x → z ≠ bar x → e y z < e y (bar x) + e x z)
    (t a : Letter) (as : Word) (ha : FreeGroup.IsCyclicallyReduced (t :: a :: as)) :
    loop e (a :: as) < loop e (t :: a :: as) + loop e [t] := by
  have h₁ := turn (bar t) (endpoint a as) a
  have h₂ := strictTurn t (bar t) a (bar_ne_self t) (ends_of_reduced ha).1
  simp only [bar_bar] at h₁
  rw [inv] at h₂
  simp only [loop_cons, walk, endpoint, zero_add]
  linarith

/-- The loop across a cut repeated letter is strictly cheaper than both pieces together. -/
theorem loop_seam_lt (e : Letter → Letter → ℝ) (symm : ∀ x y, e x y = e y x)
    (inv : ∀ x y, e (bar x) (bar y) = e x y)
    (turn : ∀ x y z, e y z ≤ e y (bar x) + e x z)
    (strictTurn : ∀ x y z, y ≠ x → z ≠ bar x → e y z < e y (bar x) + e x z)
    (hpos : ∀ t, 0 < e t t) (t : Letter) (A B : Word)
    (hA : FreeGroup.IsCyclicallyReduced (t :: A)) (hB : FreeGroup.IsCyclicallyReduced (t :: B)) :
    loop e (A ++ FreeGroup.invRev B) < loop e (t :: A) + loop e (t :: B) := by
  cases A with
  | nil =>
    cases B with
    | nil => simpa [loop, walk] using add_pos (hpos t) (hpos t)
    | cons b bs =>
      rw [List.nil_append, loop_invRev e symm inv, add_comm]
      exact seam_one e inv turn strictTurn t b bs hB
  | cons a as =>
    cases B with
    | nil =>
      rw [FreeGroup.invRev_empty, List.append_nil]
      exact seam_one e inv turn strictTurn t a as hA
    | cons b bs =>
      obtain ⟨v, hv, hend⟩ := inv_endpoints b bs
      have cost := loop_invRev e symm inv (b :: bs)
      rw [hv, loop_cons, loop_cons, hend, inv] at cost
      have interior : walk e (bar (endpoint b bs)) v = walk e b bs := by
        linarith [symm b (endpoint b bs)]
      have h₁ := strictTurn (bar t) (endpoint a as) (bar (endpoint b bs))
        (ends_of_reduced hA).2 (fun h => (ends_of_reduced hB).2 (bar_injective h))
      have h₂ := strictTurn t (bar b) a
        (fun h => (ends_of_reduced hB).1 (by simpa only [bar_bar] using congrArg bar h))
        (ends_of_reduced hA).1
      simp only [bar_bar, inv] at h₁ h₂
      rw [hv, loop_parts, hend, interior]
      simp only [loop_cons, walk, endpoint]
      linarith [symm t (endpoint b bs), symm b t]

end OrzechowskiCost

/-! The two-letter lengths give a strict triangle inequality at every reduced turn. -/
namespace OrzechowskiWeights

open OMA.S_arxiv_2504_18108 OrzechowskiBasic OrzechowskiGroup OrzechowskiFromPublished
open OrzechowskiCost (bar)

def edge (l : F₂ → ℝ) (x y : Letter) : ℝ := l (asGroup x * asGroup y)

theorem as_bar (x : Letter) : asGroup (bar x) = (asGroup x)⁻¹ := by
  obtain ⟨j, s⟩ := x
  cases s <;> simp [asGroup, bar]

theorem symmetric {l : F₂ → ℝ} (h : IsPseudoLength l) (x y : Letter) : edge l x y = edge l y x :=
  length_mul_comm h _ _

theorem inverse_pair {l : F₂ → ℝ} (h : IsPseudoLength l) (x y : Letter) :
    edge l (bar x) (bar y) = edge l x y := by
  simp only [edge, as_bar]
  calc l ((asGroup x)⁻¹ * (asGroup y)⁻¹) = l (asGroup y * asGroup x) := by
         simpa using length_inv h (asGroup y * asGroup x)
       _ = _ := length_mul_comm h _ _

theorem nonnegative {l : F₂ → ℝ} (h : IsPseudoLength l) (x y : Letter) : 0 ≤ edge l x y := h.1 _

theorem diagonal {l : F₂ → ℝ} (h : IsPurelyHyperbolic l) (x : Letter) : 0 < edge l x x := by
  rw [edge, length_sq h.1]
  have hx : asGroup x ≠ 1 := by
    obtain ⟨i,s⟩ := x
    fin_cases i <;> cases s <;> decide
  linarith [h.2 _ hx]

private def table (α β γ δ : ℝ) (x y : Letter) : ℝ :=
  if x.1 = y.1 then
    if x.2 = y.2 then (if x.1 = 0 then 2*α else 2*β) else 0
  else if x.2 = y.2 then γ else δ

private theorem edge_table {l : F₂ → ℝ} (h : IsPseudoLength l) (x y : Letter) :
    edge l x y = table (l a) (l b) (l (a*b)) (l (a*b⁻¹)) x y := by
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  have both (u v : F₂) : l (u⁻¹ * v⁻¹) = l (u*v) := by
    calc l (u⁻¹ * v⁻¹) = l (v*u) := by simpa using length_inv h (v*u)
         _ = _ := length_mul_comm h _ _
  have opp (u v : F₂) : l (u⁻¹*v) = l (u*v⁻¹) := by simpa using both u v⁻¹
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [edge, table, asGroup, a, b, length_one h]
  all_goals first
    | exact length_sq h _
    | exact (both _ _).trans (length_sq h _)
    | exact both _ _
    | exact opp _ _
    | exact length_mul_comm h _ _
    | exact (both _ _).trans (length_mul_comm h _ _)
    | exact (length_mul_comm h _ _).trans (opp _ _)

set_option maxHeartbeats 1500000 in
private theorem table_strict {α β γ δ : ℝ} (hb : 0 < β) (ha : β ≤ α)
    (hn : (γ = α + β ∧ δ < γ ∧ α ≤ δ) ∨ (γ = δ ∧ α + β ≤ γ))
    (x y z : Letter) (hy : y ≠ x) (hz : z ≠ bar x) :
    table α β γ δ y z < table α β γ δ y (bar x) + table α β γ δ x z := by
  obtain ⟨i,s⟩ := x
  obtain ⟨j,t⟩ := y
  obtain ⟨k,u⟩ := z
  fin_cases i <;> fin_cases j <;> fin_cases k <;> cases s <;> cases t <;> cases u
  all_goals simp at hy
  all_goals simp [bar] at hz
  all_goals simp [table,bar]
  all_goals rcases hn with ⟨he,hs,hl⟩ | ⟨he,hs⟩ <;> linarith

theorem strict_turn {l : F₂ → ℝ} (h : IsPurelyHyperbolic l) (hn : IsNormalized l)
    (x y z : Letter) (hy : y ≠ x) (hz : z ≠ bar x) :
    edge l y z < edge l y (bar x) + edge l x z := by
  simp only [edge_table h.1]
  exact table_strict hn.1 hn.2.1 hn.2.2 x y z hy hz

theorem turn {l : F₂ → ℝ} (h : IsPurelyHyperbolic l) (hn : IsNormalized l)
    (x y z : Letter) : edge l y z ≤ edge l y (bar x) + edge l x z := by
  by_cases hy : y = x
  · subst y
    linarith [nonnegative h.1 x (bar x)]
  by_cases hz : z = bar x
  · subst z
    linarith [nonnegative h.1 x (bar x)]
  exact (strict_turn h hn x y z hy hz).le

end OrzechowskiWeights

namespace OrzechowskiComplete

open OMA.S_arxiv_2504_18108 OrzechowskiBasic OrzechowskiGroup OrzechowskiFromPublished
open OrzechowskiWeights
open OrzechowskiCost (loop)

private theorem positive_reduced {l : F₂ → ℝ} (h : IsPurelyHyperbolic l) {w : Word}
    (hc : FreeGroup.IsCyclicallyReduced w) (hn : w ≠ []) : 0 < l (FreeGroup.mk w) := by
  apply h.2
  intro he
  have hh := congrArg FreeGroup.toWord he
  exact hn (by simpa only [FreeGroup.toWord_mk, hc.1.reduce_eq, FreeGroup.toWord_one] using hh)

private theorem shorter_bound {l : F₂ → ℝ} (h : IsPurelyHyperbolic l) (hn : IsNormalized l)
    {n : ℕ} (ih : ∀ w : Word, w.length < n → FreeGroup.IsCyclicallyReduced w →
      2*l (FreeGroup.mk w) = loop (edge l) w) (v : Word) (hv : v.length < n) :
    2*l (FreeGroup.mk v) ≤ loop (edge l) v := by
  let r := FreeGroup.reduce v
  let u := FreeGroup.reduceCyclically r
  let c := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator r)
  have hr : FreeGroup.IsReduced r := FreeGroup.isReduced_iff_reduce_eq.mpr FreeGroup.reduce.idem
  have hcore := FreeGroup.reduceCyclically.isCyclicallyReduced hr
  have hcon : c * FreeGroup.mk u * c⁻¹ = FreeGroup.mk v := by
    simp only [c,u,FreeGroup.mul_mk, FreeGroup.inv_mk,
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, r, FreeGroup.reduce.self]
  have hrlen : r.length ≤ v.length := FreeGroup.reduce.red.length_le
  have hlen := congrArg List.length (FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically r)
  simp only [List.length_append, FreeGroup.invRev_length] at hlen
  change _ + u.length + _ = r.length at hlen
  rw [← hcon, h.1.2.1, ih u (by omega) hcore]
  exact OrzechowskiCost.reduceLoop_le (edge l) (nonnegative h.1) (turn h hn) v

private theorem rotated_cost {w v : Word} (rot : w.IsRotated v) (l : F₂ → ℝ) :
    loop (edge l) w = loop (edge l) v := by
  obtain ⟨p,s,rfl,rfl⟩ := OrzechowskiSplit.rotated_decompose rot
  exact OrzechowskiCost.loop_append_swap _ _ _

private theorem difference_length {l : F₂ → ℝ} (h : IsPseudoLength l) (t : Letter) (A B : Word) :
    l (FreeGroup.mk (t::A) * (FreeGroup.mk (t::B))⁻¹) = l (FreeGroup.mk (A ++ FreeGroup.invRev B)) := by
  rw [OrzechowskiDistinct.mk_cons, OrzechowskiDistinct.mk_cons, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  have he : asGroup t * FreeGroup.mk A * (asGroup t * FreeGroup.mk B)⁻¹ =
      asGroup t * (FreeGroup.mk A * (FreeGroup.mk B)⁻¹) * (asGroup t)⁻¹ := by group
  rw [he, h.2.1]

/-- In a cyclic word with two occurrences of the same signed letter t, cut just
before each occurrence. The two resulting cycles have additive costs. The
difference of their group elements has a representative with strictly smaller
cost, by the strict triangle inequalities at the two cuts. -/
theorem cyclic_formula {l : F₂ → ℝ} (h : IsPurelyHyperbolic l) (hn : IsNormalized l) :
    ∀ w : Word, FreeGroup.IsCyclicallyReduced w → 2*l (FreeGroup.mk w) = loop (edge l) w := by
  have aux : ∀ n : ℕ, ∀ w : Word, w.length = n → FreeGroup.IsCyclicallyReduced w →
      2*l (FreeGroup.mk w) = loop (edge l) w := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw red
      have earlier (u : Word) (hu : u.length < n) := ih _ hu u rfl
      by_cases empty : w = []
      · subst w
        simp [loop, ← FreeGroup.one_eq_mk, length_one h.1]
      by_cases nd : w.Nodup
      · rw [OrzechowskiCost.loop_eq_sum]
        exact OrzechowskiDistinct.distinct_formula h hn w nd red empty
      obtain ⟨t,A,B,hA,hB,shortA,shortB,shortD,rot⟩ := OrzechowskiSplit.split_repeat w nd red
      rw [hw] at shortA shortB shortD
      have eqA := earlier _ shortA hA
      have eqB := earlier _ shortB hB
      have lower := shorter_bound h hn earlier _ shortD
      have seam := OrzechowskiCost.loop_seam_lt (edge l) (symmetric h.1) (inverse_pair h.1)
        (turn h hn) (strict_turn h hn) (diagonal h) t A B hA hB
      have diff : l (FreeGroup.mk (t::A) * (FreeGroup.mk (t::B))⁻¹) <
          l (FreeGroup.mk (t::A)) + l (FreeGroup.mk (t::B)) := by
        rw [difference_length h.1]
        linarith only [eqA, eqB, lower, seam]
      have add := length_mul_of_lt h.1 (positive_reduced h hA (by simp))
        (positive_reduced h hB (by simp)) diff
      rw [OrzechowskiSplit.length_rotated h.1 rot, rotated_cost rot l,
        ← FreeGroup.mul_mk, add, OrzechowskiCost.loop_split_at_repeat]
      linarith only [eqA,eqB]
  exact fun w => aux _ w rfl

theorem normalized_formula : normalizedWordFormula := by
  intro l h hn w hw _
  exact (cyclic_formula h hn w hw).trans (OrzechowskiCost.loop_eq_sum _ _)

end OrzechowskiComplete

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_18108.main :=
  OrzechowskiFromPublished.exact_target (fun _ h => OrzechowskiExistence.normalized_exists h)
    OrzechowskiComplete.normalized_formula
