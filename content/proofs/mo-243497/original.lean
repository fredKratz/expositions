import OMAStatements.S_mo_243497
import Mathlib

/-
The blocked statement is false in general: it already fails for two discrete groups. This is the
gap pointed out in the comment of Friedrich Knop: for infinite groups the two hypotheses do not
rule out a common nontrivial quotient. The counterexample below is ours (the page has no answer).

Idea. If `Q` is a nontrivial group that has no nontrivial abelian quotient and no simple
non-abelian quotient, then `I = {0, 1}`, `G_0 = G_1 = Q` (discrete) satisfy both hypotheses, the
diagonal `H = {(q, q)}` is a closed subgroup of `Q × Q` that projects onto both factors, and
`H ≠ Q × Q`. Such a `Q` is a group of McLain type, in the following concrete form.

1. `W` is the additive group of all functions `ℚ → ℤ`, and `L` is the group of its `ℤ`-linear
   automorphisms. For rationals `a < b` the transvection `tr a b` sends `f` to `f + f(b) δ_a`
   (it changes only the value at `a`, adding `f b` to it). `Q` is the subgroup of `L` generated
   by all `tr a b`, `a < b`.
2. `Q` is perfect (`tr_comm`, `gen_comm`): for `a < c < b` one has
   `tr a b = tr a c * tr c b * (tr a c)⁻¹ * (tr c b)⁻¹`, and such a `c` exists because the order
   of `ℚ` is dense. Hence a homomorphism from `Q` to a commutative group kills every generator,
   so it is trivial (`hom_trivial`), and `Q` has no nontrivial abelian quotient
   (`no_abelian_quotient`).
3. Every generator lies in an abelian normal subgroup of `Q`. For `a < b` let `B a b` be the set
   of `g` in `L` such that `g f` agrees with `f` on `(a, ∞)` for every `f`, and `g f = f` whenever
   `f` vanishes on `[b, ∞)`. It is a subgroup containing `tr a b` (`tr_mem_B`). It is commutative
   (`B_key`, `B_comm`): for `g, g'` in `B a b` the function `g' f - f` vanishes on `(a, ∞)`, hence
   on `[b, ∞)`, so `g` fixes it and `g (g' f) = g f + g' f - f`, which is symmetric in `g, g'`.
   It is normalised by `Q` (`B_conj`, `A_normal`): every element of `Q`, and its inverse, maps
   functions vanishing on `(c, ∞)` to such functions and functions vanishing on `[c, ∞)` to such
   functions (the subgroup `T`, which contains the generators, `tr_mem_T`, `Q_le_T`), and this is
   all that is needed to see that `h * g * h⁻¹` is again in `B a b`.
4. `Q` has no simple non-abelian quotient (`no_simple_quotient`): if `φ : Q → S` is surjective
   and `S` is simple, the image of the abelian normal subgroup `A a b = B a b ∩ Q` is a normal
   subgroup of `S`, so it is trivial or everything. If it is everything, `S` is commutative.
   Otherwise `φ` kills the generator `tr a b`. So if `S` is not commutative, `φ` kills all
   generators, hence is trivial, and `S` is trivial, which a simple group is not.
5. `Q` is not trivial (`Q_nontrivial`): `tr 0 1` moves the constant function `1`.
6. `OMA.disproof`: apply the statement to `Fin 2`, the constant family `Q` with the discrete
   topology and the diagonal subgroup, which is closed because the product is discrete; the
   conclusion `H = ⊤` would put the pair `(1, q)` with `q ≠ 1` on the diagonal.
-/

namespace OMA.P_mo_243497

open OMA.S_mo_243497

/-- The additive group of all integer-valued functions on the rationals. -/
abbrev W : Type := ℚ → ℤ

/-- The group of additive (that is, `ℤ`-linear) automorphisms of `W`. -/
abbrev L : Type := W ≃ₗ[ℤ] W

/-- The transvection `f ↦ f + f(b) δ_a` for `a < b`. -/
def tr (a b : ℚ) (h : a < b) : L where
  toFun f := fun x => if x = a then f a + f b else f x
  invFun f := fun x => if x = a then f a - f b else f x
  left_inv f := by
    funext x
    by_cases hx : x = a
    · subst hx; simp [h.ne']
    · simp [hx]
  right_inv f := by
    funext x
    by_cases hx : x = a
    · subst hx; simp [h.ne']
    · simp [hx]
  map_add' f g := by
    funext x
    by_cases hx : x = a
    · subst hx; simp; ring
    · simp [hx]
  map_smul' m f := by
    funext x
    by_cases hx : x = a
    · subst hx; simp [mul_add]
    · simp [hx]

theorem tr_apply (a b : ℚ) (h : a < b) (f : W) (x : ℚ) :
    tr a b h f x = if x = a then f a + f b else f x := rfl

theorem tr_inv_apply (a b : ℚ) (h : a < b) (f : W) (x : ℚ) :
    (tr a b h)⁻¹ f x = if x = a then f a - f b else f x := rfl

theorem tr_mul (a c b : ℚ) (h1 : a < c) (h2 : c < b) :
    tr a c h1 * tr c b h2 = tr a b (h1.trans h2) * tr c b h2 * tr a c h1 := by
  apply LinearEquiv.ext
  intro f
  funext x
  simp only [LinearEquiv.mul_apply, tr_apply]
  have hca : c ≠ a := h1.ne'
  have hba : b ≠ a := (h1.trans h2).ne'
  have hbc : b ≠ c := h2.ne'
  by_cases hx : x = a
  · subst hx
    have hxc : x ≠ c := h1.ne
    simp [hba, hbc, hxc]
    ring
  · by_cases hx2 : x = c
    · subst hx2
      simp [hx, hba]
    · simp [hx, hx2]

theorem tr_comm (a c b : ℚ) (h1 : a < c) (h2 : c < b) :
    tr a c h1 * tr c b h2 * (tr a c h1)⁻¹ * (tr c b h2)⁻¹ = tr a b (h1.trans h2) := by
  rw [tr_mul a c b h1 h2]
  group

/-- `g` maps functions vanishing on `(c, ∞)` to functions vanishing on `(c, ∞)`. -/
def P1 (g : L) : Prop :=
  ∀ (c : ℚ) (u : W), (∀ x, c < x → u x = 0) → ∀ x, c < x → g u x = 0

/-- `g` maps functions vanishing on `[c, ∞)` to functions vanishing on `[c, ∞)`. -/
def P2 (g : L) : Prop :=
  ∀ (c : ℚ) (u : W), (∀ x, c ≤ x → u x = 0) → ∀ x, c ≤ x → g u x = 0

/-- The automorphisms that, together with their inverses, preserve all the subgroups of functions
vanishing on an upper ray. -/
def T : Subgroup L where
  carrier := {g | P1 g ∧ P2 g ∧ P1 g⁻¹ ∧ P2 g⁻¹}
  mul_mem' := by
    rintro g h ⟨g1, g2, g3, g4⟩ ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c u hu x hx; exact g1 c _ (h1 c u hu) x hx
    · intro c u hu x hx; exact g2 c _ (h2 c u hu) x hx
    · rw [mul_inv_rev]; intro c u hu x hx; exact h3 c _ (g3 c u hu) x hx
    · rw [mul_inv_rev]; intro c u hu x hx; exact h4 c _ (g4 c u hu) x hx
  one_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c u hu x hx; exact hu x hx
    · intro c u hu x hx; exact hu x hx
    · rw [inv_one]; intro c u hu x hx; exact hu x hx
    · rw [inv_one]; intro c u hu x hx; exact hu x hx
  inv_mem' := by
    rintro g ⟨g1, g2, g3, g4⟩
    exact ⟨g3, g4, by rwa [inv_inv], by rwa [inv_inv]⟩

theorem tr_mem_T (a b : ℚ) (h : a < b) : tr a b h ∈ T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c u hu x hx
    rw [tr_apply]
    split_ifs with hxa
    · rw [hu a (hxa ▸ hx), hu b ((hxa ▸ hx).trans h)]; rfl
    · exact hu x hx
  · intro c u hu x hx
    rw [tr_apply]
    split_ifs with hxa
    · rw [hu a (hxa ▸ hx), hu b ((hxa ▸ hx).trans h.le)]; rfl
    · exact hu x hx
  · intro c u hu x hx
    rw [tr_inv_apply]
    split_ifs with hxa
    · rw [hu a (hxa ▸ hx), hu b ((hxa ▸ hx).trans h)]; rfl
    · exact hu x hx
  · intro c u hu x hx
    rw [tr_inv_apply]
    split_ifs with hxa
    · rw [hu a (hxa ▸ hx), hu b ((hxa ▸ hx).trans h.le)]; rfl
    · exact hu x hx

/-- The automorphisms `g = 1 + n` where `n` takes values in the functions vanishing on `(a, ∞)`
and kills the functions vanishing on `[b, ∞)`. -/
def B (a b : ℚ) : Subgroup L where
  carrier := {g | (∀ (f : W) (x : ℚ), a < x → g f x = f x) ∧
    (∀ f : W, (∀ x, b ≤ x → f x = 0) → g f = f)}
  mul_mem' := by
    rintro g h ⟨g1, g2⟩ ⟨h1, h2⟩
    refine ⟨fun f x hx => ?_, fun f hf => ?_⟩
    · show g (h f) x = f x
      rw [g1 _ x hx, h1 f x hx]
    · show g (h f) = f
      rw [h2 f hf, g2 f hf]
  one_mem' := ⟨fun f x _ => rfl, fun f _ => rfl⟩
  inv_mem' := by
    rintro g ⟨g1, g2⟩
    refine ⟨fun f x hx => ?_, fun f hf => ?_⟩
    · have h1 := g1 (g⁻¹ f) x hx
      have h2 : g (g⁻¹ f) = f := LinearEquiv.apply_symm_apply g f
      rw [h2] at h1
      exact h1.symm
    · have h1 := g2 f hf
      calc g⁻¹ f = g⁻¹ (g f) := by rw [h1]
        _ = f := LinearEquiv.symm_apply_apply g f

theorem B_key (a b : ℚ) (hab : a < b) (g g' : L) (hg : g ∈ B a b) (hg' : g' ∈ B a b) (f : W) :
    g (g' f) = g f + g' f - f := by
  have hu : g (g' f - f) = g' f - f := by
    apply hg.2
    intro x hx
    have := hg'.1 f x (lt_of_lt_of_le hab hx)
    simp [this]
  have h1 : g (g' f) = g (g' f - f) + g f := by
    rw [← map_add]
    congr 1
    abel
  rw [h1, hu]
  abel

theorem B_comm (a b : ℚ) (hab : a < b) (g g' : L) (hg : g ∈ B a b) (hg' : g' ∈ B a b) :
    g * g' = g' * g := by
  apply LinearEquiv.ext
  intro f
  show g (g' f) = g' (g f)
  rw [B_key a b hab g g' hg hg' f, B_key a b hab g' g hg' hg f]
  abel

theorem tr_mem_B (a b : ℚ) (h : a < b) : tr a b h ∈ B a b := by
  refine ⟨fun f x hx => ?_, fun f hf => ?_⟩
  · rw [tr_apply, if_neg hx.ne']
  · funext x
    rw [tr_apply]
    split_ifs with hxa
    · rw [hf b le_rfl, add_zero, hxa]
    · rfl

theorem B_conj (a b : ℚ) (g h : L) (hg : g ∈ B a b) (hh : h ∈ T) : h * g * h⁻¹ ∈ B a b := by
  obtain ⟨h1, -, -, h4⟩ := hh
  refine ⟨fun f x hx => ?_, fun f hf => ?_⟩
  · show h (g (h⁻¹ f)) x = f x
    have hu : ∀ y, a < y → (g (h⁻¹ f) - h⁻¹ f) y = 0 := by
      intro y hy
      have h6 := hg.1 (h⁻¹ f) y hy
      rw [Pi.sub_apply, h6, sub_self]
    have e : h (g (h⁻¹ f)) = h (g (h⁻¹ f) - h⁻¹ f) + f := by
      rw [map_sub]
      have : h (h⁻¹ f) = f := LinearEquiv.apply_symm_apply h f
      rw [this]
      abel
    rw [e, Pi.add_apply, h1 a _ hu x hx, zero_add]
  · show h (g (h⁻¹ f)) = f
    have h5 : ∀ x, b ≤ x → (h⁻¹ f) x = 0 := h4 b f hf
    rw [hg.2 _ h5]
    exact LinearEquiv.apply_symm_apply h f

/-- The generating set: all transvections `tr a b` with `a < b`. -/
def gens : Set L := {g | ∃ (a b : ℚ) (h : a < b), g = tr a b h}

/-- A group of McLain type (over the integers, indexed by the rationals): the group generated by
all the transvections. -/
def Q : Subgroup L := Subgroup.closure gens

theorem Q_le_T : Q ≤ T := by
  rw [Q, Subgroup.closure_le]
  rintro g ⟨a, b, h, rfl⟩
  exact tr_mem_T a b h

/-- A generator, as an element of the group `Q`. -/
def gen (a b : ℚ) (h : a < b) : Q := ⟨tr a b h, Subgroup.subset_closure ⟨a, b, h, rfl⟩⟩

theorem hom_trivial {M : Type} [Group M] (φ : Q →* M) (hφ : ∀ a b h, φ (gen a b h) = 1) :
    ∀ q : Q, φ q = 1 := by
  rintro ⟨q, hq⟩
  refine Subgroup.closure_induction (p := fun x hx => φ ⟨x, hx⟩ = 1) ?_ ?_ ?_ ?_ hq
  · rintro x ⟨a, b, h, rfl⟩
    exact hφ a b h
  · exact map_one φ
  · intro x y hx hy ihx ihy
    have : (⟨x * y, mul_mem hx hy⟩ : Q) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul, ihx, ihy, one_mul]
  · intro x hx ih
    have : (⟨x⁻¹, inv_mem hx⟩ : Q) = (⟨x, hx⟩ : Q)⁻¹ := rfl
    rw [this, map_inv, ih, inv_one]

theorem gen_comm (a b : ℚ) (h : a < b) : ∃ x y : Q, gen a b h = x * y * x⁻¹ * y⁻¹ := by
  obtain ⟨c, h1, h2⟩ := exists_between h
  refine ⟨gen a c h1, gen c b h2, ?_⟩
  apply Subtype.ext
  exact (tr_comm a c b h1 h2).symm

theorem no_abelian_quotient (A : Type) [Group A] [Nontrivial A]
    (hA : ∀ a b : A, a * b = b * a) : ¬ IsQuotientOf A Q := by
  rintro ⟨φ, hφ⟩
  have h1 : ∀ q : Q, φ q = 1 := by
    apply hom_trivial
    intro a b h
    obtain ⟨x, y, hxy⟩ := gen_comm a b h
    rw [hxy, map_mul, map_mul, map_mul, map_inv, map_inv, hA (φ x) (φ y)]
    group
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  obtain ⟨q, rfl⟩ := hφ a
  exact ha (h1 q)

/-- The abelian normal subgroup of `Q` containing the generator `gen a b`. -/
def A (a b : ℚ) : Subgroup Q := (B a b).subgroupOf Q

theorem A_normal (a b : ℚ) : (A a b).Normal := by
  constructor
  intro n hn g
  rw [A, Subgroup.mem_subgroupOf] at hn ⊢
  exact B_conj a b n g hn (Q_le_T g.2)

theorem no_simple_quotient (S : Type) [Group S] [IsSimpleGroup S]
    (hS : ∃ a b : S, a * b ≠ b * a) : ¬ IsQuotientOf S Q := by
  rintro ⟨φ, hφ⟩
  have h1 : ∀ q : Q, φ q = 1 := by
    apply hom_trivial
    intro a b h
    have hN : ((A a b).map φ).Normal := (A_normal a b).map φ hφ
    rcases hN.eq_bot_or_eq_top with h0 | h0
    · have h2 : φ (gen a b h) ∈ (A a b).map φ :=
        Subgroup.mem_map_of_mem φ (by rw [A, Subgroup.mem_subgroupOf]; exact tr_mem_B a b h)
      rw [h0, Subgroup.mem_bot] at h2
      exact h2
    · exfalso
      obtain ⟨s, t, hst⟩ := hS
      have hs : s ∈ (A a b).map φ := h0 ▸ Subgroup.mem_top s
      have ht : t ∈ (A a b).map φ := h0 ▸ Subgroup.mem_top t
      obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hs
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 ht
      apply hst
      rw [← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      rw [A, Subgroup.mem_subgroupOf] at hx hy
      exact B_comm a b h x y hx hy
  obtain ⟨s, hs⟩ := exists_ne (1 : S)
  obtain ⟨q, rfl⟩ := hφ s
  exact hs (h1 q)

theorem Q_nontrivial : ∃ q : Q, q ≠ 1 := by
  refine ⟨gen 0 1 zero_lt_one, ?_⟩
  intro h
  have h2 : tr 0 1 zero_lt_one = 1 := congrArg Subtype.val h
  have h3 := congrFun (congrArg (fun g : L => g (fun _ => 1)) h2) 0
  simp [tr_apply] at h3

end OMA.P_mo_243497

open OMA.S_mo_243497 OMA.P_mo_243497 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243497.main) := by
  intro hmain
  let _ : TopologicalSpace Q := ⊥
  have _ : DiscreteTopology Q := ⟨rfl⟩
  let H : Subgroup (Fin 2 → Q) :=
    { carrier := {x | x 0 = x 1}
      mul_mem' := by
        intro x y hx hy
        show x 0 * y 0 = x 1 * y 1
        rw [show x 0 = x 1 from hx, show y 0 = y 1 from hy]
      one_mem' := rfl
      inv_mem' := by
        intro x hx
        show (x 0)⁻¹ = (x 1)⁻¹
        rw [show x 0 = x 1 from hx] }
  have h1 : ∀ i j : Fin 2, i ≠ j → ¬ HaveCommonSimpleNonabelianQuotient Q Q := by
    rintro i j - ⟨S, instS, hsimple, hna, hq, -⟩
    exact no_simple_quotient S hna hq
  have h2 : ∀ i j : Fin 2, i ≠ j → ¬ HaveCommonAbelianQuotient Q Q := by
    rintro i j - ⟨A, instA, hnt, hab, hq, -⟩
    exact no_abelian_quotient A hab hq
  have key : H = ⊤ :=
    @hmain (Fin 2) inferInstance (fun _ => Q) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) h1 h2 H (isClosed_discrete _) (fun i g => ⟨fun _ => g, rfl, rfl⟩)
  obtain ⟨q, hq⟩ := Q_nontrivial
  have hx : (fun i : Fin 2 => if i = 0 then (1 : Q) else q) ∈ H := by
    rw [key]; exact Subgroup.mem_top _
  have hx' : (if (0 : Fin 2) = 0 then (1 : Q) else q) = (if (1 : Fin 2) = 0 then (1 : Q) else q) :=
    hx
  simp at hx'
  exact hq hx'.symm
