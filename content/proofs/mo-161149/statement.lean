import Mathlib

/-!
# Relations between the cohomology of discrete groups and of profinite groups
Source: https://mathoverflow.net/questions/161149

QUESTION (in your own words): Let `G` be a discrete group, `K` its profinite
completion, and `A` a finite continuous `K`-module. The asker tries to prove
that if every class in `H^q(G, A)` (`1 ≤ q ≤ n`) is killed by passing to some
(not necessarily finite) continuous `K`-module, then restriction
`H^q(K, A) → H^q(G, A)` is surjective for `q ≤ n`, by induction using the long
exact sequence of `0 → A → A' → A'/A → 0`. She asks: "Is there any way of
replacing `A' ∈ C_K` with some abelian group in `C_K'`? or am I missing
something?"

ANSWER: No. In general `A'` cannot be replaced by a finite continuous module,
and the criterion as stated for a fixed `A` is false. Counterexample: let
`V = (Z/2)^(ℕ)` with finite support, `K` its profinite completion
(inverse limit over finite-index normal subgroups), `A = Z/2` with trivial
action, and `c0(x, y) = ∑_i x_{2i} y_{2i+1}`, a 2-cocycle on `V`. Then:
(1) every 1-cocycle and every 2-cocycle on `V` with values in `A` is killed
in the explicit continuous `K`-module `A'` spanned by the constant function
`1` and the evaluation homomorphisms `K → Z/2` coming from homomorphisms
`V → Z/2`;
(2) `c0` is killed in no finite continuous `K`-module: if `B'` is finite
continuous and `i : A → B'` is injective and equivariant, `i ∘ c0` is not a
coboundary on `V`;
(3) `c0` is not in the image of restriction from continuous cohomology of
`K`: for every continuous 2-cocycle `z` on `K`, `c0 - z|_V` is not a
coboundary on `V`.
Hence the killing hypothesis for the fixed module `A` (for `n = 2`) holds in
this example, `A'` cannot be replaced by a finite module for the class
`[c0]`, and restriction is not surjective in degree 2. The correct Serre
hypothesis (Galois Cohomology, Chapter I, §2.6, Exercise 1) must range over
all finite modules, equivalently vanishing of the restricted classes on
finite-index subgroups; that positive statement is not claimed here.

HOW THE LEAN STATEMENT ENCODES IT: `V` is `ℕ →₀ ZMod 2` with the discrete
topology. `Khat` is the inverse limit of the finite quotients `V ⧸ N` over
finite-index normal additive subgroups `N`, with the inverse-limit (Pi
subtype) topology; `iota : V → Khat` is the canonical map (density is part
of the conclusion). `c0` is the displayed cocycle. `Aprime` is the
`ZMod 2`-span in `(Khat → ZMod 2)` of the constant function `1` and the
evaluation homomorphisms `evalS s` attached to `s : ℕ → ZMod 2`
(the homomorphism `V → ZMod 2` given by `s`, factored through `V ⧸ ker`);
`rhoAprime` is translation by elements of `Khat`. `Cocycle2` and
`Coboundary2` are the standard inhomogeneous 2-cocycle and
2-coboundary predicates for an additive group acting on an additive
coefficient group. `IsFinCont` says an action is a finite continuous
discrete `Khat`-module action. The continuous cohomology of `Khat` in
degree 2 is taken with continuous inhomogeneous cochains
`Khat × Khat → ZMod 2`, which for finite discrete coefficients is Serre's
definition. The answer is not already on the MathOverflow page: the only
answer there asks whether a certain colimit map is injective, without
settling injectivity or the replacement question.
-/

namespace OMA.S_mo_161149

abbrev V := ℕ →₀ ZMod 2

instance : TopologicalSpace V := ⊥

instance : DiscreteTopology V := ⟨rfl⟩

instance (ι : FiniteIndexNormalAddSubgroup V) :
    TopologicalSpace (V ⧸ ι.toAddSubgroup) := ⊥

instance (ι : FiniteIndexNormalAddSubgroup V) :
    DiscreteTopology (V ⧸ ι.toAddSubgroup) := ⟨rfl⟩

noncomputable def qmap {ι κ : FiniteIndexNormalAddSubgroup V} (h : ι ≤ κ) :
    (V ⧸ ι.toAddSubgroup) →+ (V ⧸ κ.toAddSubgroup) :=
  QuotientAddGroup.map ι.toAddSubgroup κ.toAddSubgroup (AddMonoidHom.id V)
    (fun x hx => h hx)

noncomputable def KhatSub : AddSubgroup (Π ι : FiniteIndexNormalAddSubgroup V, V ⧸ ι.toAddSubgroup) where
  carrier := {f | ∀ {ι κ} (h : ι ≤ κ), qmap h (f ι) = f κ}
  add_mem' := by
    intro f g hf hg ι κ h
    simp [Pi.add_apply, map_add, hf h, hg h]
  zero_mem' := by
    intro ι κ h
    simp
  neg_mem' := by
    intro f hf ι κ h
    simp [Pi.neg_apply, map_neg, hf h]

abbrev Khat := ↥KhatSub

noncomputable def proj (ι : FiniteIndexNormalAddSubgroup V) : Khat →+ V ⧸ ι.toAddSubgroup :=
  (Pi.evalAddMonoidHom _ ι).comp KhatSub.subtype

noncomputable def iota : V →+ Khat where
  toFun x := ⟨fun _ => QuotientAddGroup.mk x, by
    intro ι κ h
    show qmap h (QuotientAddGroup.mk x) = QuotientAddGroup.mk x
    exact QuotientAddGroup.map_mk ι.toAddSubgroup κ.toAddSubgroup (AddMonoidHom.id V)
      (fun x hx => h hx) x⟩
  map_zero' := by
    ext ι
    simp
  map_add' := by
    intro x y
    ext ι
    simp

noncomputable def phiOf (s : ℕ → ZMod 2) : V →+ ZMod 2 where
  toFun x := Finsupp.sum x fun i xi => xi * s i
  map_zero' := by simp
  map_add' := by
    intro x y
    exact Finsupp.sum_add_index (fun i => by simp) (fun i a b => by simp [add_mul])

noncomputable def NS (s : ℕ → ZMod 2) : FiniteIndexNormalAddSubgroup V where
  toAddSubgroup := AddMonoidHom.ker (phiOf s)
  isNormal' := inferInstance
  isFiniteIndex' := by
    haveI : Finite (V ⧸ AddMonoidHom.ker (phiOf s)) :=
      Finite.of_injective
        (QuotientAddGroup.lift (AddMonoidHom.ker (phiOf s)) (phiOf s) le_rfl)
        (by
          intro a b hab
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
          simp only [QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk] at hab
          have hmem : x - y ∈ AddMonoidHom.ker (phiOf s) := by
            simp [AddMonoidHom.mem_ker, map_sub, hab]
          have h0 : QuotientAddGroup.mk' _ (x - y) = 0 :=
            (QuotientAddGroup.eq_zero_iff (x - y)).mpr hmem
          simpa [map_sub, sub_eq_zero] using h0)
    exact ⟨AddSubgroup.index_ne_zero_of_finite⟩

noncomputable def evalS (s : ℕ → ZMod 2) : Khat →+ ZMod 2 :=
  (QuotientAddGroup.lift (NS s).toAddSubgroup (phiOf s) (fun x hx => hx)).comp
    (proj (NS s))

noncomputable def Aprime : Submodule (ZMod 2) (Khat → ZMod 2) :=
  Submodule.span (ZMod 2) ({fun _ => 1} ∪ Set.range fun s : ℕ → ZMod 2 => (evalS s : Khat → ZMod 2))

noncomputable def rhoAprime (k : Khat) (f : ↥Aprime) : ↥Aprime :=
  ⟨fun t => f.1 (t + k), by
    have key : ∀ f ∈ Aprime, (fun t => f (t + k)) ∈ Aprime := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        rcases hf with hf | hf
        · simp only [Set.mem_singleton_iff] at hf
          subst hf
          have hc : (fun _ => (1 : ZMod 2)) ∈ Aprime :=
            Submodule.subset_span (by simp)
          simpa using hc
        · obtain ⟨s, rfl⟩ := hf
          have h1 : (evalS s : Khat → ZMod 2) ∈ Aprime :=
            Submodule.subset_span (by simp)
          have h2 : (fun _ => evalS s k) ∈ Aprime := by
            have hc : (fun _ => (1 : ZMod 2)) ∈ Aprime :=
              Submodule.subset_span (by simp)
            have hsmul := Submodule.smul_mem Aprime (evalS s k) hc
            convert hsmul using 1
            funext t
            simp [Pi.smul_apply, smul_eq_mul]
          have hsum := Aprime.add_mem h1 h2
          convert hsum using 1
          funext t
          simp [Pi.add_apply, map_add]
      | zero =>
        simpa only [Pi.zero_apply, Pi.zero_def] using Aprime.zero_mem
      | add f g _ _ ihf ihg =>
        have hsum := Aprime.add_mem ihf ihg
        convert hsum using 1
        funext t
        simp [Pi.add_apply]
      | smul a f _ ih =>
        have hsmul := Submodule.smul_mem Aprime a ih
        convert hsmul using 1
        funext t
        simp [Pi.smul_apply, smul_eq_mul]
    exact key f.1 f.2⟩

noncomputable def iA : ZMod 2 →+ ↥Aprime where
  toFun a := ⟨fun _ => a, by
    have hc : (fun _ => (1 : ZMod 2)) ∈ Aprime :=
      Submodule.subset_span (by simp)
    have hsmul := Submodule.smul_mem Aprime a hc
    convert hsmul using 1
    funext t
    simp [Pi.smul_apply, smul_eq_mul]⟩
  map_zero' := by
    ext t
    simp
  map_add' := by
    intro a b
    ext t
    simp [Pi.add_apply]

noncomputable def c0 : V → V → ZMod 2 :=
  fun x y => Finsupp.sum x fun i xi => xi * (if Even i then y (i + 1) else 0)

def Cocycle2 {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (σ : G → M → M) (c : G → G → M) : Prop :=
  ∀ x y z, σ x (c y z) - c (x + y) z + c x (y + z) - c x y = 0

def Coboundary2 {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    (σ : G → M → M) (c : G → G → M) : Prop :=
  ∃ b : G → M, ∀ x y, c x y = σ x (b y) - b (x + y) + b x

def IsFinCont (B : Type) [AddCommGroup B] [Finite B] (ρ : Khat → B → B) : Prop :=
  (∀ b, ρ 0 b = b) ∧ (∀ k b b', ρ k (b + b') = ρ k b + ρ k b') ∧
    (∀ k₁ k₂ b, ρ (k₁ + k₂) b = ρ k₁ (ρ k₂ b)) ∧
    (∀ b, IsOpen {k | ρ k b = b})

theorem main :
    DenseRange iota ∧
    (∀ f : ↥Aprime, IsOpen {k | rhoAprime k f = f}) ∧
    Cocycle2 (fun _ a => a) c0 ∧
    (∀ (B : Type) [AddCommGroup B] [Finite B] (ρ : Khat → B → B),
      IsFinCont B ρ →
      ∀ i : ZMod 2 →+ B, Function.Injective i → (∀ k a, ρ k (i a) = i a) →
      ¬ Coboundary2 (fun x b => ρ (iota x) b) (fun x y => i (c0 x y))) ∧
    (∀ z : Khat → Khat → ZMod 2, Continuous (fun p : Khat × Khat => z p.1 p.2) →
      Cocycle2 (fun _ a => a) z →
      ¬ Coboundary2 (fun _ a => a) (fun x y => c0 x y - z (iota x) (iota y))) ∧
    (∀ φ : V → ZMod 2, (∀ x y, φ (x + y) = φ x + φ y) →
      ∃ f : ↥Aprime, ∀ x, rhoAprime (iota x) f = f + iA (φ x)) ∧
    (∀ c : V → V → ZMod 2, Cocycle2 (fun _ a => a) c →
      Coboundary2 (fun x f => rhoAprime (iota x) f) (fun x y => iA (c x y))) := by
  sorry

end OMA.S_mo_161149
