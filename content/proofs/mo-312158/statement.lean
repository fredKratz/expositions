import Mathlib

/-!
# Continuous cohomology of a profinite group is not a delta functor

Source: https://mathoverflow.net/questions/312158
Credit: @Andyi955

Let `G` be a profinite group and let `M` be a topological abelian `G`-module (a topological
abelian group with a continuous `G`-action by group automorphisms). Its continuous cohomology
groups `H^n_cont(G, M)` are the cohomology groups of the inhomogeneous continuous bar cochain
complex `C^n_cont(G, M) = C(G^n, M)`.

Following the exact definition in the source, a short sequence of topological `G`-modules
`0 -> M' -> M -> M'' -> 0` is called exact if it is exact as a sequence of abstract abelian
groups, the topology on `M'` equals the subspace topology induced from `M`, and `M -> M''` is
a topological quotient map.

Question 1 of the source asks for a profinite group `G` and a short exact sequence of topological
`G`-modules `0 -> M' -> M -> M'' -> 0` admitting no associated long exact sequence in continuous
cohomology (i.e., no connecting homomorphisms `delta^n : H^n_cont(G, M'') -> H^{n+1}_cont(G, M')`
making the standard sequence exact at every term). We formalize this existence statement with the
stronger requirement that `M'`, `M`, and `M''` are all Hausdorff (`T2Space`), ruling out
non-Hausdorff pathologies.

Note: Question 2 of the source additionally asks whether an example exists with `M'`
quasi-compact; that secondary question is not part of `main`.
-/

namespace OMA.S_mo_312158

/-- A topological abelian `G`-module: an abelian topological group equipped with a continuous
action of the profinite group `G` by group automorphisms. -/
structure TopGModule (G : ProfiniteGrp.{0}) where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  top : TopologicalSpace carrier
  isTopAddGroup : @IsTopologicalAddGroup carrier top addCommGroup.toAddGroup
  action : @DistribMulAction G carrier _ addCommGroup.toAddMonoid
  contSMul : @ContinuousSMul G carrier action.toSMul _ top

instance instAddCommGroupTopGModule {G : ProfiniteGrp.{0}} (M : TopGModule G) :
    AddCommGroup M.carrier := M.addCommGroup

instance instTopologicalSpaceTopGModule {G : ProfiniteGrp.{0}} (M : TopGModule G) :
    TopologicalSpace M.carrier := M.top

instance instIsTopologicalAddGroupTopGModule {G : ProfiniteGrp.{0}} (M : TopGModule G) :
    IsTopologicalAddGroup M.carrier := M.isTopAddGroup

instance instDistribMulActionTopGModule {G : ProfiniteGrp.{0}} (M : TopGModule G) :
    DistribMulAction G M.carrier := M.action

instance instContinuousSMulTopGModule {G : ProfiniteGrp.{0}} (M : TopGModule G) :
    ContinuousSMul G M.carrier := M.contSMul

/-- A morphism of topological `G`-modules: a continuous `G`-equivariant additive group
homomorphism. -/
structure ContGModuleHom (G : ProfiniteGrp.{0}) (M N : TopGModule G) where
  toAddMonoidHom : M.carrier →+ N.carrier
  continuous_toFun : Continuous toAddMonoidHom
  map_smul' : ∀ (g : G) (m : M.carrier), toAddMonoidHom (g • m) = g • toAddMonoidHom m

/-- Exactness of a short sequence `0 -> M' -> M -> M'' -> 0` of topological `G`-modules,
matching the definition in the source: algebraically exact, `M'` carries the subspace topology
induced from `M`, and `p : M -> M''` is a topological quotient map. -/
def IsShortExactTopGModule {G : ProfiniteGrp.{0}} {M' M M'' : TopGModule G}
    (i : ContGModuleHom G M' M) (p : ContGModuleHom G M M'') : Prop :=
  Function.Injective i.toAddMonoidHom ∧
  Function.Surjective p.toAddMonoidHom ∧
  p.toAddMonoidHom.ker = i.toAddMonoidHom.range ∧
  Topology.IsInducing i.toAddMonoidHom ∧
  Topology.IsQuotientMap p.toAddMonoidHom

/-- Continuous inhomogeneous `n`-cochains `C^n_cont(G, M) = C(G^n, M)`. -/
abbrev ContCochain (G : ProfiniteGrp.{0}) (M : TopGModule G) (n : ℕ) : Type :=
  C(Fin n → G, M.carrier)

/-- The `i`-th inner face map `(g_0, ..., g_n) |-> (..., g_i * g_{i+1}, ...)` on `G^{n+1}`. -/
def faceMerge {G : Type*} [Mul G] {n : ℕ} (i : Fin n) (g : Fin (n + 1) → G) : Fin n → G :=
  fun j =>
    if j < i then g j.castSucc
    else if j = i then g i.castSucc * g i.succ
    else g j.succ

/-- The continuous inhomogeneous bar coboundary `d^n : C^n_cont(G, M) -> C^{n+1}_cont(G, M)`. -/
def contCoboundary (G : ProfiniteGrp.{0}) (M : TopGModule G) (n : ℕ) :
    ContCochain G M n →+ ContCochain G M (n + 1) where
  toFun f :=
    { toFun := fun g =>
        g 0 • f (g ∘ Fin.succ) +
        (∑ i : Fin n, ((-1 : ℤ) ^ (i.val + 1)) • f (faceMerge i g)) +
        ((-1 : ℤ) ^ (n + 1)) • f (g ∘ Fin.castSucc)
      continuous_toFun := by
        have hsucc : Continuous (fun g : Fin (n + 1) → G => g ∘ Fin.succ) :=
          continuous_pi fun j => continuous_apply j.succ
        have hcast : Continuous (fun g : Fin (n + 1) → G => g ∘ Fin.castSucc) :=
          continuous_pi fun j => continuous_apply j.castSucc
        have hmerge : ∀ i : Fin n, Continuous (fun g : Fin (n + 1) → G => faceMerge i g) := by
          intro i
          refine continuous_pi fun j => ?_
          unfold faceMerge
          split_ifs
          · exact continuous_apply j.castSucc
          · exact (continuous_apply i.castSucc).mul (continuous_apply i.succ)
          · exact continuous_apply j.succ
        have h1 : Continuous (fun g : Fin (n + 1) → G => g 0 • f (g ∘ Fin.succ)) :=
          (continuous_apply (0 : Fin (n + 1))).smul (f.continuous.comp hsucc)
        have h2 : Continuous (fun g : Fin (n + 1) → G =>
            ∑ i : Fin n, ((-1 : ℤ) ^ (i.val + 1)) • f (faceMerge i g)) :=
          continuous_finsetSum _ fun i _ =>
            (continuous_zsmul _).comp (f.continuous.comp (hmerge i))
        have h3 : Continuous (fun g : Fin (n + 1) → G =>
            ((-1 : ℤ) ^ (n + 1)) • f (g ∘ Fin.castSucc)) :=
          (continuous_zsmul _).comp (f.continuous.comp hcast)
        exact (h1.add h2).add h3 }
  map_zero' := by
    ext g
    simp
  map_add' f₁ f₂ := by
    ext g
    simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, smul_add, Finset.sum_add_distrib]
    abel

/-- Continuous `n`-cocycles `Z^n_cont(G, M) = ker(d^n)`. -/
def ContCocycle (G : ProfiniteGrp.{0}) (M : TopGModule G) (n : ℕ) :
    AddSubgroup (ContCochain G M n) :=
  (contCoboundary G M n).ker

/-- Continuous `n`-coboundaries `B^n_cont(G, M)`: trivial for `n = 0` and `range(d^{n-1})`
for `n > 0`. -/
def ContCoboundarySub (G : ProfiniteGrp.{0}) (M : TopGModule G) :
    (n : ℕ) → AddSubgroup (ContCochain G M n)
  | 0 => ⊥
  | n + 1 => (contCoboundary G M n).range

/-- The `n`-th continuous cohomology group `H^n_cont(G, M) = Z^n_cont(G, M) / B^n_cont(G, M)`. -/
def ContCohomology (G : ProfiniteGrp.{0}) (M : TopGModule G) (n : ℕ) : Type :=
  (ContCocycle G M n) ⧸ ((ContCoboundarySub G M n).comap (ContCocycle G M n).subtype)

instance instAddCommGroupContCohomology (G : ProfiniteGrp.{0}) (M : TopGModule G) (n : ℕ) :
    AddCommGroup (ContCohomology G M n) :=
  inferInstanceAs (AddCommGroup
    ((ContCocycle G M n) ⧸ ((ContCoboundarySub G M n).comap (ContCocycle G M n).subtype)))

/-- Pushforward of continuous `n`-cochains along a morphism `φ : M -> N`. -/
def contCochainMap {G : ProfiniteGrp.{0}} {M N : TopGModule G}
    (φ : ContGModuleHom G M N) (n : ℕ) : ContCochain G M n →+ ContCochain G N n where
  toFun f :=
    { toFun := fun g => φ.toAddMonoidHom (f g)
      continuous_toFun := φ.continuous_toFun.comp f.continuous }
  map_zero' := by
    ext g
    simp
  map_add' f₁ f₂ := by
    ext g
    simp

/-- Pushforward on continuous cohomology `H^n_cont(G, M) -> H^n_cont(G, N)` induced by
a morphism `φ : M -> N`. -/
def contCohomologyMap {G : ProfiniteGrp.{0}} {M N : TopGModule G}
    (φ : ContGModuleHom G M N) (n : ℕ) :
    ContCohomology G M n →+ ContCohomology G N n :=
  QuotientAddGroup.map
    ((ContCoboundarySub G M n).comap (ContCocycle G M n).subtype)
    ((ContCoboundarySub G N n).comap (ContCocycle G N n).subtype)
    { toFun := fun f =>
        ⟨contCochainMap φ n f.1, by
          change contCoboundary G N n (contCochainMap φ n f.1) = 0
          ext g
          have hf : (contCoboundary G M n f.1) g = 0 :=
            congrArg (fun h : ContCochain G M (n + 1) => h g) f.2
          change (contCoboundary G N n (contCochainMap φ n f.1)) g = 0
          have hcomm :
              (contCoboundary G N n (contCochainMap φ n f.1)) g =
              φ.toAddMonoidHom ((contCoboundary G M n f.1) g) := by
            simp only [contCoboundary, contCochainMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
              ContinuousMap.coe_mk, map_add, map_sum, map_zsmul, φ.map_smul']
          rw [hcomm, hf, map_zero]⟩
      map_zero' := by
        apply Subtype.ext
        ext g
        simp [contCochainMap]
      map_add' f₁ f₂ := by
        apply Subtype.ext
        ext g
        simp [contCochainMap] }
    (by
      intro f hf
      cases n with
      | zero =>
        change contCochainMap φ 0 f.1 ∈ (⊥ : AddSubgroup (ContCochain G N 0))
        have h0 : f.1 = 0 := hf
        rw [h0, map_zero]
        exact AddSubgroup.zero_mem _
      | succ k =>
        rcases hf with ⟨u, hu⟩
        refine ⟨contCochainMap φ k u, ?_⟩
        ext g
        have hcomm :
            (contCoboundary G N k (contCochainMap φ k u)) g =
            φ.toAddMonoidHom ((contCoboundary G M k u) g) := by
          simp only [contCoboundary, contCochainMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            ContinuousMap.coe_mk, map_add, map_sum, map_zsmul, φ.map_smul']
        have hgu : (contCoboundary G M k u) g = f.1 g :=
          congrArg (fun h : ContCochain G M (k + 1) => h g) hu
        change (contCoboundary G N k (contCochainMap φ k u)) g = φ.toAddMonoidHom (f.1 g)
        rw [hcomm, hgu])

/-- Existence of an associated long exact sequence in continuous cohomology for a short
sequence `0 -> M' -> M -> M'' -> 0`. -/
def HasLongExactContCohomology {G : ProfiniteGrp.{0}} {M' M M'' : TopGModule G}
    (i : ContGModuleHom G M' M) (p : ContGModuleHom G M M'') : Prop :=
  ∃ δ : ∀ n : ℕ, ContCohomology G M'' n →+ ContCohomology G M' (n + 1),
    (contCohomologyMap i 0).ker = ⊥ ∧
    ∀ n : ℕ,
      (contCohomologyMap i n).range = (contCohomologyMap p n).ker ∧
      (contCohomologyMap p n).range = (δ n).ker ∧
      (δ n).range = (contCohomologyMap i (n + 1)).ker

/-- There exists a profinite group `G` and a short exact sequence of Hausdorff topological
`G`-modules `0 -> M' -> M -> M'' -> 0` admitting no associated long exact sequence of
continuous cohomology groups. -/
theorem main :
    ∃ (G : ProfiniteGrp.{0}) (M' M M'' : TopGModule G)
      (i : ContGModuleHom G M' M) (p : ContGModuleHom G M M''),
      T2Space M'.carrier ∧ T2Space M.carrier ∧ T2Space M''.carrier ∧
      IsShortExactTopGModule i p ∧ ¬ HasLongExactContCohomology i p := by
  sorry

end OMA.S_mo_312158
