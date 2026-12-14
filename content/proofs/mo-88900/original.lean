import OMAStatements.S_mo_88900
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Finsupp

open OMA.S_mo_88900
open Cardinal
open scoped DirectSum

namespace OMA.P_mo_88900

def loops (A : Type) : OrientedGraph := ⟨A, A, id, id⟩

def restrictBits {i j : ℕ} (h : i ≤ j) (f : Fin j → Bool) : Fin i → Bool :=
  fun k => f ⟨k.val, k.isLt.trans_le h⟩

def sys : InverseSystem where
  obj n := loops (Fin n → Bool)
  map _ _ h := ⟨restrictBits h, restrictBits h, fun _ => rfl, fun _ => rfl⟩
  map_id i := rfl
  map_comp i j k hij hjk := rfl

def bits (f : ℕ → Bool) : sys.projLimit.E :=
  ⟨fun n k => f k.val, fun _ _ _ => rfl⟩

lemma bits_injective : Function.Injective bits := by
  intro f g h
  funext n
  exact congrArg (fun e : sys.projLimit.E => e.val (n+1) ⟨n, Nat.lt_succ_self n⟩) h

lemma big : ℵ₀ < Cardinal.mk sys.projLimit.E := by
  have h : ℵ₀ < Cardinal.mk (ℕ → Bool) := by
    simpa [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat] using Cardinal.cantor ℵ₀
  exact h.trans_le (Cardinal.mk_le_of_injective bits_injective)

lemma localOfInj (G : OrientedGraph) (hs : Function.Injective G.src)
    (ht : Function.Injective G.tgt) : G.IsLocallyFinite := by
  intro v
  constructor
  · apply Finite.of_injective (fun _ : {e : G.E // G.src e = v} => ())
    intro a b _
    exact Subtype.ext (hs (a.property.trans b.property.symm))
  · apply Finite.of_injective (fun _ : {e : G.E // G.tgt e = v} => ())
    intro a b _
    exact Subtype.ext (ht (a.property.trans b.property.symm))

lemma loc (n : ℕ) : (sys.obj n).IsLocallyFinite :=
  localOfInj _ (fun _ _ h => h) (fun _ _ h => h)

lemma limitLoc : sys.projLimit.IsLocallyFinite := by
  apply localOfInj
  · intro a b h
    apply Subtype.ext
    exact congrArg Subtype.val h
  · intro a b h
    apply Subtype.ext
    exact congrArg Subtype.val h

lemma limit_same (e : sys.projLimit.E) :
    sys.projLimit.src e = sys.projLimit.tgt e := rfl

lemma limit_c_rank : ℵ₀ < Module.rank ℂ (Hc1 sys.projLimit limitLoc) := by
  have hz : coboundaryC sys.projLimit limitLoc = 0 := by
    apply LinearMap.ext
    intro f
    apply Finsupp.ext
    intro e
    change f (sys.projLimit.tgt e) - f (sys.projLimit.src e) = 0
    rw [limit_same, sub_self]
  have hbot : LinearMap.range (coboundaryC sys.projLimit limitLoc) = ⊥ := by
    rw [hz, LinearMap.range_zero]
  rw [(Submodule.quotEquivOfEqBot _ hbot).rank_eq, rank_finsupp_self']
  exact big

lemma limit_rank : ℵ₀ < Module.rank ℂ (H1 sys.projLimit) := by
  have hz : coboundary sys.projLimit = 0 := by
    ext f e
    change f (sys.projLimit.tgt e) - f (sys.projLimit.src e) = 0
    rw [limit_same, sub_self]
  have hbot : LinearMap.range (coboundary sys.projLimit) = ⊥ := by
    rw [hz, LinearMap.range_zero]
  rw [(Submodule.quotEquivOfEqBot _ hbot).rank_eq]
  have hle := (Finsupp.lcoeFun (R := ℂ) (α := sys.projLimit.E) (M := ℂ)).rank_le_of_injective
    (by intro a b h; exact DFunLike.coe_injective h)
  rw [rank_finsupp_self'] at hle
  exact big.trans_le hle

lemma small (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module ℂ (M n)]
    [∀ n, Module.Finite ℂ (M n)] (f : ∀ i j, i ≤ j → M i →ₗ[ℂ] M j) :
    Module.rank ℂ (Module.DirectLimit M f) ≤ ℵ₀ := by
  classical
  let L := Module.DirectLimit M f
  let g : (⨁ i, M i) →ₗ[ℂ] L :=
    DirectSum.toModule ℂ ℕ L (Module.DirectLimit.of ℂ ℕ M f)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨i, y, rfl⟩ := Module.DirectLimit.exists_of x
    exact ⟨DirectSum.lof ℂ ℕ M i y, by dsimp [g]; rw [DirectSum.toModule_lof]⟩
  calc
    Module.rank ℂ L ≤ Module.rank ℂ (⨁ i, M i) := g.rank_le_of_surjective hg
    _ = Cardinal.sum (fun i => Module.rank ℂ (M i)) := rank_directSum ℂ M
    _ ≤ Cardinal.sum (fun _ : ℕ => ℵ₀) :=
      Cardinal.sum_le_sum _ _ (fun i => (Module.rank_lt_aleph0 ℂ (M i)).le)
    _ = ℵ₀ := by rw [Cardinal.sum_const', Cardinal.mk_nat, Cardinal.aleph0_mul_aleph0]

end OMA.P_mo_88900

open OMA.P_mo_88900

theorem OMA.solution : type_of% @OMA.S_mo_88900.main := by
  classical
  have hfV : ∀ n, Finite (sys.obj n).V := by intro n; change Finite (Fin n → Bool); infer_instance
  have hfE : ∀ n, Finite (sys.obj n).E := hfV
  letI (n : ℕ) : Finite (sys.obj n).E := hfE n
  refine ⟨sys, hfV, hfE, loc, limitLoc, ⟨?_⟩, ⟨?_⟩⟩
  · intro e
    haveI (n : ℕ) : Module.Finite ℂ (Hc1 (sys.obj n) (loc n)) := inferInstance
    have hs := small (fun n => Hc1 (sys.obj n) (loc n))
      (fun i j hij =>
        letI := hfV j
        letI := hfE j
        pullbackHc1 (loc j) (loc i) (sys.map i j hij))
    exact (not_le_of_gt limit_c_rank) (e.rank_eq.trans_le hs)
  · intro e
    haveI (n : ℕ) : Module.Finite ℂ (H1 (sys.obj n)) := inferInstance
    have hs := small (fun n => H1 (sys.obj n))
      (fun i j hij => pullbackH1 (sys.map i j hij))
    exact (not_le_of_gt limit_rank) (e.rank_eq.trans_le hs)
