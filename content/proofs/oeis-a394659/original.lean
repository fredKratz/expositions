import OMAStatements.S_oeis_a394659
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.ByContra
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finite.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OEIS.A394659.Full

abbrev Vertex := ℕ × ℕ

def vertices (n : ℕ) : Finset Vertex :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p => p.1 + p.2 ≤ n)

def adjacent (p q : Vertex) : Prop :=
  let dx : ℤ := (p.1 : ℤ) - (q.1 : ℤ)
  let dy : ℤ := (p.2 : ℤ) - (q.2 : ℤ)
  dx.natAbs + dy.natAbs + (dx + dy).natAbs = 2

instance (p q : Vertex) : Decidable (adjacent p q) := by
  unfold adjacent
  infer_instance

def count (n : ℕ) : ℕ :=
  ((vertices n).powersetCard 7).filter
    (fun s => ∀ p ∈ s, ∀ q ∈ s, ¬adjacent p q) |>.card

def numerator (n : ℤ) : ℤ :=
  (n - 4) * (n^13 + 25*n^12 + 9*n^11 - 3555*n^10 - 7745*n^9
    + 260563*n^8 + 291075*n^7 - 11898033*n^6 + 10339924*n^5
    + 303368632*n^4 - 909281184*n^3 - 2609966352*n^2
    + 16737321600*n - 23213352960)

def Claim : Prop :=
  ∀ n : ℕ, 3 < n → 645120 * (count n : ℤ) = numerator (n : ℤ)

end OEIS.A394659.Full

/- Part: board counts -/
namespace OEIS.A394659.Full

def Independent (s : Finset Vertex) : Prop :=
  ∀ p ∈ s, ∀ q ∈ s, ¬adjacent p q

instance (s : Finset Vertex) : Decidable (Independent s) := by
  unfold Independent
  infer_instance

@[simp] theorem independent_empty : Independent ∅ := by simp [Independent]

def family (s : Finset Vertex) (k : ℕ) : Finset (Finset Vertex) :=
  (s.powersetCard k).filter Independent

theorem family_count (n : ℕ) : (family (vertices n) 7).card = count n := rfl

@[simp] theorem mem_family {s u : Finset Vertex} {k : ℕ} :
    u ∈ family s k ↔ u ⊆ s ∧ u.card = k ∧ Independent u := by
  simp [family, and_assoc]

theorem adj_sym (p q : Vertex) : adjacent p q ↔ adjacent q p := by
  have x : (q.1 : ℤ) - p.1 = -((p.1 : ℤ) - q.1) := by omega
  have y : (q.2 : ℤ) - p.2 = -((p.2 : ℤ) - q.2) := by omega
  simp only [adjacent, x, y, ← neg_add, Int.natAbs_neg]

theorem independent_insert (p : Vertex) (u : Finset Vertex) :
    Independent (insert p u) ↔ Independent u ∧ ∀ q ∈ u, ¬adjacent p q := by
  constructor
  · intro h
    exact ⟨fun _ ha _ hb => h _ (Finset.mem_insert_of_mem ha) _ (Finset.mem_insert_of_mem hb),
      fun _ hb => h _ (Finset.mem_insert_self ..) _ (Finset.mem_insert_of_mem hb)⟩
  · rintro ⟨hi, hn⟩ a ha b hb
    rcases Finset.mem_insert.mp ha with hap | hau
    · rcases Finset.mem_insert.mp hb with hbp | hbu
      · simp [hap, hbp, adjacent]
      · simpa only [hap] using hn _ hbu
    · rcases Finset.mem_insert.mp hb with hbp | hbu
      · intro h
        exact hn a hau ((adj_sym a p).mp (by simpa only [hbp] using h))
      · exact hi _ hau _ hbu

def allowed (p : Vertex) (s : Finset Vertex) : Finset Vertex :=
  s.filter fun q => ¬adjacent p q

theorem family_insert {p : Vertex} {s : Finset Vertex} (hp : p ∉ s) (k : ℕ) :
    family (insert p s) (k+1) =
      family s (k+1) ∪ (family (allowed p s) k).image (insert p) := by
  ext u
  simp only [mem_family, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hus, hcard, hi⟩
    by_cases hpu : p ∈ u
    · right
      refine ⟨u.erase p, ⟨?_, ?_, ?_⟩, Finset.insert_erase hpu⟩
      · intro q hq
        obtain ⟨hqp, hqu⟩ := Finset.mem_erase.mp hq
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_insert.mp (hus hqu)).resolve_left hqp, hi _ hpu _ hqu⟩
      · rw [Finset.card_erase_of_mem hpu, hcard]
        omega
      · exact fun _ ha _ hb => hi _ (Finset.mem_of_mem_erase ha) _ (Finset.mem_of_mem_erase hb)
    · left
      exact ⟨fun q hq => (Finset.mem_insert.mp (hus hq)).resolve_left (fun e => hpu (e ▸ hq)),
        hcard, hi⟩
  · rintro (⟨hsub, hcard, hi⟩ | ⟨v, ⟨hv, hcard, hi⟩, rfl⟩)
    · exact ⟨fun _ h => Finset.mem_insert_of_mem (hsub h), hcard, hi⟩
    · have hvs : v ⊆ s := fun _ h => (Finset.mem_filter.mp (hv h)).1
      exact ⟨Finset.insert_subset_insert _ hvs,
        (Finset.card_insert_of_notMem (fun h => hp (hvs h))).trans (by rw [hcard]),
        (independent_insert p v).mpr ⟨hi, fun _ h => (Finset.mem_filter.mp (hv h)).2⟩⟩

theorem card_family_insert {p : Vertex} {s : Finset Vertex} (hp : p ∉ s) (k : ℕ) :
    (family (insert p s) (k+1)).card =
      (family s (k+1)).card + (family (allowed p s) k).card := by
  have hfree {u : Finset Vertex} (hu : u ∈ family (allowed p s) k) : p ∉ u :=
    fun h => hp ((Finset.mem_filter.mp ((mem_family.mp hu).1 h)).1)
  have hinj : Set.InjOn (fun u : Finset Vertex => insert p u) (family (allowed p s) k) := by
    intro u hu v hv eq
    simpa only [Finset.erase_insert (hfree hu), Finset.erase_insert (hfree hv)] using
      congrArg (fun t : Finset Vertex => t.erase p) eq
  have hdis : Disjoint (family s (k+1)) ((family (allowed p s) k).image (insert p)) := by
    apply Finset.disjoint_left.mpr
    rintro _ hu hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
    exact hp ((mem_family.mp hu).1 (Finset.mem_insert_self ..))
  rw [family_insert hp, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj]

def scan (f : List Vertex → ℕ) : List Vertex → ℕ
  | [] => 0
  | p :: ps => scan f ps + f (ps.filter fun q => !decide (adjacent p q))

def ways : ℕ → List Vertex → ℕ
  | 0, _ => 1
  | k+1, ps => scan (ways k) ps

theorem ways_correct (k : ℕ) (ps : List Vertex) (hn : ps.Nodup) :
    ways k ps = (family ps.toFinset k).card := by
  induction k generalizing ps with
  | zero => simp [ways, family, Finset.filter_singleton]
  | succ k ih =>
    induction ps with
    | nil =>
      have h : (∅ : Finset Vertex).powersetCard (k+1) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [ways, scan, family, h]
    | cons p ps tail =>
      obtain ⟨hp, hps⟩ := List.nodup_cons.mp hn
      have hfilter : (ps.filter fun q => !decide (adjacent p q)).toFinset =
          allowed p ps.toFinset := by ext q; simp [allowed]
      rw [List.toFinset_cons, card_family_insert (by simpa using hp)]
      change ways (k+1) ps + ways k (ps.filter fun q => !decide (adjacent p q)) = _
      rw [tail hps, ih _ (hps.filter _), hfilter]

def rows (n : ℕ) : List Vertex :=
  (List.range (n+1)).flatMap fun x => (List.range (n+1-x)).map fun y => (x, y)

theorem rows_toFinset (n : ℕ) : (rows n).toFinset = vertices n := by
  ext ⟨x,y⟩
  simp [rows, vertices]
  omega

def profile (ps : List Vertex) : List ℕ :=
  [ways 0 ps, ways 1 ps, ways 2 ps, ways 3 ps,
   ways 4 ps, ways 5 ps, ways 6 ps, ways 7 ps]

def addShift (skipped chosen : List ℕ) : List ℕ := skipped.zipWith (· + ·) (0 :: chosen)

theorem profile_empty : profile [] = [1, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem profile_step (p : Vertex) {ps : List Vertex} {skipped chosen : List ℕ}
    (ho : profile ps = skipped) (ht : profile (ps.filter fun q => !decide (adjacent p q)) = chosen) :
    profile (p :: ps) = addShift skipped chosen := by
  subst skipped chosen
  rfl

theorem profile_get (ps : List Vertex) (k : Fin 8) :
    (profile ps)[k.val]'(by simp [profile]) = ways k ps := by
  obtain ⟨k, hk⟩ := k
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end OEIS.A394659.Full

/- Part: base case n = 4 -/
namespace OEIS.A394659.Full

namespace Base4

def values : List ℕ := [1, 15, 75, 151, 114, 27, 1, 0]

set_option maxRecDepth 100000 in
theorem checked_profile : profile (rows 4) = values := by decide +kernel

theorem checked_family (k : Fin 8) :
    (family (vertices 4) k).card = values[k.val]'(by simp [values]) := by
  rw [← rows_toFinset 4, ← ways_correct (k : ℕ) (rows 4) (by decide),
    ← profile_get (rows 4) k]
  simp only [checked_profile]

theorem checked_seven : count 4 = 0 :=
  (family_count 4).symm.trans (checked_family ⟨7, by decide⟩)

end Base4

end OEIS.A394659.Full

/- Part: base case n = 5 -/
namespace OEIS.A394659.Full

namespace Base5

def values : List ℕ := [1, 21, 165, 615, 1137, 999, 353, 27]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked_profile : profile (rows 5) = values := by decide +kernel

theorem checked_family (k : Fin 8) :
    (family (vertices 5) k).card = values[k.val]'(by simp [values]) := by
  rw [← rows_toFinset 5, ← ways_correct (k : ℕ) (rows 5) (by decide),
    ← profile_get (rows 5) k]
  simp only [checked_profile]

theorem checked_seven : count 5 = 27 :=
  (family_count 5).symm.trans (checked_family ⟨7, by decide⟩)

end Base5

end OEIS.A394659.Full

/- Part: base case n = 6 -/
namespace OEIS.A394659.Full

namespace Base6

private theorem node0 :
    profile [(6, 0)] = [1, 1, 0, 0, 0, 0, 0, 0] :=
  profile_step (6, 0) profile_empty profile_empty

private theorem node1 :
    profile [(5, 1), (6, 0)] = [1, 2, 0, 0, 0, 0, 0, 0] :=
  profile_step (5, 1) node0 profile_empty

private theorem node2 :
    profile [(5, 0), (5, 1), (6, 0)] = [1, 3, 0, 0, 0, 0, 0, 0] :=
  profile_step (5, 0) node1 profile_empty

private theorem node3 :
    profile [(5, 0), (6, 0)] = [1, 2, 0, 0, 0, 0, 0, 0] :=
  profile_step (5, 0) node0 profile_empty

private theorem node4 :
    profile [(4, 2), (5, 0), (5, 1), (6, 0)] = [1, 4, 2, 0, 0, 0, 0, 0] :=
  profile_step (4, 2) node2 node3

private theorem node5 :
    profile [(4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 5, 3, 0, 0, 0, 0, 0] :=
  profile_step (4, 1) node4 node0

private theorem node6 :
    profile [(4, 2), (5, 1), (6, 0)] = [1, 3, 1, 0, 0, 0, 0, 0] :=
  profile_step (4, 2) node1 node0

private theorem node7 :
    profile [(4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 6, 6, 1, 0, 0, 0, 0] :=
  profile_step (4, 0) node5 node6

private theorem node8 :
    profile [(4, 1), (5, 0), (5, 1), (6, 0)] = [1, 4, 1, 0, 0, 0, 0, 0] :=
  profile_step (4, 1) node2 node0

private theorem node9 :
    profile [(4, 0), (4, 1), (5, 0), (5, 1), (6, 0)] = [1, 5, 3, 0, 0, 0, 0, 0] :=
  profile_step (4, 0) node8 node1

private theorem node10 :
    profile [(3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 7, 11, 4, 0, 0, 0, 0] :=
  profile_step (3, 3) node7 node9

private theorem node11 :
    profile [(4, 0), (5, 0), (5, 1), (6, 0)] = [1, 4, 2, 0, 0, 0, 0, 0] :=
  profile_step (4, 0) node2 node1

private theorem node12 :
    profile [(3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 8, 15, 6, 0, 0, 0, 0] :=
  profile_step (3, 2) node10 node11

private theorem node13 :
    profile [(3, 3), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 5, 5, 0, 0, 0, 0, 0] :=
  profile_step (3, 3) node4 node2

private theorem node14 :
    profile [(3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 9, 20, 11, 0, 0, 0, 0] :=
  profile_step (3, 1) node12 node13

private theorem node15 :
    profile [(3, 3), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 6, 7, 1, 0, 0, 0, 0] :=
  profile_step (3, 3) node5 node8

private theorem node16 :
    profile [(3, 2), (3, 3), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 7, 10, 1, 0, 0, 0, 0] :=
  profile_step (3, 2) node15 node2

private theorem node17 :
    profile [(3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 10, 27, 21, 1, 0, 0, 0] :=
  profile_step (3, 0) node14 node16

private theorem node18 :
    profile [(3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 7, 10, 3, 0, 0, 0, 0] :=
  profile_step (3, 2) node7 node11

private theorem node19 :
    profile [(3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 8, 14, 5, 0, 0, 0, 0] :=
  profile_step (3, 1) node18 node4

private theorem node20 :
    profile [(3, 2), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 6, 6, 0, 0, 0, 0, 0] :=
  profile_step (3, 2) node5 node2

private theorem node21 :
    profile [(3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 9, 20, 11, 0, 0, 0, 0] :=
  profile_step (3, 0) node19 node20

private theorem node22 :
    profile [(2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 11, 36, 41, 12, 0, 0, 0] :=
  profile_step (2, 4) node17 node21

private theorem node23 :
    profile [(3, 1), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 7, 10, 3, 0, 0, 0, 0] :=
  profile_step (3, 1) node7 node4

private theorem node24 :
    profile [(3, 0), (3, 1), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 8, 15, 6, 0, 0, 0, 0] :=
  profile_step (3, 0) node23 node5

private theorem node25 :
    profile [(2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 12, 44, 56, 18, 0, 0, 0] :=
  profile_step (2, 3) node22 node24

private theorem node26 :
    profile [(3, 0), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 8, 17, 11, 1, 0, 0, 0] :=
  profile_step (3, 0) node10 node15

private theorem node27 :
    profile [(3, 0), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 7, 11, 4, 0, 0, 0, 0] :=
  profile_step (3, 0) node7 node5

private theorem node28 :
    profile [(2, 4), (3, 0), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 9, 24, 22, 5, 0, 0, 0] :=
  profile_step (2, 4) node26 node27

private theorem node29 :
    profile [(2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 13, 53, 80, 40, 5, 0, 0] :=
  profile_step (2, 2) node25 node28

private theorem node30 :
    profile [(2, 4), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 9, 22, 16, 3, 0, 0, 0] :=
  profile_step (2, 4) node12 node18

private theorem node31 :
    profile [(2, 3), (2, 4), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 10, 28, 22, 4, 0, 0, 0] :=
  profile_step (2, 3) node30 node7

private theorem node32 :
    profile [(2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 14, 63, 108, 62, 9, 0, 0] :=
  profile_step (2, 1) node29 node31

private theorem node33 :
    profile [(2, 4), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 10, 28, 25, 5, 0, 0, 0] :=
  profile_step (2, 4) node14 node19

private theorem node34 :
    profile [(2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 11, 35, 35, 8, 0, 0, 0] :=
  profile_step (2, 3) node33 node23

private theorem node35 :
    profile [(2, 4), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 8, 17, 10, 1, 0, 0, 0] :=
  profile_step (2, 4) node10 node7

private theorem node36 :
    profile [(2, 2), (2, 3), (2, 4), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 12, 43, 52, 18, 1, 0, 0] :=
  profile_step (2, 2) node34 node35

private theorem node37 :
    profile [(2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 15, 75, 151, 114, 27, 1, 0] :=
  profile_step (2, 0) node32 node36

private theorem node38 :
    profile [(2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 11, 35, 36, 7, 0, 0, 0] :=
  profile_step (2, 3) node17 node24

private theorem node39 :
    profile [(2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 12, 43, 53, 18, 1, 0, 0] :=
  profile_step (2, 2) node38 node26

private theorem node40 :
    profile [(2, 3), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 9, 21, 12, 1, 0, 0, 0] :=
  profile_step (2, 3) node12 node7

private theorem node41 :
    profile [(2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 13, 52, 74, 30, 2, 0, 0] :=
  profile_step (2, 1) node39 node40

private theorem node42 :
    profile [(2, 3), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 10, 27, 21, 3, 0, 0, 0] :=
  profile_step (2, 3) node14 node23

private theorem node43 :
    profile [(2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 11, 34, 32, 7, 0, 0, 0] :=
  profile_step (2, 2) node42 node10

private theorem node44 :
    profile [(2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 14, 63, 108, 62, 9, 0, 0] :=
  profile_step (2, 0) node41 node43

private theorem node45 :
    profile [(1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 89, 214, 222, 89, 10, 0] :=
  profile_step (1, 5) node37 node44

private theorem node46 :
    profile [(2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 11, 35, 38, 12, 1, 0, 0] :=
  profile_step (2, 2) node17 node26

private theorem node47 :
    profile [(2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 12, 43, 53, 18, 1, 0, 0] :=
  profile_step (2, 1) node46 node12

private theorem node48 :
    profile [(2, 2), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 10, 27, 22, 4, 0, 0, 0] :=
  profile_step (2, 2) node14 node10

private theorem node49 :
    profile [(2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 13, 53, 80, 40, 5, 0, 0] :=
  profile_step (2, 0) node47 node48

private theorem node50 :
    profile [(1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 102, 267, 302, 129, 15, 0] :=
  profile_step (1, 4) node45 node49

private theorem node51 :
    profile [(2, 1), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 12, 45, 63, 28, 3, 0, 0] :=
  profile_step (2, 1) node22 node30

private theorem node52 :
    profile [(2, 0), (2, 1), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 13, 55, 91, 53, 8, 0, 0] :=
  profile_step (2, 0) node51 node33

private theorem node53 :
    profile [(2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 11, 35, 36, 7, 0, 0, 0] :=
  profile_step (2, 1) node17 node12

private theorem node54 :
    profile [(2, 0), (2, 1), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 12, 44, 56, 18, 0, 0, 0] :=
  profile_step (2, 0) node53 node14

private theorem node55 :
    profile [(1, 5), (2, 0), (2, 1), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 14, 67, 135, 109, 26, 0, 0] :=
  profile_step (1, 5) node52 node54

private theorem node56 :
    profile [(1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 116, 334, 437, 238, 41, 0] :=
  profile_step (1, 3) node50 node55

private theorem node57 :
    profile [(2, 0), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 13, 55, 91, 53, 8, 0, 0] :=
  profile_step (2, 0) node25 node34

private theorem node58 :
    profile [(2, 0), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 12, 45, 63, 28, 3, 0, 0] :=
  profile_step (2, 0) node38 node42

private theorem node59 :
    profile [(1, 5), (2, 0), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 14, 67, 136, 116, 36, 3, 0] :=
  profile_step (1, 5) node57 node58

private theorem node60 :
    profile [(2, 0), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 11, 36, 41, 12, 0, 0, 0] :=
  profile_step (2, 0) node17 node14

private theorem node61 :
    profile [(1, 4), (1, 5), (2, 0), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 15, 78, 172, 157, 48, 3, 0] :=
  profile_step (1, 4) node59 node60

private theorem node62 :
    profile [(1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 19, 131, 412, 609, 395, 89, 3] :=
  profile_step (1, 2) node56 node61

private theorem node63 :
    profile [(1, 5), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 14, 65, 123, 93, 23, 1, 0] :=
  profile_step (1, 5) node29 node39

private theorem node64 :
    profile [(1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 15, 76, 158, 131, 35, 2, 0] :=
  profile_step (1, 4) node63 node46

private theorem node65 :
    profile [(1, 5), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 12, 46, 68, 33, 1, 0, 0] :=
  profile_step (1, 5) node22 node17

private theorem node66 :
    profile [(1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 88, 204, 199, 68, 3, 0] :=
  profile_step (1, 3) node64 node65

private theorem node67 :
    profile [(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 20, 147, 500, 813, 594, 157, 6] :=
  profile_step (1, 1) node62 node66

private theorem node68 :
    profile [(1, 5), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 15, 76, 160, 136, 39, 2, 0] :=
  profile_step (1, 5) node32 node41

private theorem node69 :
    profile [(1, 4), (1, 5), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 88, 203, 189, 57, 3, 0] :=
  profile_step (1, 4) node68 node47

private theorem node70 :
    profile [(1, 5), (2, 1), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 13, 56, 98, 64, 10, 0, 0] :=
  profile_step (1, 5) node51 node53

private theorem node71 :
    profile [(1, 3), (1, 4), (1, 5), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 101, 259, 287, 121, 13, 0] :=
  profile_step (1, 3) node69 node70

private theorem node72 :
    profile [(1, 5), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 13, 55, 91, 54, 7, 0, 0] :=
  profile_step (1, 5) node25 node38

private theorem node73 :
    profile [(1, 4), (1, 5), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 14, 65, 118, 75, 8, 0, 0] :=
  profile_step (1, 4) node72 node17

private theorem node74 :
    profile [(1, 2), (1, 3), (1, 4), (1, 5), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 115, 324, 405, 196, 21, 0] :=
  profile_step (1, 2) node71 node73

private theorem node75 :
    profile [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 21, 165, 615, 1137, 999, 353, 27] :=
  profile_step (1, 0) node67 node74

private theorem node76 :
    profile [(1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 88, 204, 194, 67, 6, 0] :=
  profile_step (1, 4) node37 node49

private theorem node77 :
    profile [(1, 3), (1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 101, 259, 285, 120, 14, 0] :=
  profile_step (1, 3) node76 node52

private theorem node78 :
    profile [(1, 4), (2, 0), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 14, 66, 127, 94, 20, 0, 0] :=
  profile_step (1, 4) node57 node60

private theorem node79 :
    profile [(1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 115, 325, 412, 214, 34, 0] :=
  profile_step (1, 2) node77 node78

private theorem node80 :
    profile [(1, 4), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 14, 64, 115, 78, 17, 1, 0] :=
  profile_step (1, 4) node29 node46

private theorem node81 :
    profile [(1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 15, 75, 151, 119, 29, 1, 0] :=
  profile_step (1, 3) node80 node22

private theorem node82 :
    profile [(1, 1), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 19, 130, 400, 563, 333, 63, 1] :=
  profile_step (1, 1) node79 node81

private theorem node83 :
    profile [(1, 4), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 15, 75, 151, 115, 27, 1, 0] :=
  profile_step (1, 4) node32 node47

private theorem node84 :
    profile [(1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 87, 196, 178, 55, 4, 0] :=
  profile_step (1, 3) node83 node51

private theorem node85 :
    profile [(1, 4), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 13, 54, 83, 39, 1, 0, 0] :=
  profile_step (1, 4) node25 node17

private theorem node86 :
    profile [(1, 2), (1, 3), (1, 4), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 100, 250, 261, 94, 5, 0] :=
  profile_step (1, 2) node84 node85

private theorem node87 :
    profile [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 20, 147, 500, 813, 594, 157, 6] :=
  profile_step (1, 0) node82 node86

private theorem node88 :
    profile [(0, 6), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 22, 185, 762, 1637, 1812, 947, 184] :=
  profile_step (0, 6) node75 node87

private theorem node89 :
    profile [(1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 88, 206, 205, 80, 9, 0] :=
  profile_step (1, 3) node37 node52

private theorem node90 :
    profile [(1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 101, 261, 296, 133, 17, 0] :=
  profile_step (1, 2) node89 node57

private theorem node91 :
    profile [(1, 3), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 14, 64, 116, 81, 17, 0, 0] :=
  profile_step (1, 3) node29 node22

private theorem node92 :
    profile [(1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 115, 325, 412, 214, 34, 0] :=
  profile_step (1, 1) node90 node91

private theorem node93 :
    profile [(1, 3), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 15, 75, 153, 125, 37, 3, 0] :=
  profile_step (1, 3) node32 node51

private theorem node94 :
    profile [(1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 87, 197, 181, 55, 3, 0] :=
  profile_step (1, 2) node93 node25

private theorem node95 :
    profile [(1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 19, 131, 412, 609, 395, 89, 3] :=
  profile_step (1, 0) node92 node94

private theorem node96 :
    profile [(0, 5), (0, 6), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 23, 204, 893, 2049, 2421, 1342, 273] :=
  profile_step (0, 5) node88 node95

private theorem node97 :
    profile [(1, 2), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 103, 281, 358, 205, 46, 3] :=
  profile_step (1, 2) node45 node59

private theorem node98 :
    profile [(1, 1), (1, 2), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 117, 346, 481, 298, 69, 4] :=
  profile_step (1, 1) node97 node63

private theorem node99 :
    profile [(1, 2), (1, 5), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 89, 215, 227, 93, 9, 0] :=
  profile_step (1, 2) node68 node72

private theorem node100 :
    profile [(1, 0), (1, 1), (1, 2), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 19, 133, 435, 696, 525, 162, 13] :=
  profile_step (1, 0) node98 node99

private theorem node101 :
    profile [(1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 88, 206, 205, 80, 9, 0] :=
  profile_step (1, 2) node37 node57

private theorem node102 :
    profile [(1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 101, 259, 285, 120, 14, 0] :=
  profile_step (1, 1) node101 node29

private theorem node103 :
    profile [(1, 2), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 15, 75, 152, 118, 27, 0, 0] :=
  profile_step (1, 2) node32 node25

private theorem node104 :
    profile [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 116, 334, 437, 238, 41, 0] :=
  profile_step (1, 0) node102 node103

private theorem node105 :
    profile [(0, 6), (1, 0), (1, 1), (1, 2), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 20, 151, 551, 1030, 962, 400, 54] :=
  profile_step (0, 6) node100 node104

private theorem node106 :
    profile [(0, 4), (0, 5), (0, 6), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 24, 224, 1044, 2600, 3451, 2304, 673] :=
  profile_step (0, 4) node96 node105

private theorem node107 :
    profile [(1, 1), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 117, 343, 460, 260, 50, 2] :=
  profile_step (1, 1) node50 node64

private theorem node108 :
    profile [(1, 0), (1, 1), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 19, 133, 431, 663, 449, 107, 5] :=
  profile_step (1, 0) node107 node69

private theorem node109 :
    profile [(1, 1), (1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 102, 268, 309, 145, 23, 1] :=
  profile_step (1, 1) node76 node80

private theorem node110 :
    profile [(1, 0), (1, 1), (1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 117, 343, 460, 260, 50, 2] :=
  profile_step (1, 0) node109 node83

private theorem node111 :
    profile [(0, 6), (1, 0), (1, 1), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 20, 151, 548, 1006, 909, 367, 55] :=
  profile_step (0, 6) node108 node110

private theorem node112 :
    profile [(1, 1), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 88, 204, 194, 67, 6, 0] :=
  profile_step (1, 1) node37 node29

private theorem node113 :
    profile [(1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 102, 267, 302, 129, 15, 0] :=
  profile_step (1, 0) node112 node32

private theorem node114 :
    profile [(0, 5), (0, 6), (1, 0), (1, 1), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 21, 168, 650, 1273, 1211, 496, 70] :=
  profile_step (0, 5) node111 node113

private theorem node115 :
    profile [(0, 3), (0, 4), (0, 5), (0, 6), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 25, 245, 1212, 3250, 4724, 3515, 1169] :=
  profile_step (0, 3) node106 node114

private theorem node116 :
    profile [(1, 0), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 19, 133, 435, 696, 525, 162, 13] :=
  profile_step (1, 0) node56 node71

private theorem node117 :
    profile [(1, 0), (1, 3), (1, 4), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 117, 346, 481, 298, 69, 4] :=
  profile_step (1, 0) node77 node84

private theorem node118 :
    profile [(0, 6), (1, 0), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 20, 151, 552, 1042, 1006, 460, 82] :=
  profile_step (0, 6) node116 node117

private theorem node119 :
    profile [(1, 0), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 103, 281, 358, 205, 46, 3] :=
  profile_step (1, 0) node89 node93

private theorem node120 :
    profile [(0, 5), (0, 6), (1, 0), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 21, 168, 655, 1323, 1364, 665, 128] :=
  profile_step (0, 5) node118 node119

private theorem node121 :
    profile [(1, 0), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 104, 290, 382, 225, 49, 2] :=
  profile_step (1, 0) node45 node68

private theorem node122 :
    profile [(1, 0), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 16, 89, 214, 222, 89, 10, 0] :=
  profile_step (1, 0) node37 node32

private theorem node123 :
    profile [(0, 6), (1, 0), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 120, 379, 596, 447, 138, 12] :=
  profile_step (0, 6) node121 node122

private theorem node124 :
    profile [(0, 4), (0, 5), (0, 6), (1, 0), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 22, 186, 775, 1702, 1960, 1112, 266] :=
  profile_step (0, 4) node120 node123

private theorem node125 :
    profile [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 26, 267, 1398, 4025, 6426, 5475, 2281] :=
  profile_step (0, 2) node115 node124

private theorem node126 :
    profile [(0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 20, 149, 527, 934, 807, 303, 37] :=
  profile_step (0, 6) node62 node79

private theorem node127 :
    profile [(0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 21, 166, 628, 1195, 1103, 436, 54] :=
  profile_step (0, 5) node126 node90

private theorem node128 :
    profile [(0, 6), (1, 2), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 119, 369, 564, 410, 126, 12] :=
  profile_step (0, 6) node97 node101

private theorem node129 :
    profile [(0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 22, 184, 747, 1564, 1667, 846, 180] :=
  profile_step (0, 4) node127 node128

private theorem node130 :
    profile [(0, 6), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 18, 118, 355, 506, 323, 82, 6] :=
  profile_step (0, 6) node50 node76

private theorem node131 :
    profile [(0, 5), (0, 6), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 19, 133, 430, 657, 437, 109, 7] :=
  profile_step (0, 5) node130 node37

private theorem node132 :
    profile [(0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 23, 203, 880, 1994, 2324, 1283, 289] :=
  profile_step (0, 3) node129 node131

private theorem node133 :
    profile [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 27, 290, 1601, 4905, 8420, 7799, 3564] :=
  profile_step (0, 1) node125 node132

private theorem node134 :
    profile [(0, 6), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 21, 166, 630, 1213, 1157, 490, 69] :=
  profile_step (0, 6) node67 node82

private theorem node135 :
    profile [(0, 5), (0, 6), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 22, 184, 745, 1538, 1569, 704, 103] :=
  profile_step (0, 5) node134 node92

private theorem node136 :
    profile [(0, 6), (1, 1), (1, 2), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 19, 134, 447, 740, 583, 189, 18] :=
  profile_step (0, 6) node98 node102

private theorem node137 :
    profile [(0, 4), (0, 5), (0, 6), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 23, 203, 879, 1985, 2309, 1287, 292] :=
  profile_step (0, 4) node135 node136

private theorem node138 :
    profile [(0, 6), (1, 1), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 19, 134, 445, 728, 569, 195, 25] :=
  profile_step (0, 6) node107 node109

private theorem node139 :
    profile [(0, 5), (0, 6), (1, 1), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 20, 150, 533, 932, 763, 262, 31] :=
  profile_step (0, 5) node138 node112

private theorem node140 :
    profile [(0, 3), (0, 4), (0, 5), (0, 6), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 24, 223, 1029, 2518, 3241, 2050, 554] :=
  profile_step (0, 3) node137 node139

private theorem node141 :
    profile [(0, 6), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 19, 133, 435, 696, 523, 161, 14] :=
  profile_step (0, 6) node56 node77

private theorem node142 :
    profile [(0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 20, 149, 523, 902, 728, 241, 23] :=
  profile_step (0, 5) node141 node89

private theorem node143 :
    profile [(0, 6), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 17, 104, 289, 373, 203, 37, 1] :=
  profile_step (0, 6) node45 node37

private theorem node144 :
    profile [(0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 21, 166, 627, 1191, 1101, 444, 60] :=
  profile_step (0, 4) node142 node143

private theorem node145 :
    profile [(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 25, 244, 1195, 3145, 4432, 3151, 998] :=
  profile_step (0, 2) node140 node144

private theorem node146 :
    profile [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (6, 0)] = [1, 28, 315, 1845, 6100, 11565, 12231, 6715] :=
  profile_step (0, 0) node133 node145

def values : List ℕ := [1, 28, 315, 1845, 6100, 11565, 12231, 6715]

theorem checked_profile : profile (rows 6) = values := node146

theorem checked_family (k : Fin 8) :
    (family (vertices 6) k).card = values[k.val]'(by simp [values]) := by
  rw [← rows_toFinset 6, ← ways_correct (k : ℕ) (rows 6) (by decide),
    ← profile_get (rows 6) k]
  simp only [checked_profile]

theorem checked_seven : count 6 = 6715 :=
  (family_count 6).symm.trans (checked_family ⟨7, by decide⟩)

end Base6

end OEIS.A394659.Full

/- Part: triangular-grid geometry -/
namespace OEIS.A394659.Full.Geometry

abbrev Point := ℤ × ℤ

/-- A forbidden coincidence or adjacency of two labelled points. The second
disjunct is the same barycentric-distance test as in the natural grid. -/
def BadStep (p q : Point) : Prop :=
  let dx := p.1 - q.1
  let dy := p.2 - q.2
  p = q ∨ dx.natAbs + dy.natAbs + (dx + dy).natAbs = 2

theorem badStep_iff_bounds (p q : Point) :
    BadStep p q ↔
      -1 ≤ p.1 - q.1 ∧ p.1 - q.1 ≤ 1 ∧
      -1 ≤ p.2 - q.2 ∧ p.2 - q.2 ≤ 1 ∧
      -1 ≤ (p.1 + p.2) - (q.1 + q.2) ∧ (p.1 + p.2) - (q.1 + q.2) ≤ 1 := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp only [BadStep, Prod.mk.injEq]
  omega

theorem badStep_iff_offsets (p q : Point) :
    BadStep p q ↔
      let dx := p.1 - q.1
      let dy := p.2 - q.2
      (dx = 0 ∧ dy = 0) ∨ (dx = 1 ∧ dy = 0) ∨ (dx = -1 ∧ dy = 0) ∨
      (dx = 0 ∧ dy = 1) ∨ (dx = 0 ∧ dy = -1) ∨
      (dx = 1 ∧ dy = -1) ∨ (dx = -1 ∧ dy = 1) := by
  rw [badStep_iff_bounds]
  dsimp
  omega

/-- The smallest edge length of a translate of the closed triangular grid
containing the shape. -/
def width (s : Finset Point) (hs : s.Nonempty) : ℤ :=
  s.sup' hs (fun p => p.1 + p.2) - s.inf' hs Prod.fst - s.inf' hs Prod.snd

theorem width_nonneg {s : Finset Point} (hs : s.Nonempty) : 0 ≤ width s hs := by
  obtain ⟨p, hp⟩ := hs
  have hsum := Finset.le_sup' (fun p : Point => p.1 + p.2) hp
  have hx := Finset.inf'_le (Prod.fst : Point → ℤ) hp
  have hy := Finset.inf'_le (Prod.snd : Point → ℤ) hp
  unfold width
  omega

/-- Attaching one point at a forbidden offset raises the width by at most one. -/
theorem width_insert_le {s : Finset Point} {p q : Point} (hp : p ∈ s) (h : BadStep p q) :
    width (insert q s) (s.insert_nonempty q) ≤ width s ⟨p, hp⟩ + 1 := by
  have hsum := Finset.le_sup' (fun p : Point => p.1 + p.2) hp
  have hx := Finset.inf'_le (Prod.fst : Point → ℤ) hp
  have hy := Finset.inf'_le (Prod.snd : Point → ℤ) hp
  obtain ⟨hx₁, hx₂, hy₁, hy₂, hxy₁, hxy₂⟩ := (badStep_iff_bounds p q).mp h
  simp only [width, Finset.sup'_insert ⟨p, hp⟩, Finset.inf'_insert ⟨p, hp⟩]
  change max (q.1 + q.2) _ - min q.1 _ - min q.2 _ ≤ _
  omega

/-- Every point is reachable from the root through points of the shape. -/
def ConnectedFrom (s : Finset Point) (root : Point) : Prop :=
  root ∈ s ∧ ∀ p ∈ s, Relation.ReflTransGen (fun a b => b ∈ s ∧ BadStep a b) root p

private theorem exists_crossing {s t : Finset Point} {root : Point}
    (h : ConnectedFrom s root) (hr : root ∈ t) (ht : t ⊆ s) (hne : t ≠ s) :
    ∃ a ∈ t, ∃ b ∈ s, b ∉ t ∧ BadStep a b := by
  have hst : ¬s ⊆ t := fun hst => hne (Finset.Subset.antisymm ht hst)
  obtain ⟨p, hp, hpt⟩ := Finset.not_subset.mp hst
  have along {q : Point} (path : Relation.ReflTransGen (fun a b => b ∈ s ∧ BadStep a b) root q) :
      q ∈ t ∨ ∃ a ∈ t, ∃ b ∈ s, b ∉ t ∧ BadStep a b := by
    induction path with
    | refl => exact Or.inl hr
    | @tail a b _ step ih =>
      rcases ih with ha | edge
      · by_cases hb : b ∈ t
        · exact Or.inl hb
        · exact Or.inr ⟨a, ha, b, step.1, hb, step.2⟩
      · exact Or.inr edge
  exact (along (h.2 p hp)).resolve_left hpt

/-- A connected finite shape with `m` distinct occupied points has width at
most `m - 1`. The root may be anywhere in the integer lattice. -/
theorem width_le_card_sub_one {s : Finset Point} {root : Point} (h : ConnectedFrom s root) :
    width s ⟨root, h.1⟩ ≤ (s.card : ℤ) - 1 := by
  suffices grow : ∀ n : ℕ, ∀ (t : Finset Point) (hr : root ∈ t), t ⊆ s →
      s.card - t.card = n → width t ⟨root, hr⟩ ≤ (t.card : ℤ) - 1 →
      width s ⟨root, h.1⟩ ≤ (s.card : ℤ) - 1 by
    exact grow _ {root} (by simp) (Finset.singleton_subset_iff.mpr h.1) rfl (by simp [width])
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t hr ht hn hw
    by_cases heq : t = s
    · subst t
      exact hw
    obtain ⟨a, ha, b, hb, hbt, hab⟩ := exists_crossing h hr ht heq
    have hcard := Finset.card_insert_of_notMem hbt
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht, heq⟩)
    have hwidth := width_insert_le ha hab
    apply ih (s.card - (insert b t).card) (by omega) (insert b t)
      (Finset.mem_insert_of_mem hr) (Finset.insert_subset hb ht) rfl
    omega

end OEIS.A394659.Full.Geometry

/- Part: colour switching -/
namespace OEIS.A394659.Full.Switch

open Geometry

inductive Side where
  | left
  | bottom
  | diagonal
  deriving DecidableEq

abbrev Hue := Bool × Bool
abbrev Mark := Point × Hue

/-- The last bit is determined by the first two and the parity. -/
def removed (parity : Bool) (c : Hue) : Side → Bool
  | .left => c.1
  | .bottom => c.2
  | .diagonal => (c.1 ^^ c.2) ^^ parity

def flip : Side → Hue → Hue
  | .left, (a, b) => (!a, b)
  | .bottom, (a, b) => (a, !b)
  | .diagonal, c => c

@[simp] theorem flip_twice (b : Side) (c : Hue) : flip b (flip b c) = c := by
  rcases c with ⟨a, d⟩
  cases b <;> simp [flip]

theorem flip_injective (b : Side) : Function.Injective (flip b) :=
  Function.LeftInverse.injective (flip_twice b)

theorem removed_other (e : Bool) (c : Hue) (a b : Side) (h : a ≠ b) :
    removed (!e) (flip a c) b = removed e c b := by
  rcases c with ⟨x, y⟩
  cases a <;> cases b <;> cases e <;> cases x <;> cases y <;> simp_all [removed, flip]

def onLine (n : ℕ) (p : Point) : Side → Prop
  | .left => p.1 = 0
  | .bottom => p.2 = 0
  | .diagonal => p.1 + p.2 = (n : ℤ)

def InBoard (n : ℕ) (p : Point) : Prop :=
  0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ n

def Eligible (n : ℕ) (e : Bool) (p : Point) (c : Hue) : Prop :=
  InBoard n p ∧ ∀ b, removed e c b = true → ¬onLine n p b

theorem misses_line {s : Finset Point} {root : Point} (hc : ConnectedFrom s root)
    (hsize : s.card ≤ 7) {n : ℕ} (hn : 7 ≤ n) :
    ∃ b, ∀ p ∈ s, ¬onLine n p b := by
  classical
  by_contra! h
  obtain ⟨l, hl, el⟩ := h Side.left
  obtain ⟨b, hb, eb⟩ := h Side.bottom
  obtain ⟨d, hd, ed⟩ := h Side.diagonal
  have hwidth := width_le_card_sub_one hc
  have hx := Finset.inf'_le (Prod.fst : Point → ℤ) hl
  have hy := Finset.inf'_le (Prod.snd : Point → ℤ) hb
  have hsum := Finset.le_sup' (fun p : Point => p.1 + p.2) hd
  change l.1 = 0 at el
  change b.2 = 0 at eb
  change d.1 + d.2 = (n : ℤ) at ed
  unfold width at hwidth
  omega

theorem bad_symm (a b : Point) : BadStep a b ↔ BadStep b a := by
  rw [badStep_iff_bounds, badStep_iff_bounds]
  omega

def edge (s : Finset Point) (a b : Point) : Prop :=
  a ∈ s ∧ b ∈ s ∧ BadStep a b

noncomputable def component (s : Finset Point) (p : Point) : Finset Point := by
  classical
  exact s.filter (Relation.ReflTransGen (edge s) p)

@[simp] theorem mem_component {s : Finset Point} {p q : Point} :
    q ∈ component s p ↔ q ∈ s ∧ Relation.ReflTransGen (edge s) p q := by
  classical
  simp [component]

theorem component_connected {s : Finset Point} {p : Point} (hp : p ∈ s) :
    ConnectedFrom (component s p) p := by
  have lift {r} (h : Relation.ReflTransGen (edge s) p r) :
      Relation.ReflTransGen (fun a b => b ∈ component s p ∧ BadStep a b) p r := by
    induction h with
    | refl => exact .refl
    | tail before step ih =>
      exact ih.tail ⟨mem_component.mpr ⟨step.2.1, before.tail step⟩, step.2.2⟩
  exact ⟨mem_component.mpr ⟨hp, .refl⟩, fun _ hr => lift ((mem_component.mp hr).2)⟩

theorem component_agrees {s : Finset Point} {p q : Point} (hp : p ∈ s) (hq : q ∈ s)
    (h : BadStep p q) : component s p = component s q := by
  have pq : Relation.ReflTransGen (edge s) p q := .single ⟨hp, hq, h⟩
  have qp : Relation.ReflTransGen (edge s) q p := .single ⟨hq, hp, (bad_symm _ _).mp h⟩
  ext r
  simp only [mem_component]
  exact ⟨fun a => ⟨a.1, qp.trans a.2⟩, fun a => ⟨a.1, pq.trans a.2⟩⟩

noncomputable def chooseSide (n : ℕ) (s : Finset Point) : Side := by
  classical
  exact if h : ∃ b, ∀ p ∈ s, ¬onLine n p b then h.choose else Side.left

theorem chooseSide_missed {n : ℕ} {s : Finset Point}
    (h : ∃ b, ∀ p ∈ s, ¬onLine n p b) : ∀ p ∈ s, ¬onLine n p (chooseSide n s) := by
  classical
  simpa only [chooseSide, dif_pos h] using h.choose_spec

noncomputable def sideAt (n : ℕ) (s : Finset Point) (p : Point) : Side :=
  chooseSide n (component s p)

theorem sideAt_missed {s : Finset Point} {p : Point} (hp : p ∈ s) (hsize : s.card ≤ 7)
    {n : ℕ} (hn : 7 ≤ n) : ¬onLine n p (sideAt n s p) := by
  have hconn := component_connected hp
  have hsub : component s p ⊆ s := fun _ h => (mem_component.mp h).1
  exact chooseSide_missed (misses_line hconn ((Finset.card_le_card hsub).trans hsize) hn) p hconn.1

theorem sideAt_agrees {n : ℕ} {s : Finset Point} {p q : Point}
    (hp : p ∈ s) (hq : q ∈ s) (h : BadStep p q) : sideAt n s p = sideAt n s q :=
  congrArg (chooseSide n) (component_agrees hp hq h)

def support (m : Finset Mark) : Finset Point := m.image Prod.fst

theorem mem_support_of_mem {m : Finset Mark} {z : Mark} (h : z ∈ m) : z.1 ∈ support m :=
  Finset.mem_image_of_mem _ h

noncomputable def paint (n : ℕ) (s : Finset Point) (z : Mark) : Mark :=
  (z.1, flip (sideAt n s z.1) z.2)

@[simp] theorem paint_twice (n : ℕ) (s : Finset Point) (z : Mark) :
    paint n s (paint n s z) = z := by simp [paint]

noncomputable def recolor (n : ℕ) (m : Finset Mark) : Finset Mark :=
  m.image (paint n (support m))

@[simp] theorem support_recolor (n : ℕ) (m : Finset Mark) :
    support (recolor n m) = support m := by
  simp [support, recolor, Finset.image_image, Function.comp_def, paint]

@[simp] theorem recolor_twice (n : ℕ) (m : Finset Mark) :
    recolor n (recolor n m) = m := by
  change (recolor n m).image (paint n (support (recolor n m))) = m
  rw [support_recolor]
  simp [recolor, Finset.image_image, Function.comp_def]

@[simp] theorem card_recolor (n : ℕ) (m : Finset Mark) : (recolor n m).card = m.card := by
  exact Finset.card_image_of_injective m (Function.LeftInverse.injective (paint_twice n (support m)))

/-- Marks of a given color form an independent set on its eligible board. -/
def Valid (n : ℕ) (e : Bool) (m : Finset Mark) : Prop :=
  (∀ z ∈ m, Eligible n e z.1 z.2) ∧
  (∀ a ∈ m, ∀ b ∈ m, BadStep a.1 b.1 → a.2 = b.2 → a = b)

theorem valid_recolor {n : ℕ} (hn : 7 ≤ n) {e : Bool} {m : Finset Mark}
    (hc : m.card ≤ 7) (h : Valid n e m) : Valid n (!e) (recolor n m) := by
  have hs : (support m).card ≤ 7 := Finset.card_image_le.trans hc
  constructor
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨(h.1 a ha).1, ?_⟩
    intro b hb
    have ha' := mem_support_of_mem ha
    change removed (!e) (flip (sideAt n (support m) a.1) a.2) b = true at hb
    change ¬onLine n a.1 b
    by_cases eq : sideAt n (support m) a.1 = b
    · rw [← eq]
      exact sideAt_missed ha' hs hn
    · exact (h.1 a ha).2 b ((removed_other e a.2 _ b eq).symm.trans hb)
  · intro z hz w hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
    intro hab heq
    change BadStep a.1 b.1 at hab
    change flip (sideAt n (support m) a.1) a.2 = flip (sideAt n (support m) b.1) b.2 at heq
    rw [sideAt_agrees (mem_support_of_mem ha) (mem_support_of_mem hb) hab] at heq
    exact congrArg (paint n (support m)) (h.2 a ha b hb hab (flip_injective _ heq))

abbrev Marking (n : ℕ) (e : Bool) (k : ℕ) :=
  {m : Finset Mark // Valid n e m ∧ m.card = k}

noncomputable def parityEquiv {n k : ℕ} (hn : 7 ≤ n) (hk : k ≤ 7) :
    Marking n false k ≃ Marking n true k where
  toFun m := ⟨recolor n m.val, valid_recolor hn (m.property.2.le.trans hk) m.property.1,
    (card_recolor ..).trans m.property.2⟩
  invFun m := ⟨recolor n m.val, valid_recolor hn (m.property.2.le.trans hk) m.property.1,
    (card_recolor ..).trans m.property.2⟩
  left_inv _ := Subtype.ext (recolor_twice ..)
  right_inv _ := Subtype.ext (recolor_twice ..)

theorem even_odd_card {n k : ℕ} (hn : 7 ≤ n) (hk : k ≤ 7) :
    Nat.card (Marking n false k) = Nat.card (Marking n true k) :=
  Nat.card_congr (parityEquiv hn hk)

end OEIS.A394659.Full.Switch

/- Part: the recurrence -/
namespace OEIS.A394659.Full.Recurrence

open scoped BigOperators

abbrev Profile := ℕ → ℚ

def convolve (a b : Profile) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (k+1), a i * b (k-i)

def four (a b c d : Profile) : Profile := convolve a (convolve b (convolve c d))

def Agree (a b : Profile) : Prop := ∀ k, k ≤ 7 → a k = b k

theorem agree_refl (a : Profile) : Agree a a := fun _ _ => rfl

theorem agree_convolve {a b c d : Profile} (hab : Agree a b) (hcd : Agree c d) :
    Agree (convolve a c) (convolve b d) := by
  intro k hk
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  rw [hab i (by omega), hcd (k-i) (by omega)]

theorem agree_four {a b c d A B C D : Profile}
    (ha : Agree a A) (hb : Agree b B) (hc : Agree c C) (hd : Agree d D) :
    Agree (four a b c d) (four A B C D) :=
  agree_convolve ha (agree_convolve hb (agree_convolve hc hd))

@[simp] theorem convolve_zero (a b : Profile) : convolve a b 0 = a 0 * b 0 := by
  simp [convolve]

/-- Coefficient recursion cancels a factor with constant coefficient one through degree seven. -/
theorem cancel {a b c : Profile} (hc : c 0 = 1) (h : Agree (convolve a c) (convolve b c)) :
    Agree a b := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he := h j hj
    have small : ∑ i ∈ Finset.range j, a i * c (j-i) =
        ∑ i ∈ Finset.range j, b i * c (j-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hlt := Finset.mem_range.mp hi
      rw [ih i hlt (by omega)]
    simp only [convolve, Finset.sum_range_succ, Nat.sub_self, hc, mul_one, small] at he
    exact add_left_cancel he

/-- The sequence starts at side four. The first relation is for side seven. -/
def Evolves (p : ℕ → Profile) : Prop := ∀ t,
  Agree (four (p (t+3)) (p (t+1)) (p (t+1)) (p (t+1)))
    (four (p (t+2)) (p (t+2)) (p (t+2)) (p t))

theorem determined_by_three {p q : ℕ → Profile} (hp : Evolves p) (hq : Evolves q)
    (unit : ∀ t, p t 0 = 1) (base : ∀ j, j < 3 → Agree (p j) (q j)) :
    ∀ t, Agree (p t) (q t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    rcases t with _ | t
    · exact base 0 (by decide)
    rcases t with _ | t
    · exact base 1 (by decide)
    rcases t with _ | t
    · exact base 2 (by decide)
    have h₀ := ih t (by omega)
    have h₁ := ih (t+1) (by omega)
    have h₂ := ih (t+2) (by omega)
    apply cancel (c := convolve (p (t+1)) (convolve (p (t+1)) (p (t+1))))
    · simp [unit]
    · intro k hk
      exact (hp t k hk).trans <| (agree_four h₂ h₂ h₂ h₀ k hk).trans <|
        (hq t k hk).symm.trans (agree_four (agree_refl _) h₁ h₁ h₁ k hk).symm

end OEIS.A394659.Full.Recurrence

/- Part: board layers -/
namespace OEIS.A394659.Full.Switch

open Geometry

def dx (e : Bool) (c : Hue) := (removed e c .left).toNat
def dy (e : Bool) (c : Hue) := (removed e c .bottom).toNat
def dz (e : Bool) (c : Hue) := (removed e c .diagonal).toNat
def deficit (e : Bool) (c : Hue) := dx e c + dy e c + dz e c

theorem deficit_le (e : Bool) (c : Hue) : deficit e c ≤ 3 := by
  have hx := (removed e c .left).toNat_le
  have hy := (removed e c .bottom).toNat_le
  have hz := (removed e c .diagonal).toNat_le
  unfold deficit dx dy dz
  omega

theorem forall_side (P : Side → Prop) :
    (∀ b, P b) ↔ P .left ∧ P .bottom ∧ P .diagonal := by
  constructor
  · intro h; exact ⟨h _, h _, h _⟩
  · rintro ⟨hl, hb, hd⟩ b
    cases b <;> assumption

theorem eligible_bounds (n : ℕ) (e : Bool) (p : Point) (c : Hue) :
    Eligible n e p c ↔ (dx e c : ℤ) ≤ p.1 ∧ (dy e c : ℤ) ≤ p.2 ∧
      p.1 + p.2 + dz e c ≤ n := by
  rcases c with ⟨a, b⟩
  cases a <;> cases b <;> cases e <;>
    simp [Eligible, InBoard, forall_side, dx, dy, dz, onLine, removed] <;> omega

def shift (a b : ℕ) : Vertex ↪ Point where
  toFun p := ((p.1 : ℤ) + a, (p.2 : ℤ) + b)
  inj' := by
    rintro ⟨x, y⟩ ⟨u, v⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega

@[simp] theorem shift_apply (a b : ℕ) (p : Vertex) :
    shift a b p = ((p.1 : ℤ) + a, (p.2 : ℤ) + b) := rfl

def unshift (a b : ℕ) (p : Point) : Vertex :=
  ((p.1-a).toNat, (p.2-b).toNat)

theorem shift_unshift {n : ℕ} {e : Bool} {c : Hue} {p : Point} (h : Eligible n e p c) :
    shift (dx e c) (dy e c) (unshift (dx e c) (dy e c) p) = p := by
  obtain ⟨hx, hy, _⟩ := (eligible_bounds ..).mp h
  rw [shift_apply]
  apply Prod.ext <;> dsimp [unshift] <;> omega

theorem eligible_shift {n : ℕ} {e : Bool} {c : Hue} (hn : deficit e c ≤ n) (p : Vertex) :
    Eligible n e (shift (dx e c) (dy e c) p) c ↔ p ∈ vertices (n-deficit e c) := by
  rw [eligible_bounds]
  simp only [vertices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  simp only [shift_apply]
  unfold deficit at hn ⊢
  omega

theorem bad_shift (a b : ℕ) (p q : Vertex) :
    BadStep (shift a b p) (shift a b q) ↔ p = q ∨ adjacent p q := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨u, v⟩
  simp [BadStep, shift_apply, adjacent, Prod.mk.injEq]

def LayerGood (n : ℕ) (e : Bool) (c : Hue) (s : Finset Point) : Prop :=
  (∀ p ∈ s, Eligible n e p c) ∧ ∀ p ∈ s, ∀ q ∈ s, BadStep p q → p = q

abbrev Layer (n : ℕ) (e : Bool) (c : Hue) (k : ℕ) :=
  {s : Finset Point // LayerGood n e c s ∧ s.card = k}

theorem layer_shift_iff {n : ℕ} {e : Bool} {c : Hue} (hn : deficit e c ≤ n)
    (s : Finset Vertex) :
    LayerGood n e c (s.map (shift (dx e c) (dy e c))) ↔
      s ⊆ vertices (n-deficit e c) ∧ Independent s := by
  constructor
  · intro h
    constructor
    · intro p hp
      exact (eligible_shift hn p).mp (h.1 _ (Finset.mem_map_of_mem _ hp))
    · intro p hp q hq hadj
      have eq := h.2 _ (Finset.mem_map_of_mem _ hp) _ (Finset.mem_map_of_mem _ hq)
        ((bad_shift _ _ p q).mpr (Or.inr hadj))
      have hpq := (shift _ _).injective eq
      subst q
      simpa [adjacent] using hadj
  · rintro ⟨hsub, hind⟩
    constructor
    · intro z hz
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
      exact (eligible_shift hn p).mpr (hsub hp)
    · intro z hz w hw hbad
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw
      have eq := ((bad_shift _ _ p q).mp hbad).resolve_right (hind _ hp _ hq)
      exact congrArg _ eq

def toLayer {n : ℕ} {e : Bool} {c : Hue} {k : ℕ} (hn : deficit e c ≤ n)
    (s : ↥(family (vertices (n-deficit e c)) k)) : Layer n e c k :=
  ⟨s.val.map (shift (dx e c) (dy e c)), by
    obtain ⟨hsub, hcard, hind⟩ := mem_family.mp s.property
    exact ⟨(layer_shift_iff hn _).mpr ⟨hsub, hind⟩, (Finset.card_map ..).trans hcard⟩⟩

noncomputable def layerEquiv {n : ℕ} {e : Bool} {c : Hue} {k : ℕ} (hn : deficit e c ≤ n) :
    ↥(family (vertices (n-deficit e c)) k) ≃ Layer n e c k := by
  apply Equiv.ofBijective (toLayer hn)
  constructor
  · intro a b h
    apply Subtype.ext
    exact Finset.map_injective (shift (dx e c) (dy e c)) (congrArg Subtype.val h)
  · intro s
    let source := s.val.image (unshift (dx e c) (dy e c))
    have hmap : source.map (shift (dx e c) (dy e c)) = s.val := by
      ext z
      constructor
      · intro hz
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        simpa only [shift_unshift (s.property.1.1 p hp)] using hp
      · intro hz
        exact Finset.mem_map.mpr ⟨_, Finset.mem_image_of_mem _ hz,
          shift_unshift (s.property.1.1 z hz)⟩
    obtain ⟨hsub, hind⟩ := (layer_shift_iff hn source).mp (hmap.symm ▸ s.property.1)
    have hcard : source.card = k := (Finset.card_map ..).symm.trans
      ((congrArg Finset.card hmap).trans s.property.2)
    exact ⟨⟨source, mem_family.mpr ⟨hsub, hcard, hind⟩⟩, Subtype.ext hmap⟩

theorem card_layer {n : ℕ} {e : Bool} {c : Hue} {k : ℕ} (hn : deficit e c ≤ n) :
    Nat.card (Layer n e c k) = (family (vertices (n-deficit e c)) k).card := by
  rw [← Nat.card_congr (layerEquiv hn), Nat.card_eq_fintype_card, Fintype.card_coe]

end OEIS.A394659.Full.Switch

/- Part: layer splitting -/
namespace OEIS.A394659.Full.Switch

open Geometry

def Uses (colors : Finset Hue) (m : Finset Mark) : Prop := ∀ z ∈ m, z.2 ∈ colors
def Free (c : Hue) (m : Finset Mark) : Prop := ∀ z ∈ m, z.2 ≠ c

abbrev Within (n : ℕ) (e : Bool) (colors : Finset Hue) (k : ℕ) :=
  {m : Finset Mark // Valid n e m ∧ m.card = k ∧ Uses colors m}

def tag (c : Hue) : Point ↪ Mark where
  toFun p := (p, c)
  inj' _ _ h := congrArg Prod.fst h

def tagged (c : Hue) (s : Finset Point) := s.map (tag c)
def extract (c : Hue) (m : Finset Mark) := (m.filter fun z => z.2 = c).image Prod.fst
def rest (c : Hue) (m : Finset Mark) := m.filter fun z => z.2 ≠ c
def join (c : Hue) (s : Finset Point) (m : Finset Mark) := tagged c s ∪ m

@[simp] theorem mem_tagged {z : Mark} {c : Hue} {s : Finset Point} :
    z ∈ tagged c s ↔ z.1 ∈ s ∧ z.2 = c := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp h
    exact ⟨hp, rfl⟩
  · rintro ⟨hp, hc⟩
    exact Finset.mem_map.mpr ⟨z.1, hp, Prod.ext rfl hc.symm⟩

@[simp] theorem mem_extract {p : Point} {c : Hue} {m : Finset Mark} :
    p ∈ extract c m ↔ (p, c) ∈ m := by
  constructor
  · rintro hp
    obtain ⟨⟨q, d⟩, hz, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h, eq⟩ := Finset.mem_filter.mp hz
    change d = c at eq
    simpa only [eq] using h
  · intro hp
    exact Finset.mem_image.mpr ⟨(p, c), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩

@[simp] theorem mem_rest {z : Mark} {c : Hue} {m : Finset Mark} :
    z ∈ rest c m ↔ z ∈ m ∧ z.2 ≠ c := Finset.mem_filter

theorem rest_free (c : Hue) (m : Finset Mark) : Free c (rest c m) :=
  fun _ h => (mem_rest.mp h).2

theorem free_of_uses {c : Hue} {cs : Finset Hue} {m : Finset Mark}
    (hc : c ∉ cs) (h : Uses cs m) : Free c m := fun z hz e => hc (e ▸ h z hz)

theorem assemble (c : Hue) (m : Finset Mark) : join c (extract c m) (rest c m) = m := by
  ext ⟨p, d⟩
  by_cases hd : d = c <;> simp [join, hd]

theorem extract_join (c : Hue) (s : Finset Point) {m : Finset Mark} (hf : Free c m) :
    extract c (join c s m) = s := by
  ext p
  have hnot : (p, c) ∉ m := fun h => hf _ h rfl
  simp [join, hnot]

theorem rest_join (c : Hue) (s : Finset Point) {m : Finset Mark} (hf : Free c m) :
    rest c (join c s m) = m := by
  ext z
  simp only [mem_rest, join, Finset.mem_union, mem_tagged]
  constructor
  · rintro ⟨h | h, ne⟩
    · exact False.elim (ne h.2)
    · exact h
  · intro h
    exact ⟨Or.inr h, hf z h⟩

theorem card_join (c : Hue) (s : Finset Point) {m : Finset Mark} (hf : Free c m) :
    (join c s m).card = s.card + m.card := by
  unfold join
  rw [Finset.card_union_of_disjoint, tagged, Finset.card_map]
  apply Finset.disjoint_left.mpr
  intro z hz hm
  exact hf z hm (mem_tagged.mp hz).2

theorem valid_restrict {n : ℕ} {e : Bool} {a b : Finset Mark}
    (h : a ⊆ b) (hb : Valid n e b) : Valid n e a :=
  ⟨fun _ hz => hb.1 _ (h hz), fun _ hz _ hw => hb.2 _ (h hz) _ (h hw)⟩

theorem good_extract {n : ℕ} {e : Bool} {m : Finset Mark} (h : Valid n e m) (c : Hue) :
    LayerGood n e c (extract c m) := by
  refine ⟨fun p hp => h.1 (p, c) (mem_extract.mp hp), ?_⟩
  intro p hp q hq hbad
  exact congrArg Prod.fst (h.2 (p, c) (mem_extract.mp hp) (q, c) (mem_extract.mp hq) hbad rfl)

theorem valid_join {n : ℕ} {e : Bool} {c : Hue} {s : Finset Point} {m : Finset Mark}
    (hg : LayerGood n e c s) (hm : Valid n e m) (hf : Free c m) : Valid n e (join c s m) := by
  constructor
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hp, hc⟩ := mem_tagged.mp hz
      simpa only [hc] using hg.1 _ hp
    · exact hm.1 _ hz
  · intro a ha b hb hbad eq
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact Prod.ext (hg.2 _ (mem_tagged.mp ha).1 _ (mem_tagged.mp hb).1 hbad) eq
    · exact False.elim (hf _ hb (eq.symm.trans (mem_tagged.mp ha).2))
    · exact False.elim (hf _ ha (eq.trans (mem_tagged.mp hb).2))
    · exact hm.2 _ ha _ hb hbad eq

def pack {n k : ℕ} {e : Bool} {c : Hue} {cs : Finset Hue} (hc : c ∉ cs)
    (p : Σ i : Fin (k+1), Layer n e c i × Within n e cs (k-i)) : Within n e (insert c cs) k := by
  rcases p with ⟨i, l, r⟩
  have hfree := free_of_uses hc r.property.2.2
  refine ⟨join c l.val r.val, valid_join l.property.1 r.property.1 hfree, ?_, ?_⟩
  · rw [card_join _ _ hfree, l.property.2, r.property.2.1]
    omega
  · intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact Finset.mem_insert.mpr (Or.inl (mem_tagged.mp h).2)
    · exact Finset.mem_insert_of_mem (r.property.2.2 _ h)

noncomputable def splitEquiv {n k : ℕ} {e : Bool} {c : Hue} {cs : Finset Hue} (hc : c ∉ cs) :
    (Σ i : Fin (k+1), Layer n e c i × Within n e cs (k-i)) ≃ Within n e (insert c cs) k := by
  apply Equiv.ofBijective (pack hc)
  constructor
  · rintro ⟨i, l, r⟩ ⟨j, l', r'⟩ h
    have eq : join c l.val r.val = join c l'.val r'.val := congrArg Subtype.val h
    have hf := free_of_uses hc r.property.2.2
    have hf' := free_of_uses hc r'.property.2.2
    have hl : l.val = l'.val := by
      simpa only [extract_join _ _ hf, extract_join _ _ hf'] using congrArg (extract c) eq
    have hij : i = j := Fin.ext (l.property.2.symm.trans ((congrArg Finset.card hl).trans l'.property.2))
    subst j
    have hr : r.val = r'.val := by
      simpa only [rest_join _ _ hf, rest_join _ _ hf'] using congrArg (rest c) eq
    cases Subtype.ext hl
    cases Subtype.ext hr
    rfl
  · intro m
    have hs := assemble c m.val
    have hcard : (extract c m.val).card + (rest c m.val).card = k :=
      (card_join c _ (rest_free c _)).symm.trans ((congrArg Finset.card hs).trans m.property.2.1)
    let i : Fin (k+1) := ⟨(extract c m.val).card, by omega⟩
    let l : Layer n e c i := ⟨_, good_extract m.property.1 c, rfl⟩
    have hu : Uses cs (rest c m.val) := by
      intro z hz
      obtain ⟨hm, ne⟩ := mem_rest.mp hz
      exact (Finset.mem_insert.mp (m.property.2.2 _ hm)).resolve_left ne
    have hrCard : (rest c m.val).card = k - (extract c m.val).card := by omega
    let r : Within n e cs (k-i) :=
      ⟨rest c m.val, valid_restrict (Finset.filter_subset _ _) m.property.1, hrCard, hu⟩
    exact ⟨⟨i, l, r⟩, Subtype.ext hs⟩

end OEIS.A394659.Full.Switch

/- Part: board evolution -/
namespace OEIS.A394659.Full.Switch

open scoped BigOperators
open Recurrence

theorem only_empty {n k : ℕ} {e : Bool} (m : Within n e ∅ k) : m.val = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  exact fun z hz => Finset.notMem_empty _ (m.property.2.2 z hz)

theorem empty_within_card (n k : ℕ) (e : Bool) :
    Nat.card (Within n e ∅ k) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl, Nat.card_eq_one_iff_exists]
    refine ⟨⟨∅, ?_, by simp, ?_⟩, fun y => Subtype.ext (only_empty y)⟩
    · simp [Valid]
    · simp [Uses]
  · letI : IsEmpty (Within n e ∅ k) := ⟨fun m => hk (by
      have h := m.property.2.1
      simpa only [only_empty m, Finset.card_empty] using h.symm)⟩
    simp [hk]

theorem within_finite {n : ℕ} (hn : 7 ≤ n) (e : Bool) (cs : Finset Hue) (k : ℕ) :
    Finite (Within n e cs k) := by
  induction cs using Finset.induction_on generalizing k with
  | empty =>
    letI : Subsingleton (Within n e ∅ k) := ⟨fun a b => Subtype.ext
      ((only_empty a).trans (only_empty b).symm)⟩
    infer_instance
  | @insert c cs hc ih =>
    letI (i : Fin (k+1)) : Finite (Layer n e c i) :=
      Finite.of_equiv _ (layerEquiv ((deficit_le e c).trans (by omega)) )
    letI (i : Fin (k+1)) : Finite (Within n e cs (k-i)) := ih _
    exact Finite.of_equiv _ (splitEquiv hc)

def actual (n : ℕ) : Profile := fun k => (family (vertices n) k).card

noncomputable def restricted (n : ℕ) (e : Bool) (cs : Finset Hue) : Profile :=
  fun k => Nat.card (Within n e cs k)

def delta : Profile := fun k => if k = 0 then 1 else 0

theorem convolve_delta (a : Profile) : convolve a delta = a := by
  funext k
  unfold convolve
  rw [Finset.sum_eq_single k]
  · simp [delta]
  · intro i hi ne
    have hlt := Finset.mem_range.mp hi
    have hn : k-i ≠ 0 := by omega
    simp [delta, hn]
  · simp

theorem restricted_empty (n : ℕ) (e : Bool) : restricted n e ∅ = delta := by
  funext k
  simp only [restricted, empty_within_card, delta]
  split <;> norm_num

theorem restricted_insert {n : ℕ} (hn : 7 ≤ n) {e : Bool} {c : Hue} {cs : Finset Hue}
    (hc : c ∉ cs) : restricted n e (insert c cs) =
      convolve (actual (n-deficit e c)) (restricted n e cs) := by
  funext k
  have hfit : deficit e c ≤ n := (deficit_le e c).trans (by omega)
  letI (i : Fin (k+1)) : Finite (Layer n e c i) := Finite.of_equiv _ (layerEquiv hfit)
  letI (i : Fin (k+1)) : Finite (Within n e cs (k-i)) := within_finite hn e cs _
  have card_eq := Nat.card_congr (splitEquiv (n := n) (k := k) (e := e) hc).symm
  rw [Nat.card_sigma] at card_eq
  simp only [Nat.card_prod, card_layer hfit] at card_eq
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    (family (vertices (n-deficit e c)) i).card * Nat.card (Within n e cs (k-i)))] at card_eq
  change (Nat.card (Within n e (insert c cs) k) : ℚ) =
    ∑ i ∈ Finset.range (k+1), ((family (vertices (n-deficit e c)) i).card : ℚ) *
      (Nat.card (Within n e cs (k-i)) : ℚ)
  simp only [card_eq, Nat.cast_sum, Nat.cast_mul]

abbrev c₀ : Hue := (false,false)
abbrev c₁ : Hue := (false,true)
abbrev c₂ : Hue := (true,false)
abbrev c₃ : Hue := (true,true)

theorem four_colors : (Finset.univ : Finset Hue) = {c₀, c₁, c₂, c₃} := by decide

theorem full_product {n : ℕ} (hn : 7 ≤ n) (e : Bool) :
    restricted n e Finset.univ =
      four (actual (n-deficit e c₀)) (actual (n-deficit e c₁))
        (actual (n-deficit e c₂)) (actual (n-deficit e c₃)) := by
  rw [four_colors, restricted_insert hn (by decide : c₀ ∉ ({c₁,c₂,c₃} : Finset Hue)),
    restricted_insert hn (by decide : c₁ ∉ ({c₂,c₃} : Finset Hue)),
    restricted_insert hn (by decide : c₂ ∉ ({c₃} : Finset Hue))]
  have hs : ({c₃} : Finset Hue) = insert c₃ ∅ := rfl
  rw [hs, restricted_insert hn (Finset.notMem_empty c₃), restricted_empty, convolve_delta]
  rfl

def unrestricted (n k : ℕ) (e : Bool) : Marking n e k ≃ Within n e Finset.univ k where
  toFun m := ⟨m.val, m.property.1, m.property.2, fun _ _ => Finset.mem_univ _⟩
  invFun m := ⟨m.val, m.property.1, m.property.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

def boards (t : ℕ) := actual (t+4)

theorem boards_evolve : Evolves boards := by
  intro t k hk
  have hn : 7 ≤ t+7 := by omega
  have heq := ((Nat.card_congr (unrestricted (t+7) k false)).symm.trans
      (even_odd_card hn hk)).trans (Nat.card_congr (unrestricted (t+7) k true))
  have hcast : restricted (t+7) false Finset.univ k = restricted (t+7) true Finset.univ k :=
    congrArg (fun x : ℕ => (x : ℚ)) heq
  rw [full_product hn false, full_product hn true] at hcast
  exact hcast

theorem boards_unit (t : ℕ) : boards t 0 = 1 := by
  simp [boards, actual, family, Finset.filter_singleton]

end OEIS.A394659.Full.Switch

/- Part: jet polynomials -/
namespace OEIS.A394659.Full.PolyCheck

open scoped BigOperators
open Recurrence

abbrev Poly := List ℚ
abbrev Jet := ℕ → Poly

def evaluate : Poly → ℚ → ℚ
  | [], _ => 0
  | a :: p, x => a + x * evaluate p x

def add : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: add p q

def mul : Poly → Poly → Poly
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => add ((b :: q).map fun v => a*v) (0 :: mul p (b :: q))

theorem evaluate_add (p q : Poly) (x : ℚ) :
    evaluate (add p q) x = evaluate p x + evaluate q x := by
  induction p generalizing q with
  | nil => simp [add, evaluate]
  | cons a p ih =>
    cases q with
    | nil => simp [add, evaluate]
    | cons b q => simp only [add, evaluate, ih]; ring

theorem evaluate_map (p : Poly) (c x : ℚ) :
    evaluate (p.map fun v => c*v) x = c * evaluate p x := by
  induction p with
  | nil => simp [evaluate]
  | cons a p ih => simp only [List.map_cons, evaluate, ih]; ring

theorem evaluate_mul (p q : Poly) (x : ℚ) :
    evaluate (mul p q) x = evaluate p x * evaluate q x := by
  induction p generalizing q with
  | nil => simp [mul, evaluate]
  | cons a p ih =>
    cases q with
    | nil => simp [mul, evaluate]
    | cons b q =>
      simp only [mul, evaluate_add, evaluate_map, evaluate, ih]
      ring

def translate (h : ℚ) : Poly → Poly
  | [] => []
  | a :: p => add [a] (mul [h, 1] (translate h p))

theorem evaluate_translate (p : Poly) (h x : ℚ) :
    evaluate (translate h p) x = evaluate p (x+h) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [translate, evaluate_add, evaluate_mul, evaluate, ih]
    ring

def productTerms (f g : Jet) (k : ℕ) : ℕ → Poly
  | 0 => []
  | i+1 => add (productTerms f g k i) (mul (f i) (g (k-i)))

def jetMul (f g : Jet) (k : ℕ) := productTerms f g k (k+1)
def jetFour (a b c d : Jet) : Jet := jetMul a (jetMul b (jetMul c d))
def atValue (f : Jet) (x : ℚ) : Profile := fun k => evaluate (f k) x
def shifted (f : Jet) (h : ℚ) : Jet := fun k => translate h (f k)

theorem evaluate_partial (f g : Jet) (k m : ℕ) (x : ℚ) :
    evaluate (productTerms f g k m) x =
      ∑ i ∈ Finset.range m, evaluate (f i) x * evaluate (g (k-i)) x := by
  induction m with
  | zero => simp [productTerms, evaluate]
  | succ m ih => simp only [productTerms, evaluate_add, evaluate_mul, ih, Finset.sum_range_succ]

theorem atValue_mul (f g : Jet) (x : ℚ) :
    atValue (jetMul f g) x = convolve (atValue f x) (atValue g x) := by
  funext k
  exact evaluate_partial f g k (k+1) x

theorem atValue_four (a b c d : Jet) (x : ℚ) :
    atValue (jetFour a b c d) x = four (atValue a x) (atValue b x) (atValue c x) (atValue d x) := by
  simp only [jetFour, four, atValue_mul]

theorem atValue_shifted (f : Jet) (h x : ℚ) : atValue (shifted f h) x = atValue f (x+h) := by
  funext k
  exact evaluate_translate (f k) h x

end OEIS.A394659.Full.PolyCheck

/- Part: candidate polynomial data -/
namespace OEIS.A394659.Full.PolyCheck
open Recurrence

def coefficients : Jet
  | 0 => [1]
  | 1 => [1, (3 / 2), (1 / 2)]
  | 2 => [0, (-3 / 4), (-1 / 8), (3 / 4), (1 / 8)]
  | 3 => [0, (-13 / 4), (17 / 3), (-39 / 16), (-3 / 16), (3 / 16), (1 / 48)]
  | 4 => [-38, (655 / 8), (-5525 / 96), (391 / 32), (1001 / 384), (-9 / 8), (-11 / 192), (1 / 32), (1 / 384)]
  | 5 => [765, (-43773 / 40), (84691 / 160), (-3699 / 64), (-11675 / 384), (10101 / 1280), (457 / 768), (-35 / 128), (-1 / 96), (1 / 256), (1 / 3840)]
  | 6 => [-11166, (63549 / 5), (-2278171 / 480), (292951 / 1920), (3722491 / 11520), (-146393 / 2560), (-115687 / 15360), (18053 / 7680), (827 / 9216), (-23 / 512), (-7 / 5120), (1 / 2560), (1 / 46080)]
  | 7 => [143932, (-3913309 / 28), (141547849 / 3360), (3057019 / 1920), (-2369147 / 720), (519859 / 1280), (1034501 / 11520), (-4354111 / 215040), (-107311 / 92160), (13883 / 30720), (185 / 18432), (-57 / 10240), (-13 / 92160), (1 / 30720), (1 / 645120)]
  | _ => []

def candidate (t : ℕ) : Profile := atValue coefficients ((t : ℚ)+4)

theorem candidate_seven (n : ℕ) :
    645120 * atValue coefficients (n : ℚ) 7 = (numerator (n : ℤ) : ℚ) := by
  simp only [atValue, coefficients, evaluate, numerator]
  push_cast
  ring

end OEIS.A394659.Full.PolyCheck

/- Part: candidate evolution -/
namespace OEIS.A394659.Full.PolyCheck

open Recurrence

def evenJet : Jet := jetFour (shifted coefficients 7) (shifted coefficients 5)
    (shifted coefficients 5) (shifted coefficients 5)
def oddJet : Jet := jetFour (shifted coefficients 6) (shifted coefficients 6)
    (shifted coefficients 6) (shifted coefficients 4)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem jet_identity (k : ℕ) (hk : k ≤ 7) : evenJet k = oddJet k := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem candidate_evolves : Evolves candidate := by
  intro t k hk
  have h := congrArg (fun p => evaluate p (t : ℚ)) (jet_identity k hk)
  change atValue (jetFour (shifted coefficients 7) (shifted coefficients 5)
    (shifted coefficients 5) (shifted coefficients 5)) (t : ℚ) k =
    atValue (jetFour (shifted coefficients 6) (shifted coefficients 6)
    (shifted coefficients 6) (shifted coefficients 4)) (t : ℚ) k at h
  simp only [atValue_four, atValue_shifted] at h
  simpa only [candidate, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc,
    show (3 : ℚ)+4=7 by norm_num, show (1 : ℚ)+4=5 by norm_num,
    show (2 : ℚ)+4=6 by norm_num] using h

end OEIS.A394659.Full.PolyCheck

/- Part: the full claim -/
namespace OEIS.A394659.Full

open Recurrence Switch PolyCheck

theorem bases (j : ℕ) (hj : j < 3) : Agree (boards j) (candidate j) := by
  intro k hk
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hk' : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases hj' with rfl | rfl | rfl
  · have base := congrArg (fun x : ℕ => (x : ℚ)) (Base4.checked_family ⟨k, by omega⟩)
    apply base.trans
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Base4.values, candidate, atValue, coefficients, evaluate]
  · have base := congrArg (fun x : ℕ => (x : ℚ)) (Base5.checked_family ⟨k, by omega⟩)
    apply base.trans
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Base5.values, candidate, atValue, coefficients, evaluate]
  · have base := congrArg (fun x : ℕ => (x : ℚ)) (Base6.checked_family ⟨k, by omega⟩)
    apply base.trans
    rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Base6.values, candidate, atValue, coefficients, evaluate]

theorem modelClaim : OEIS.A394659.Full.Claim := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t+4 := ⟨n-4, by omega⟩
  have h := determined_by_three boards_evolve candidate_evolves boards_unit bases t 7 (by decide)
  have hc : (count (t+4) : ℚ) = atValue coefficients ((t+4 : ℕ) : ℚ) 7 := by
    simpa only [boards, actual, family_count, candidate, Nat.cast_add, Nat.cast_ofNat] using h
  have hq : 645120 * (count (t+4) : ℚ) = ((numerator ((t+4 : ℕ) : ℤ)) : ℚ) :=
    (congrArg (fun x : ℚ => 645120*x) hc).trans (candidate_seven (t+4))
  exact_mod_cast hq

end OEIS.A394659.Full

namespace OEIS.A394659.Full

theorem site_claim_iff :
    (type_of% @OMA.S_oeis_a394659.main) ↔ Claim := Iff.rfl

end OEIS.A394659.Full

theorem OMA.solution : type_of% @OMA.S_oeis_a394659.main :=
  OEIS.A394659.Full.site_claim_iff.mpr OEIS.A394659.Full.modelClaim
