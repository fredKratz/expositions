import OMAStatements.S_arxiv_2203_14815
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.Floor.Ring

/-
Independent finite rational counterexample to the j-Santaló conjecture, n=2,j=3,k=4.
The polar construction in Kalantzopoulos–Saroglou, §3, inspired the search;
all search code, rational data, certificates, and Lean arguments were written here.
The proof uses inscribed disjoint rectangles and an outer strip cover of the lp3 ball.
Every finite certificate is reduced by Lean's kernel through decide.
-/
open Set MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace JSantalo
abbrev E := Fin 2 → ℝ
def cross (u v : E) : ℝ := u 0 * v 1 - u 1 * v 0

lemma triangle_mem {K : Set E} (hc : Convex ℝ K) (hzero : (0 : E) ∈ K)
    {u v x : E} (hu : u ∈ K) (hv : v ∈ K)
    (hd : 0 < cross u v) (ha : 0 ≤ cross x v) (hb : 0 ≤ cross u x)
    (hs : cross x v + cross u x ≤ cross u v) : x ∈ K := by
  let a := cross x v / cross u v
  let b := cross u x / cross u v
  have ha0 : 0 ≤ a := div_nonneg ha hd.le
  have hb0 : 0 ≤ b := div_nonneg hb hd.le
  have hab : a + b ≤ 1 := by
    dsimp [a, b]
    rw [← add_div, div_le_one hd]
    exact hs
  have hm := hc.sum_mem (t := Finset.univ) (w := ![1-a-b,a,b])
    (z := ![0,u,v])
    (by
      intro i _
      fin_cases i
      · change 0 ≤ 1-a-b
        linarith
      · exact ha0
      · exact hb0)
    (by simp [Fin.sum_univ_succ])
    (by
      intro i _
      fin_cases i
      · exact hzero
      · exact hu
      · exact hv)
  have hcr : (cross x v) • u + (cross u x) • v = (cross u v) • x := by
    ext i
    fin_cases i
    · change (x 0*v 1-x 1*v 0)*u 0+(u 0*x 1-u 1*x 0)*v 0 =
        (u 0*v 1-u 1*v 0)*x 0
      ring
    · change (x 0*v 1-x 1*v 0)*u 1+(u 0*x 1-u 1*x 0)*v 1 =
        (u 0*v 1-u 1*v 0)*x 1
      ring
  have hvec : a • u+b • v = x := by
    calc
      a • u+b • v = (cross u v)⁻¹ • ((cross x v) • u+(cross u x) • v) := by
        simp only [a,b,smul_add,smul_smul,div_eq_mul_inv]
        rw [mul_comm (cross x v),mul_comm (cross u x)]
      _ = (cross u v)⁻¹ • ((cross u v) • x) := by rw [hcr]
      _ = x := by rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hd),one_smul]
  have he : (∑ i : Fin 3, (![1-a-b,a,b] i) • (![0,u,v] i)) = x := by
    simpa [Fin.sum_univ_succ] using hvec
  rwa [he] at hm

lemma rectangle_subset {K : Set E} (hc : Convex ℝ K)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h00 : ![a,c] ∈ K) (h01 : ![a,d] ∈ K)
    (h10 : ![b,c] ∈ K) (h11 : ![b,d] ∈ K) :
    Icc (![a,c] : E) ![b,d] ⊆ K := by
  intro x hx
  have hx0 : a ≤ x 0 ∧ x 0 ≤ b := ⟨hx.1 0, hx.2 0⟩
  have hx1 : c ≤ x 1 ∧ x 1 ≤ d := ⟨hx.1 1, hx.2 1⟩
  let t := (x 1-c)/(d-c)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx1.1) (sub_pos.mpr hcd).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hcd)).mpr (by linarith)
  have he (z : ℝ) : (1-t) • (![z,c] : E) + t • ![z,d] = ![z,x 1] := by
    ext i
    fin_cases i <;> simp [t, Pi.smul_apply, smul_eq_mul] <;> field_simp [ne_of_gt (sub_pos.mpr hcd)] <;> ring
  have h0 : (![a,x 1] : E) ∈ K := by
    rw [← he a]
    exact hc h00 h01 (by linarith) ht0 (by ring)
  have h1 : (![b,x 1] : E) ∈ K := by
    rw [← he b]
    exact hc h10 h11 (by linarith) ht0 (by ring)
  let s := (x 0-a)/(b-a)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx0.1) (sub_pos.mpr hab).le
  have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (by linarith)
  have he' : (1-s) • (![a,x 1] : E) + s • ![b,x 1] = x := by
    ext i
    fin_cases i <;> simp [s, Pi.smul_apply, smul_eq_mul] <;> field_simp [ne_of_gt (sub_pos.mpr hab)] <;> ring
  rw [← he']
  exact hc h0 h1 (by linarith) hs0 (by ring)

def openBox (a b : E) : Set E := Set.pi univ (fun i => Ioo (a i) (b i))

lemma openBox_subset_Icc (a b : E) : openBox a b ⊆ Icc a b := by
  intro x hx
  constructor <;> intro i
  · exact (hx i (mem_univ i)).1.le
  · exact (hx i (mem_univ i)).2.le

lemma isOpen_openBox (a b : E) : IsOpen (openBox a b) := by
  exact isOpen_set_pi (finite_univ) (fun _ _ => isOpen_Ioo)

lemma volume_openBox (a b : E) :
    volume (openBox a b) = ENNReal.ofReal (b 0-a 0) * ENNReal.ofReal (b 1-a 1) := by
  rw [openBox, Real.volume_pi_Ioo]
  simp [Fin.prod_univ_succ]

lemma interior_nonempty_of_rectangle {K : Set E} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hK : Icc (![a,c] : E) ![b,d] ⊆ K) :
    (interior K).Nonempty := by
  have hO := (isOpen_openBox (![a,c] : E) ![b,d]).subset_interior_iff.mpr
    ((openBox_subset_Icc _ _).trans hK)
  refine ⟨![(a+b)/2,(c+d)/2], hO ?_⟩
  intro i _
  fin_cases i
  · change a < (a+b)/2 ∧ (a+b)/2 < b
    constructor <;> linarith
  · change c < (c+d)/2 ∧ (c+d)/2 < d
    constructor <;> linarith

lemma hull_neg {ι : Type*} (v : ι → E)
    (hs : ∀ i, ∃ j, v j = -v i) :
    ∀ x ∈ convexHull ℝ (range v), -x ∈ convexHull ℝ (range v) := by
  let K := convexHull ℝ (range v)
  have hc : Convex ℝ K := convex_convexHull _ _
  have hpre : Convex ℝ (Neg.neg ⁻¹' K) := by
    intro x hx y hy a b ha hb hab
    change -(a • x+b • y) ∈ K
    simpa only [neg_add_rev, smul_neg, add_comm] using hc hx hy ha hb hab
  have hsub : range v ⊆ Neg.neg ⁻¹' K := by
    rintro _ ⟨i,rfl⟩
    rcases hs i with ⟨j,hj⟩
    exact subset_convexHull ℝ _ ⟨j,hj⟩
  exact convexHull_min hsub hpre

lemma hull_zero {ι : Type*} [Nonempty ι] (v : ι → E)
    (hs : ∀ i, ∃ j, v j = -v i) : (0 : E) ∈ convexHull ℝ (range v) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi : v i ∈ convexHull ℝ (range v) := subset_convexHull ℝ _ ⟨i,rfl⟩
  have hni := hull_neg v hs (v i) hi
  have h := (convex_convexHull ℝ (range v)) hi hni
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ)+1/2=1 by norm_num)
  convert h using 1
  ext i
  simp [Pi.smul_apply, smul_eq_mul]


def cubic4 (a b c d : ℝ) : ℝ := a*b*c+a*b*d+a*c*d+b*c*d
def pairing (a b c d : E) : ℝ :=
  cubic4 (a 0) (b 0) (c 0) (d 0) + cubic4 (a 1) (b 1) (c 1) (d 1)

lemma affine_bound_hull (A B C M : ℝ) {s : Set E}
    (hs : ∀ x ∈ s, A*x 0+B*x 1+C ≤ M) :
    ∀ x ∈ convexHull ℝ s, A*x 0+B*x 1+C ≤ M := by
  refine convexHull_min hs ?_
  intro x hx y hy a b ha hb hab
  change A*(a*x 0+b*y 0)+B*(a*x 1+b*y 1)+C ≤ M
  calc
    _ = a*(A*x 0+B*x 1+C)+b*(A*y 0+B*y 1+C)+C*(1-(a+b)) := by ring
    _ ≤ a*M+b*M+C*(1-(a+b)) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)) (le_refl _)
    _ = (a+b)*M+C*(1-(a+b)) := by ring
    _ = M := by rw [hab]; ring

lemma pairing_bound_hull_first {s : Set E} {b c d : E} {M : ℝ}
    (hs : ∀ a ∈ s, pairing a b c d ≤ M) :
    ∀ a ∈ convexHull ℝ s, pairing a b c d ≤ M := by
  have he (a : E) : pairing a b c d =
      (b 0*c 0+b 0*d 0+c 0*d 0)*a 0 +
      (b 1*c 1+b 1*d 1+c 1*d 1)*a 1 +
      (b 0*c 0*d 0+b 1*c 1*d 1) := by
    simp only [pairing, cubic4]
    ring
  simp only [he] at hs ⊢
  exact affine_bound_hull _ _ _ _ hs

lemma pairing_swap_first_second (a b c d : E) : pairing a b c d = pairing b a c d := by
  simp only [pairing, cubic4]
  ring
lemma pairing_swap_first_third (a b c d : E) : pairing a b c d = pairing c b a d := by
  simp only [pairing, cubic4]
  ring
lemma pairing_swap_first_fourth (a b c d : E) : pairing a b c d = pairing d b c a := by
  simp only [pairing, cubic4]
  ring

lemma pairing_bound_hulls {s t u v : Set E} {M : ℝ}
    (h : ∀ a ∈ s, ∀ b ∈ t, ∀ c ∈ u, ∀ d ∈ v, pairing a b c d ≤ M) :
    ∀ a ∈ convexHull ℝ s, ∀ b ∈ convexHull ℝ t,
    ∀ c ∈ convexHull ℝ u, ∀ d ∈ convexHull ℝ v, pairing a b c d ≤ M := by
  intro a ha b hb c hc d hd
  apply pairing_bound_hull_first (s := s) (b := b) (c := c) (d := d) ?_ a ha
  intro a ha
  rw [pairing_swap_first_second]
  apply pairing_bound_hull_first (s := t) (b := a) (c := c) (d := d) ?_ b hb
  intro b hb
  rw [pairing_swap_first_third]
  apply pairing_bound_hull_first (s := u) (b := a) (c := b) (d := d) ?_ c hc
  intro c hc
  rw [pairing_swap_first_fourth]
  apply pairing_bound_hull_first (s := v) (b := a) (c := b) (d := c) ?_ d hd
  intro d hd
  have he : pairing d a b c = pairing a b c d := by
    simp only [pairing, cubic4]
    ring
  rw [he]
  exact h a ha b hb c hc d hd

def rectLo {N : ℕ} (l : Fin N → ℤ) (r : Fin N) : E :=
  ![((r.val : ℝ)-140)/128,(l r : ℝ)/128]
def rectHi {N : ℕ} (h : Fin N → ℤ) (r : Fin N) : E :=
  ![((r.val : ℝ)-139)/128,(h r : ℝ)/128]
def rect {N : ℕ} (l h : Fin N → ℤ) (r : Fin N) : Set E :=
  openBox (rectLo l r) (rectHi h r)

lemma rect_measurable {N : ℕ} (l h : Fin N → ℤ) (r : Fin N) :
    MeasurableSet (rect l h r) := by
  exact (isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)).measurableSet

lemma rect_disjoint {N : ℕ} (l h : Fin N → ℤ) {i j : Fin N} (hne : i ≠ j) :
    Disjoint (rect l h i) (rect l h j) := by
  apply disjoint_left.mpr
  intro x hx hy
  have hix := hx 0 (mem_univ 0)
  have hjx := hy 0 (mem_univ 0)
  change ((i.val:ℝ)-140)/128 < x 0 ∧ x 0 < ((i.val:ℝ)-139)/128 at hix
  change ((j.val:ℝ)-140)/128 < x 0 ∧ x 0 < ((j.val:ℝ)-139)/128 at hjx
  have hv : i.val ≠ j.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hv with hij | hji
  · have hh : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by
      have hh' : i.val+1 ≤ j.val := hij
      exact_mod_cast hh'
    linarith
  · have hh : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by
      have hh' : j.val+1 ≤ i.val := hji
      exact_mod_cast hh'
    linarith

lemma rect_volume {N : ℕ} (l h : Fin N → ℤ) (r : Fin N) :
    volume (rect l h r) = ENNReal.ofReal (((h r-l r : ℤ):ℝ)/16384) := by
  rw [rect, openBox, Real.volume_pi_Ioo]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Finset.prod_empty, mul_one,
    rectLo, rectHi, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ ((r.val:ℝ)-139)/128 - ((r.val:ℝ)-140)/128)]
  congr 1
  push_cast
  ring

lemma rectangles_lower_bound {N : ℕ} (l h : Fin N → ℤ) (A : ℤ)
    (horder : ∀ r, l r ≤ h r) (hsum : ∑ r, (h r-l r) = A)
    {K : Set E} (hsub : ∀ r, rect l h r ⊆ K) :
    ENNReal.ofReal ((A:ℝ)/16384) ≤ volume K := by
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) (rect l h) := by
    intro i _ j _ hij
    exact rect_disjoint l h hij
  have hu := measure_biUnion_finset (μ := volume) hd (fun r _ => rect_measurable l h r)
  have hcast : (∑ r : Fin N, ((h r-l r : ℤ):ℝ)) = (A:ℝ) := by exact_mod_cast hsum
  have he : (∑ r : Fin N, volume (rect l h r)) = ENNReal.ofReal ((A:ℝ)/16384) := by
    simp only [rect_volume]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ =>
      div_nonneg (by exact_mod_cast sub_nonneg.mpr (horder r)) (by norm_num))]
    congr 1
    rw [← Finset.sum_div, hcast]
  calc
    ENNReal.ofReal ((A:ℝ)/16384) = ∑ r : Fin N, volume (rect l h r) := he.symm
    _ = volume (⋃ r ∈ (Finset.univ : Finset (Fin N)), rect l h r) := by
      exact hu.symm
    _ ≤ volume K := measure_mono (by
      intro x hx
      rcases mem_iUnion.mp hx with ⟨r,hx⟩
      rcases mem_iUnion.mp hx with ⟨_,hx⟩
      exact hsub r hx)


def heightsData : Array ℕ := #[256000,256000,256000,256000,256000,256000,255999,255999,255998,255997,255995,255994,255992,255989,255987,255983,255980,255976,255971,255966,255960,255953,255946,255939,255930,255921,255911,255900,255889,255876,255863,255849,255834,255818,255800,255782,255763,255743,255721,255698,255675,255649,255623,255595,255566,255536,255504,255471,255437,255401,255363,255324,255283,255241,255197,255151,255104,255055,255004,254952,254897,254841,254783,254722,254660,254596,254530,254462,254391,254319,254244,254167,254088,254006,253923,253836,253748,253657,253564,253468,253369,253268,253165,253059,252950,252838,252724,252606,252486,252363,252238,252109,251977,251842,251704,251563,251419,251272,251121,250967,250810,250649,250485,250317,250146,249972,249793,249611,249426,249236,249043,248846,248645,248440,248232,248019,247802,247580,247355,247125,246891,246653,246410,246162,245910,245654,245393,245127,244856,244580,244299,244014,243723,243427,243126,242819,242508,242190,241868,241539,241205,240865,240520,240168,239811,239447,239077,238701,238319,237930,237534,237132,236723,236308,235885,235455,235018,234574,234122,233663,233196,232721,232239,231748,231249,230742,230227,229702,229169,228628,228077,227516,226947,226367,225778,225180,224570,223951,223321,222680,222029,221366,220691,220006,219308,218598,217875,217140,216392,215630,214855,214066,213263,212445,211612,210764,209900,209020,208123,207209,206278,205329,204361,203375,202369,201342,200295,199226,198136,197022,195885,194723,193536,192323,191083,189814,188516,187188,185828,184435,183008,181544,180043,178503,176921,175296,173626,171907,170137,168314,166434,164493,162488,160415,158267,156041,153729,151325,148820,146206,143472,140605,137591,134411,131046,127468,123645,119536,115085,110220,104837,98785,91824,83537,73071,58073]
def height (r : Fin 256) : ℕ := heightsData[r.val]!
set_option maxRecDepth 100000 in
lemma heights_cube : ∀ r : Fin 256,
    256^3*1000^3 ≤ r.val^3*1000^3+(height r)^3 := by decide
set_option maxRecDepth 100000 in
lemma heights_sum : (∑ r : Fin 256, height r) = 58001220 := by decide

def outerBox (positive : Bool) (r : Fin 256) : Set E :=
  if positive then
    Icc (![(r.val:ℝ)/256,-(height r:ℝ)/256000] : E)
      ![((r.val:ℝ)+1)/256,(height r:ℝ)/256000]
  else
    Icc (![-((r.val:ℝ)+1)/256,-(height r:ℝ)/256000] : E)
      ![-(r.val:ℝ)/256,(height r:ℝ)/256000]

def ball3 : Set E := {x | |x 0|^3+|x 1|^3 ≤ 1}

lemma grid_bracket {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ r : Fin 256, (r.val:ℝ)/256 ≤ z ∧ z ≤ ((r.val:ℝ)+1)/256 := by
  by_cases he : z = 1
  · subst z
    exact ⟨⟨255,by decide⟩,by norm_num,by norm_num⟩
  have hzlt : z < 1 := lt_of_le_of_ne hz1 he
  let m := ⌊256*z⌋₊
  have hm : m < 256 := (Nat.floor_lt (by positivity)).mpr (by norm_num <;> linarith)
  refine ⟨⟨m,hm⟩,?_,?_⟩
  · have hh := Nat.floor_le (show 0 ≤ 256*z by positivity)
    change (⌊256*z⌋₊:ℝ)/256 ≤ z
    linarith
  · have hh := Nat.lt_floor_add_one (256*z)
    change z ≤ ((⌊256*z⌋₊:ℝ)+1)/256
    linarith

set_option maxRecDepth 100000 in
lemma outer_height (r : Fin 256) {x : E} (hx : x ∈ ball3)
    (hr : (r.val:ℝ)/256 ≤ |x 0|) : |x 1| ≤ (height r:ℝ)/256000 := by
  have hcube := heights_cube r
  have hc : (16777216000000000:ℝ) ≤ (r.val:ℝ)^3*1000000000+(height r:ℝ)^3 := by
    exact_mod_cast hcube
  have hcap : (1:ℝ) ≤ ((r.val:ℝ)/256)^3+((height r:ℝ)/256000)^3 := by
    norm_num [div_pow]
    nlinarith only [hc]
  have hp : ((r.val:ℝ)/256)^3 ≤ |x 0|^3 :=
    (Odd.strictMono_pow (by decide : Odd 3)).monotone hr
  apply (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp
  change |x 0|^3+|x 1|^3 ≤ 1 at hx
  linarith

lemma ball_cover : ball3 ⊆ (⋃ r : Fin 256, outerBox true r) ∪
    (⋃ r : Fin 256, outerBox false r) := by
  intro x hx
  have hp : |x 0|^3 ≤ (1:ℝ)^3 := by
    have hh : 0 ≤ |x 1|^3 := pow_nonneg (abs_nonneg _) _
    change |x 0|^3+|x 1|^3 ≤ 1 at hx
    norm_num
    linarith
  have h1 : |x 0| ≤ 1 := (Odd.strictMono_pow (by decide : Odd 3)).le_iff_le.mp hp
  obtain ⟨r,hr0,hr1⟩ := grid_bracket (abs_nonneg (x 0)) h1
  have hh := outer_height r hx hr0
  have hy0 := neg_le_of_abs_le hh
  have hy1 := le_of_abs_le hh
  by_cases hsign : 0 ≤ x 0
  · left
    apply mem_iUnion.mpr ⟨r,?_⟩
    simp only [outerBox, ↓reduceIte, mem_Icc]
    constructor <;> intro i
    · fin_cases i
      · change (r.val:ℝ)/256 ≤ x 0
        simpa only [abs_of_nonneg hsign] using hr0
      · change -(height r:ℝ)/256000 ≤ x 1
        simpa only [neg_div] using hy0
    · fin_cases i
      · change x 0 ≤ ((r.val:ℝ)+1)/256
        simpa only [abs_of_nonneg hsign] using hr1
      · change x 1 ≤ (height r:ℝ)/256000
        exact hy1
  · right
    apply mem_iUnion.mpr ⟨r,?_⟩
    have hs : x 0 ≤ 0 := le_of_not_ge hsign
    rw [abs_of_nonpos hs] at hr0 hr1
    simp only [outerBox, Bool.false_eq_true, ↓reduceIte, mem_Icc]
    constructor <;> intro i
    · fin_cases i
      · change -((r.val:ℝ)+1)/256 ≤ x 0
        linarith
      · change -(height r:ℝ)/256000 ≤ x 1
        simpa only [neg_div] using hy0
    · fin_cases i
      · change x 0 ≤ -(r.val:ℝ)/256
        linarith
      · change x 1 ≤ (height r:ℝ)/256000
        exact hy1

lemma outer_volume (b : Bool) (r : Fin 256) :
    volume (outerBox b r) = ENNReal.ofReal ((height r:ℝ)/32768000) := by
  cases b <;> simp only [outerBox, Bool.false_eq_true, ↓reduceIte]
  all_goals
    rw [Real.volume_Icc_pi]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Finset.prod_empty, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
    rw [← ENNReal.ofReal_mul (by linarith : (0:ℝ) ≤ _)]
    congr 1
    ring

lemma outer_sum (b : Bool) :
    (∑ r : Fin 256, volume (outerBox b r)) =
      ENNReal.ofReal (58001220/32768000:ℝ) := by
  simp only [outer_volume]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => by positivity)]
  congr 1
  rw [← Finset.sum_div]
  have hh : (∑ r : Fin 256, (height r:ℝ)) = 58001220 := by exact_mod_cast heights_sum
  rw [hh]

lemma ball3_volume_upper : volume ball3 ≤ ENNReal.ofReal (71/20:ℝ) := by
  calc
    volume ball3 ≤ volume ((⋃ r : Fin 256, outerBox true r) ∪
      (⋃ r : Fin 256, outerBox false r)) := measure_mono ball_cover
    _ ≤ volume (⋃ r : Fin 256, outerBox true r) + volume (⋃ r : Fin 256, outerBox false r) := measure_union_le _ _
    _ ≤ (∑ r : Fin 256, volume (outerBox true r)) + (∑ r : Fin 256, volume (outerBox false r)) :=
      add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)
    _ = ENNReal.ofReal (116002440/32768000:ℝ) := by
      rw [outer_sum, outer_sum, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      congr 1
      norm_num
    _ ≤ ENNReal.ofReal (71/20:ℝ) := ENNReal.ofReal_le_ofReal (by norm_num)



def verticesInt : Fin 4 → Fin 16 → ℤ × ℤ := ![![(-104648596,0),(-93461953,-65230425),(-80615808,-80615808),(-65230425,-93461953),(-309907,-104598611),(98990294,-98990294),(104648596,0),(93461953,65230425),(80615808,80615808),(65230425,93461953),(309907,104598611),(-98990294,98990294),(-98990294,98990294),(-98990294,98990294),(-98990294,98990294),(-98990294,98990294)],![(-97710678,-40467856),(-88683387,-67499744),(-67499744,-88683387),(-40467856,-97710678),(309907,-99970000),(40787760,-97690684),(90012988,-90012988),(97690684,-40787760),(97710678,40467856),(88683387,67499744),(67499744,88683387),(40467856,97710678),(-309907,99970000),(-40787760,97690684),(-90012988,90012988),(-97690684,40787760)],![(-97710678,-40467856),(-79346189,-79346189),(-40467856,-97710678),(40467856,-97710678),(86094164,-86094164),(97710678,-40467856),(97710678,40467856),(79346189,79346189),(40467856,97710678),(-40467856,97710678),(-86094164,86094164),(-97710678,40467856),(-97710678,40467856),(-97710678,40467856),(-97710678,40467856),(-97710678,40467856)],![(-97710678,-40467856),(-79346189,-79346189),(-40467856,-97710678),(40467856,-97710678),(86094164,-86094164),(97710678,-40467856),(97710678,40467856),(79346189,79346189),(40467856,97710678),(-40467856,97710678),(-86094164,86094164),(-97710678,40467856),(-97710678,40467856),(-97710678,40467856),(-97710678,40467856),(-97710678,40467856)]]
def symmIndex : Fin 4 → Fin 16 → Fin 16 := ![![6,7,8,9,10,11,0,1,2,3,4,5,5,5,5,5],![8,9,10,11,12,13,14,15,0,1,2,3,4,5,6,7],![6,7,8,9,10,11,0,1,2,3,4,5,5,5,5,5],![6,7,8,9,10,11,0,1,2,3,4,5,5,5,5,5]]
def rvec (D : ℝ) (a : ℤ × ℤ) : E := ![(a.1:ℝ)/D,(a.2:ℝ)/D]
def vertex (b : Fin 4) (i : Fin 16) : E := rvec 100000000 (verticesInt b i)
def body (b : Fin 4) : Set E := convexHull ℝ (Set.range (vertex b))
def crossInt (a b : ℤ × ℤ) : ℤ := a.1*b.2-a.2*b.1

def intCubic4 (a b c d : ℤ) : ℤ := a*b*(c+d)+(a+b)*c*d
def intPairing (a b c d : Fin 16) : ℤ :=
  intCubic4 (verticesInt 0 a).1 (verticesInt 1 b).1 (verticesInt 2 c).1 (verticesInt 3 d).1 +
  intCubic4 (verticesInt 0 a).2 (verticesInt 1 b).2 (verticesInt 2 c).2 (verticesInt 3 d).2

lemma vertices_int_symmetric : ∀ b : Fin 4, ∀ i : Fin 16,
    verticesInt b (symmIndex b i) = (-(verticesInt b i).1,-(verticesInt b i).2) := by decide


def dotInt (a b : ℤ × ℤ) : ℤ := a.1*b.1+a.2*b.2
def facetVertex (i : Fin 12) : ℤ × ℤ :=
  verticesInt 2 ⟨i.val,Nat.lt_trans i.isLt (by decide : 12 < 16)⟩
def nextFacet (i : Fin 12) : Fin 12 := ⟨(i.val+1)%12,Nat.mod_lt _ (by decide)⟩
def prevFacet (i : Fin 12) : Fin 12 := ⟨(i.val+11)%12,Nat.mod_lt _ (by decide)⟩
def facetNormal (i : Fin 12) : ℤ × ℤ :=
  ((facetVertex (nextFacet i)).2-(facetVertex i).2,
    (facetVertex i).1-(facetVertex (nextFacet i)).1)
def facetHeight (i : Fin 12) : ℤ := dotInt (facetNormal i) (facetVertex i)
lemma facet_bounds : ∀ i : Fin 12, ∀ c : Fin 16,
    dotInt (facetNormal i) (verticesInt 2 c) ≤ facetHeight i := by decide

def coefficient (a b d : Fin 16) : ℤ × ℤ :=
  ((verticesInt 0 a).1*(verticesInt 1 b).1+(verticesInt 0 a).1*(verticesInt 3 d).1+
    (verticesInt 1 b).1*(verticesInt 3 d).1,
   (verticesInt 0 a).2*(verticesInt 1 b).2+(verticesInt 0 a).2*(verticesInt 3 d).2+
    (verticesInt 1 b).2*(verticesInt 3 d).2)
def constantTerm (a b d : Fin 16) : ℤ :=
  (verticesInt 0 a).1*(verticesInt 1 b).1*(verticesInt 3 d).1+
  (verticesInt 0 a).2*(verticesInt 1 b).2*(verticesInt 3 d).2

lemma intPairing_linear (a b c d : Fin 16) : intPairing a b c d =
    dotInt (coefficient a b d) (verticesInt 2 c)+constantTerm a b d := by
  simp only [intPairing,intCubic4,dotInt,coefficient,constantTerm]
  ring

lemma dual_identity (p n m x : ℤ × ℤ) :
    crossInt n m * dotInt p x =
      crossInt p m * dotInt n x+crossInt n p * dotInt m x := by
  simp only [crossInt,dotInt]
  ring

lemma dual_bound {p n m x : ℤ × ℤ} {C T : ℤ}
    (hd : 0 < crossInt n m) (ha : 0 ≤ crossInt p m) (hb : 0 ≤ crossInt n p)
    {hn hm : ℤ} (hx0 : dotInt n x ≤ hn) (hx1 : dotInt m x ≤ hm)
    (hT : crossInt p m*hn+crossInt n p*hm+crossInt n m*C ≤ crossInt n m*T) :
    dotInt p x+C ≤ T := by
  have hmul : crossInt n m*(dotInt p x+C) ≤ crossInt n m*T := by
    calc
      _ = crossInt p m*dotInt n x+crossInt n p*dotInt m x+crossInt n m*C := by
        rw [mul_add,dual_identity]
      _ ≤ crossInt p m*hn+crossInt n p*hm+crossInt n m*C :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx0 ha)
          (mul_le_mul_of_nonneg_left hx1 hb)) (le_refl _)
      _ ≤ _ := hT
  exact (mul_le_mul_iff_of_pos_left hd).mp hmul

def supportData : Fin 16 → Fin 16 → Fin 16 → Fin 12 := ![![![6,6,6,7,10,11,0,1,4,5,5,5,5,5,5,5],![6,6,6,8,10,10,0,1,3,4,5,5,5,5,5,5],![6,6,7,8,10,10,0,1,3,4,4,5,5,5,5,5],![6,7,7,9,10,10,0,1,2,4,4,5,5,5,5,5],![6,7,8,10,10,10,0,1,2,4,4,4,4,4,4,4],![7,8,9,10,10,10,0,1,1,2,3,4,4,4,4,4],![10,10,10,10,10,10,0,1,1,1,1,0,0,0,0,0],![11,10,10,10,10,11,0,0,0,0,0,0,0,0,0,0],![0,0,0,0,0,0,11,10,10,10,10,11,11,11,11,11],![0,1,1,1,1,0,11,10,10,10,10,10,10,10,10,10],![1,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![4,3,2,1,1,0,10,10,10,9,8,7,7,7,7,7],![4,4,4,2,1,0,10,10,10,8,7,6,6,6,6,6],![5,4,4,2,1,0,10,10,9,7,7,6,6,6,6,6],![5,4,4,3,1,0,10,10,8,7,6,6,6,6,6,6],![5,5,5,4,1,0,11,10,7,6,6,6,6,6,6,6]],![![6,6,7,8,10,10,0,1,3,4,5,5,5,5,5,5],![6,7,7,8,10,10,0,1,3,4,4,5,5,5,5,5],![7,7,7,9,10,10,0,1,2,4,4,5,5,5,5,5],![7,7,8,9,10,10,0,1,2,4,4,5,5,5,5,5],![7,8,8,9,10,10,0,1,2,4,4,5,5,5,5,5],![8,8,9,10,10,10,0,1,1,2,3,5,5,5,5,5],![10,10,10,10,10,10,0,1,1,1,1,0,0,0,0,0],![10,10,10,10,10,10,0,1,1,1,1,0,0,0,0,0],![0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,1,0,1,1,1,1,1,1,1,1],![3,3,2,1,1,1,1,1,1,1,3,4,4,4,4,4],![4,4,4,2,1,1,1,1,1,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,1,4,5,4,4,4,4,4],![4,4,4,3,1,1,1,1,4,5,5,5,5,5,5,5],![5,5,5,5,0,0,0,1,4,4,5,5,5,5,5,5]],![![6,7,7,8,10,10,0,1,3,4,4,5,5,5,5,5],![7,7,7,8,10,10,0,1,3,4,4,5,5,5,5,5],![7,7,7,9,10,10,11,1,2,4,4,6,6,6,6,6],![7,7,8,9,10,10,11,1,2,4,4,6,6,6,6,6],![7,8,8,9,10,10,11,1,2,4,4,6,6,6,6,6],![8,9,9,9,10,10,11,1,1,2,3,7,7,7,7,7],![10,10,10,10,10,10,11,1,1,1,1,11,11,11,11,11],![10,10,10,10,10,10,0,1,1,1,1,0,0,0,0,0],![0,0,11,11,11,0,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![3,2,2,1,1,1,1,1,1,2,3,3,3,3,3,3],![4,4,4,2,1,1,1,1,1,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,3,1,1,1,1,3,4,4,4,4,4,4,4],![5,5,6,7,11,0,1,1,3,4,4,5,5,5,5,5]],![![6,7,7,9,10,10,0,1,2,4,4,5,5,5,5,5],![7,7,7,9,10,10,0,1,2,4,4,5,5,5,5,5],![7,7,8,9,10,10,11,1,2,4,4,6,6,6,6,6],![7,8,8,9,9,10,11,1,2,4,4,6,6,6,6,6],![8,8,8,9,9,10,11,1,2,4,4,6,6,6,6,6],![9,9,9,9,9,10,10,1,2,2,2,9,9,9,9,9],![10,10,10,9,9,9,10,1,1,1,1,11,11,11,11,11],![10,10,10,10,9,10,1,1,1,1,1,0,0,0,0,0],![0,11,11,10,11,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,1,2,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![2,2,2,2,1,1,1,1,2,2,2,2,2,2,2,2],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![5,6,6,9,11,0,1,1,2,4,4,4,4,4,4,4]],![![7,7,8,9,10,10,0,1,2,4,4,5,5,5,5,5],![7,8,8,9,10,10,11,1,2,4,4,6,6,6,6,6],![8,8,8,9,9,10,11,1,2,4,4,6,6,6,6,6],![8,8,8,9,9,9,10,1,2,3,4,7,7,7,7,7],![9,9,9,9,9,9,9,2,2,2,2,9,9,9,9,9],![9,9,9,8,8,8,7,4,3,2,1,10,10,10,10,10],![10,10,9,8,8,7,6,4,4,2,1,11,11,11,11,11],![10,10,9,8,7,7,5,4,4,2,1,0,0,0,0,0],![0,11,10,7,6,5,4,4,4,2,1,1,1,1,1,1],![1,1,1,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,2,4,4,4,4,4,3,2,1,1,1,1,1,1],![2,2,2,3,4,4,4,4,3,2,2,2,2,2,2,2],![3,3,3,2,2,2,2,2,2,3,3,3,3,3,3,3],![4,4,3,2,2,2,2,2,2,3,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![5,6,7,10,11,0,1,1,2,4,4,4,4,4,4,4]],![![10,10,10,10,10,10,0,1,1,1,1,0,0,0,0,0],![10,10,10,10,10,10,0,1,1,1,1,0,0,0,0,0],![10,10,10,9,9,9,10,1,1,1,1,11,11,11,11,11],![10,10,9,9,8,8,7,3,2,1,1,11,11,11,11,11],![10,10,9,8,8,7,6,4,4,2,1,11,11,11,11,11],![10,10,9,8,7,7,6,4,4,2,1,11,11,11,11,11],![10,9,8,7,7,7,6,5,4,3,1,11,11,11,11,11],![10,10,8,7,7,6,5,4,4,3,1,0,0,0,0,0],![0,11,7,6,6,5,5,4,4,3,1,1,1,1,1,1],![1,1,4,5,5,5,4,4,4,3,1,1,1,1,1,1],![1,1,2,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,2,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,2,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,1,2,3,3,3,3,2,1,1,1,1,1,1,1],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![0,11,11,11,11,0,1,1,1,1,1,1,1,1,1,1]],![![11,10,10,10,10,11,0,0,0,0,0,0,0,0,0,0],![11,10,10,10,10,10,0,1,1,1,1,0,0,0,0,0],![10,10,10,10,10,10,1,1,1,1,1,0,0,0,0,0],![10,10,10,9,8,7,4,3,2,1,1,0,0,0,0,0],![10,10,10,8,7,6,4,4,4,2,1,0,0,0,0,0],![10,10,9,7,7,6,5,4,4,2,1,0,0,0,0,0],![10,10,8,7,6,6,5,4,4,3,1,0,0,0,0,0],![11,10,7,6,6,6,5,5,5,4,1,0,0,0,0,0],![0,1,4,5,5,5,6,6,6,7,10,11,11,11,11,11],![0,1,3,4,5,5,6,6,6,8,10,10,10,10,10,10],![0,1,3,4,4,5,6,6,7,8,10,10,10,10,10,10],![0,1,2,4,4,5,6,7,7,9,10,10,10,10,10,10],![0,1,2,4,4,4,6,7,8,10,10,10,10,10,10,10],![0,1,1,2,3,4,7,8,9,10,10,10,10,10,10,10],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![0,0,0,0,0,0,11,10,10,10,10,11,11,11,11,11]],![![0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,3,4,3,3,2,1,1,1,1,1,1,1],![1,1,1,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,1,4,5,4,4,4,4,2,1,1,1,1,1,1],![1,1,4,5,5,5,4,4,4,3,1,1,1,1,1,1],![0,1,4,4,5,5,5,5,5,5,0,0,0,0,0,0],![0,1,3,4,5,5,6,6,7,8,10,10,10,10,10,10],![0,1,3,4,4,5,6,7,7,8,10,10,10,10,10,10],![0,1,2,4,4,5,7,7,7,9,10,10,10,10,10,10],![0,1,2,4,4,5,7,7,8,9,10,10,10,10,10,10],![0,1,2,4,4,5,7,8,8,9,10,10,10,10,10,10],![0,1,1,2,3,5,8,8,9,10,10,10,10,10,10,10],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10]],![![1,1,1,1,1,1,0,0,11,11,11,0,0,0,0,0],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,2,3,3,3,2,2,1,1,1,1,1,1,1],![1,1,1,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,2,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,3,4,4,4,4,4,4,3,1,1,1,1,1,1],![1,1,3,4,4,5,5,5,6,7,11,0,0,0,0,0],![0,1,3,4,4,5,6,7,7,8,10,10,10,10,10,10],![0,1,3,4,4,5,7,7,7,8,10,10,10,10,10,10],![11,1,2,4,4,6,7,7,7,9,10,10,10,10,10,10],![11,1,2,4,4,6,7,7,8,9,10,10,10,10,10,10],![11,1,2,4,4,6,7,8,8,9,10,10,10,10,10,10],![11,1,1,2,3,7,8,9,9,9,10,10,10,10,10,10],![11,1,1,1,1,11,10,10,10,10,10,10,10,10,10,10],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10]],![![1,1,1,1,1,1,0,11,11,10,11,1,1,1,1,1],![1,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,2,2,2,2,2,2,2,2,1,1,1,1,1,1],![1,1,2,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,2,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,2,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,2,4,4,4,5,6,6,9,11,0,0,0,0,0],![0,1,2,4,4,5,6,7,7,9,10,10,10,10,10,10],![0,1,2,4,4,5,7,7,7,9,10,10,10,10,10,10],![11,1,2,4,4,6,7,7,8,9,10,10,10,10,10,10],![11,1,2,4,4,6,7,8,8,9,9,10,10,10,10,10],![11,1,2,4,4,6,8,8,8,9,9,10,10,10,10,10],![10,1,2,2,2,9,9,9,9,9,9,10,10,10,10,10],![10,1,1,1,1,11,10,10,10,9,9,9,9,9,9,9],![1,1,1,1,1,0,10,10,10,10,9,10,10,10,10,10]],![![4,4,4,2,1,1,0,11,10,7,6,5,5,5,5,5],![4,4,4,2,1,1,1,1,1,4,4,4,4,4,4,4],![4,4,3,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,3,2,2,2,2,2,2,3,4,4,4,4,4,4],![2,2,2,3,3,3,3,3,3,2,2,2,2,2,2,2],![2,2,2,3,4,4,4,4,3,2,2,2,2,2,2,2],![1,1,2,4,4,4,4,4,4,2,1,1,1,1,1,1],![1,1,2,4,4,4,5,6,7,10,11,0,0,0,0,0],![0,1,2,4,4,5,7,7,8,9,10,10,10,10,10,10],![11,1,2,4,4,6,7,8,8,9,10,10,10,10,10,10],![11,1,2,4,4,6,8,8,8,9,9,10,10,10,10,10],![10,1,2,3,4,7,8,8,8,9,9,9,9,9,9,9],![9,2,2,2,2,9,9,9,9,9,9,9,9,9,9,9],![7,4,3,2,1,10,9,9,9,8,8,8,8,8,8,8],![6,4,4,2,1,11,10,10,9,8,8,7,7,7,7,7],![5,4,4,2,1,0,10,10,9,8,7,7,7,7,7,7]],![![5,4,4,3,1,1,0,11,7,6,6,5,5,5,5,5],![4,4,4,3,1,1,1,1,4,5,5,5,5,5,5,5],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![3,3,2,1,1,1,1,1,1,2,3,3,3,3,3,3],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,0,11,11,11,11,0,0,0,0,0],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![10,1,1,1,1,11,10,10,10,9,9,9,9,9,9,9],![7,3,2,1,1,11,10,10,9,9,8,8,8,8,8,8],![6,4,4,2,1,11,10,10,9,8,8,7,7,7,7,7],![6,4,4,2,1,11,10,10,9,8,7,7,7,7,7,7],![6,5,4,3,1,11,10,9,8,7,7,7,7,7,7,7],![5,4,4,3,1,0,10,10,8,7,7,6,6,6,6,6]],![![5,4,4,3,1,1,0,11,7,6,6,5,5,5,5,5],![4,4,4,3,1,1,1,1,4,5,5,5,5,5,5,5],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![3,3,2,1,1,1,1,1,1,2,3,3,3,3,3,3],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,0,11,11,11,11,0,0,0,0,0],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![10,1,1,1,1,11,10,10,10,9,9,9,9,9,9,9],![7,3,2,1,1,11,10,10,9,9,8,8,8,8,8,8],![6,4,4,2,1,11,10,10,9,8,8,7,7,7,7,7],![6,4,4,2,1,11,10,10,9,8,7,7,7,7,7,7],![6,5,4,3,1,11,10,9,8,7,7,7,7,7,7,7],![5,4,4,3,1,0,10,10,8,7,7,6,6,6,6,6]],![![5,4,4,3,1,1,0,11,7,6,6,5,5,5,5,5],![4,4,4,3,1,1,1,1,4,5,5,5,5,5,5,5],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![3,3,2,1,1,1,1,1,1,2,3,3,3,3,3,3],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,0,11,11,11,11,0,0,0,0,0],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![10,1,1,1,1,11,10,10,10,9,9,9,9,9,9,9],![7,3,2,1,1,11,10,10,9,9,8,8,8,8,8,8],![6,4,4,2,1,11,10,10,9,8,8,7,7,7,7,7],![6,4,4,2,1,11,10,10,9,8,7,7,7,7,7,7],![6,5,4,3,1,11,10,9,8,7,7,7,7,7,7,7],![5,4,4,3,1,0,10,10,8,7,7,6,6,6,6,6]],![![5,4,4,3,1,1,0,11,7,6,6,5,5,5,5,5],![4,4,4,3,1,1,1,1,4,5,5,5,5,5,5,5],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![3,3,2,1,1,1,1,1,1,2,3,3,3,3,3,3],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,0,11,11,11,11,0,0,0,0,0],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![10,1,1,1,1,11,10,10,10,9,9,9,9,9,9,9],![7,3,2,1,1,11,10,10,9,9,8,8,8,8,8,8],![6,4,4,2,1,11,10,10,9,8,8,7,7,7,7,7],![6,4,4,2,1,11,10,10,9,8,7,7,7,7,7,7],![6,5,4,3,1,11,10,9,8,7,7,7,7,7,7,7],![5,4,4,3,1,0,10,10,8,7,7,6,6,6,6,6]],![![5,4,4,3,1,1,0,11,7,6,6,5,5,5,5,5],![4,4,4,3,1,1,1,1,4,5,5,5,5,5,5,5],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![4,4,4,2,1,1,1,1,2,4,4,4,4,4,4,4],![3,3,2,1,1,1,1,1,1,2,3,3,3,3,3,3],![1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],![1,1,1,1,1,1,0,11,11,11,11,0,0,0,0,0],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![0,1,1,1,1,0,10,10,10,10,10,10,10,10,10,10],![10,1,1,1,1,11,10,10,10,9,9,9,9,9,9,9],![7,3,2,1,1,11,10,10,9,9,8,8,8,8,8,8],![6,4,4,2,1,11,10,10,9,8,8,7,7,7,7,7],![6,4,4,2,1,11,10,10,9,8,7,7,7,7,7,7],![6,5,4,3,1,11,10,9,8,7,7,7,7,7,7,7],![5,4,4,3,1,0,10,10,8,7,7,6,6,6,6,6]]]
def supportIndex (a b d : Fin 16) : Fin 12 := supportData a b d
def normal0 (a b d : Fin 16) : ℤ × ℤ := facetNormal (prevFacet (supportIndex a b d))
def normal1 (a b d : Fin 16) : ℤ × ℤ := facetNormal (supportIndex a b d)
def height0 (a b d : Fin 16) : ℤ := facetHeight (prevFacet (supportIndex a b d))
def height1 (a b d : Fin 16) : ℤ := facetHeight (supportIndex a b d)
def dualCheck (a b d : Fin 16) : Prop :=
  0 < crossInt (normal0 a b d) (normal1 a b d) ∧
  0 ≤ crossInt (coefficient a b d) (normal1 a b d) ∧
  0 ≤ crossInt (normal0 a b d) (coefficient a b d) ∧
  crossInt (coefficient a b d) (normal1 a b d)*height0 a b d+
    crossInt (normal0 a b d) (coefficient a b d)*height1 a b d+
    crossInt (normal0 a b d) (normal1 a b d)*constantTerm a b d ≤
    crossInt (normal0 a b d) (normal1 a b d)*(4*100000000^3)
instance (a b d : Fin 16) : Decidable (dualCheck a b d) := by
  unfold dualCheck
  infer_instance
lemma dual_checked : ∀ a b d : Fin 16, dualCheck a b d := by
  decide +kernel

lemma vertices_int_polarity (a b c d : Fin 16) : intPairing a b c d ≤ 4*100000000^3 := by
  rw [intPairing_linear]
  obtain ⟨hd,ha,hb,hT⟩ := dual_checked a b d
  apply dual_bound hd ha hb
    (facet_bounds (prevFacet (supportIndex a b d)) c)
    (facet_bounds (supportIndex a b d) c) hT

structure BoxRow where
  lo : ℤ
  hi : ℤ
  edge : Fin 4 → Fin 16
  deriving Inhabited

def boxData : Fin 4 → Fin 14 → Fin 20 → BoxRow := ![![![⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨-5,16,![0,15,0,15]⟩,⟨-11,34,![0,15,0,15]⟩,⟨-17,51,![0,15,0,15]⟩,⟨-23,69,![0,15,0,15]⟩,⟨-28,86,![0,15,0,15]⟩,⟨-34,104,![0,15,0,15]⟩,⟨-40,121,![0,15,0,15]⟩,⟨-46,126,![0,10,0,10]⟩,⟨-52,126,![0,10,0,10]⟩,⟨-58,126,![0,10,0,10]⟩,⟨-63,126,![0,10,0,10]⟩,⟨-69,126,![0,10,0,10]⟩,⟨-75,127,![0,10,0,10]⟩],![⟨-81,127,![0,10,0,10]⟩,⟨-84,127,![1,10,1,10]⟩,⟨-85,127,![1,10,1,10]⟩,⟨-86,127,![1,10,1,10]⟩,⟨-87,127,![1,10,1,10]⟩,⟨-89,127,![1,10,1,10]⟩,⟨-90,127,![1,10,1,10]⟩,⟨-91,127,![1,10,1,10]⟩,⟨-92,127,![1,10,1,10]⟩,⟨-93,127,![1,10,1,10]⟩,⟨-95,127,![1,10,1,10]⟩,⟨-96,127,![1,10,1,10]⟩,⟨-97,127,![1,10,1,10]⟩,⟨-98,127,![1,10,1,10]⟩,⟨-99,127,![1,10,1,10]⟩,⟨-101,127,![1,10,1,10]⟩,⟨-102,127,![1,10,1,10]⟩,⟨-103,128,![1,10,2,10]⟩,⟨-104,128,![2,10,2,10]⟩,⟨-105,128,![2,10,2,10]⟩],![⟨-105,128,![2,10,2,10]⟩,⟨-106,128,![2,10,2,10]⟩,⟨-107,128,![2,10,2,10]⟩,⟨-108,128,![2,10,2,10]⟩,⟨-109,128,![2,10,2,10]⟩,⟨-110,128,![2,10,2,10]⟩,⟨-110,128,![2,10,2,10]⟩,⟨-111,128,![2,10,2,10]⟩,⟨-112,128,![2,10,2,10]⟩,⟨-113,128,![2,10,2,10]⟩,⟨-114,128,![2,10,2,10]⟩,⟨-115,128,![2,10,2,10]⟩,⟨-115,128,![2,10,2,10]⟩,⟨-116,128,![2,10,2,10]⟩,⟨-117,129,![2,10,2,10]⟩,⟨-118,129,![2,10,2,10]⟩,⟨-119,129,![2,10,3,10]⟩,⟨-119,129,![3,10,3,10]⟩,⟨-119,129,![3,10,3,10]⟩,⟨-120,129,![3,10,3,10]⟩],![⟨-120,129,![3,10,3,10]⟩,⟨-120,129,![3,10,3,10]⟩,⟨-120,129,![3,10,3,10]⟩,⟨-120,129,![3,10,3,10]⟩,⟨-120,129,![3,10,3,10]⟩,⟨-121,129,![3,10,3,10]⟩,⟨-121,129,![3,10,3,10]⟩,⟨-121,129,![3,10,3,10]⟩,⟨-121,129,![3,10,3,10]⟩,⟨-121,129,![3,10,3,10]⟩,⟨-121,129,![3,10,3,10]⟩,⟨-122,129,![3,10,3,10]⟩,⟨-122,130,![3,10,3,10]⟩,⟨-122,130,![3,10,3,10]⟩,⟨-122,130,![3,10,3,10]⟩,⟨-122,130,![3,10,3,10]⟩,⟨-122,130,![3,10,3,10]⟩,⟨-123,130,![3,10,3,10]⟩,⟨-123,130,![3,10,3,10]⟩,⟨-123,130,![3,10,3,10]⟩],![⟨-123,130,![3,10,3,10]⟩,⟨-123,130,![3,10,3,10]⟩,⟨-124,130,![3,10,3,10]⟩,⟨-124,130,![3,10,3,10]⟩,⟨-124,130,![3,10,3,10]⟩,⟨-124,130,![3,10,3,10]⟩,⟨-124,130,![3,10,3,10]⟩,⟨-124,130,![3,10,3,10]⟩,⟨-125,130,![3,10,3,10]⟩,⟨-125,130,![3,10,3,10]⟩,⟨-125,131,![3,10,3,10]⟩,⟨-125,131,![3,10,3,10]⟩,⟨-125,131,![3,10,3,10]⟩,⟨-125,131,![3,10,3,10]⟩,⟨-126,131,![3,10,3,10]⟩,⟨-126,131,![3,10,3,10]⟩,⟨-126,131,![3,10,3,10]⟩,⟨-126,131,![3,10,3,10]⟩,⟨-126,131,![3,10,3,10]⟩,⟨-126,131,![3,10,3,10]⟩],![⟨-127,131,![3,10,3,10]⟩,⟨-127,131,![3,10,3,10]⟩,⟨-127,131,![3,10,3,10]⟩,⟨-127,131,![3,10,3,10]⟩,⟨-127,131,![3,10,3,10]⟩,⟨-127,131,![3,10,3,10]⟩,⟨-128,131,![3,10,3,10]⟩,⟨-128,132,![3,10,3,10]⟩,⟨-128,132,![3,10,3,10]⟩,⟨-128,132,![3,10,3,10]⟩,⟨-128,132,![3,10,3,10]⟩,⟨-128,132,![3,10,3,10]⟩,⟨-129,132,![3,10,3,10]⟩,⟨-129,132,![3,10,3,10]⟩,⟨-129,132,![3,10,3,10]⟩,⟨-129,132,![3,10,3,10]⟩,⟨-129,132,![3,10,3,10]⟩,⟨-130,132,![3,10,3,10]⟩,⟨-130,132,![3,10,3,10]⟩,⟨-130,132,![3,10,3,10]⟩],![⟨-130,132,![3,10,3,10]⟩,⟨-130,132,![3,10,3,10]⟩,⟨-130,132,![3,10,3,10]⟩,⟨-131,132,![3,10,3,10]⟩,⟨-131,132,![3,10,3,10]⟩,⟨-131,133,![3,10,3,10]⟩,⟨-131,133,![3,10,3,10]⟩,⟨-131,133,![3,10,3,10]⟩,⟨-131,133,![3,10,3,10]⟩,⟨-132,133,![3,10,3,10]⟩,⟨-132,133,![3,10,3,10]⟩,⟨-132,133,![3,10,3,10]⟩,⟨-132,133,![3,10,3,10]⟩,⟨-132,133,![3,10,3,10]⟩,⟨-132,133,![3,10,3,10]⟩,⟨-133,133,![3,10,3,10]⟩,⟨-133,133,![3,10,3,10]⟩,⟨-133,133,![3,10,3,10]⟩,⟨-133,133,![3,10,3,10]⟩,⟨-133,133,![3,10,4,10]⟩],![⟨-133,133,![4,10,4,9]⟩,⟨-133,133,![4,9,4,9]⟩,⟨-133,133,![4,9,4,9]⟩,⟨-133,133,![4,9,4,9]⟩,⟨-133,133,![4,9,4,9]⟩,⟨-133,132,![4,9,4,9]⟩,⟨-133,132,![4,9,4,9]⟩,⟨-133,132,![4,9,4,9]⟩,⟨-133,132,![4,9,4,9]⟩,⟨-133,132,![4,9,4,9]⟩,⟨-133,132,![4,9,4,9]⟩,⟨-133,131,![4,9,4,9]⟩,⟨-133,131,![4,9,4,9]⟩,⟨-133,131,![4,9,4,9]⟩,⟨-133,131,![4,9,4,9]⟩,⟨-132,131,![4,9,4,9]⟩,⟨-132,131,![4,9,4,9]⟩,⟨-132,130,![4,9,4,9]⟩,⟨-132,130,![4,9,4,9]⟩,⟨-132,130,![4,9,4,9]⟩],![⟨-132,130,![4,9,4,9]⟩,⟨-132,130,![4,9,4,9]⟩,⟨-132,130,![4,9,4,9]⟩,⟨-132,129,![4,9,4,9]⟩,⟨-132,129,![4,9,4,9]⟩,⟨-132,129,![4,9,4,9]⟩,⟨-132,129,![4,9,4,9]⟩,⟨-132,129,![4,9,4,9]⟩,⟨-132,128,![4,9,4,9]⟩,⟨-132,128,![4,9,4,9]⟩,⟨-132,128,![4,9,4,9]⟩,⟨-132,128,![4,9,4,9]⟩,⟨-132,128,![4,9,4,9]⟩,⟨-131,128,![4,9,4,9]⟩,⟨-131,127,![4,9,4,9]⟩,⟨-131,127,![4,9,4,9]⟩,⟨-131,127,![4,9,4,9]⟩,⟨-131,127,![4,9,4,9]⟩,⟨-131,127,![4,9,4,9]⟩,⟨-131,127,![4,9,4,9]⟩],![⟨-131,126,![4,9,4,9]⟩,⟨-131,126,![4,9,4,9]⟩,⟨-131,126,![4,9,4,9]⟩,⟨-131,126,![4,9,4,9]⟩,⟨-131,126,![4,9,4,9]⟩,⟨-131,126,![4,9,4,9]⟩,⟨-131,125,![4,9,4,9]⟩,⟨-131,125,![4,9,4,9]⟩,⟨-131,125,![4,9,4,9]⟩,⟨-131,125,![4,9,4,9]⟩,⟨-130,125,![4,9,4,9]⟩,⟨-130,125,![4,9,4,9]⟩,⟨-130,124,![4,9,4,9]⟩,⟨-130,124,![4,9,4,9]⟩,⟨-130,124,![4,9,4,9]⟩,⟨-130,124,![4,9,4,9]⟩,⟨-130,124,![4,9,4,9]⟩,⟨-130,124,![4,9,4,9]⟩,⟨-130,123,![4,9,4,9]⟩,⟨-130,123,![4,9,4,9]⟩],![⟨-130,123,![4,9,4,9]⟩,⟨-130,123,![4,9,4,9]⟩,⟨-130,123,![4,9,4,9]⟩,⟨-130,122,![4,9,4,9]⟩,⟨-130,122,![4,9,4,9]⟩,⟨-130,122,![4,9,4,9]⟩,⟨-130,122,![4,9,4,9]⟩,⟨-130,122,![4,9,4,9]⟩,⟨-129,122,![4,9,4,9]⟩,⟨-129,121,![4,9,4,9]⟩,⟨-129,121,![4,9,4,9]⟩,⟨-129,121,![4,9,4,9]⟩,⟨-129,121,![4,9,4,9]⟩,⟨-129,121,![4,9,4,9]⟩,⟨-129,121,![4,9,4,9]⟩,⟨-129,120,![4,9,4,9]⟩,⟨-129,120,![4,9,4,9]⟩,⟨-129,120,![4,9,4,9]⟩,⟨-129,120,![4,9,4,9]⟩,⟨-129,120,![4,9,4,9]⟩],![⟨-129,120,![4,9,4,9]⟩,⟨-129,119,![4,9,4,9]⟩,⟨-129,119,![4,9,4,9]⟩,⟨-129,119,![4,9,4,8]⟩,⟨-129,118,![4,8,4,8]⟩,⟨-129,117,![4,8,4,8]⟩,⟨-128,116,![4,8,4,8]⟩,⟨-128,115,![4,8,4,8]⟩,⟨-128,115,![4,8,4,8]⟩,⟨-128,114,![4,8,4,8]⟩,⟨-128,113,![4,8,4,8]⟩,⟨-128,112,![4,8,4,8]⟩,⟨-128,111,![4,8,4,8]⟩,⟨-128,110,![4,8,4,8]⟩,⟨-128,110,![4,8,4,8]⟩,⟨-128,109,![4,8,4,8]⟩,⟨-128,108,![4,8,4,8]⟩,⟨-128,107,![4,8,4,8]⟩,⟨-128,106,![4,8,4,8]⟩,⟨-128,105,![4,8,4,8]⟩],![⟨-128,105,![4,8,4,8]⟩,⟨-128,104,![4,8,4,8]⟩,⟨-128,103,![4,8,4,7]⟩,⟨-127,102,![4,7,4,7]⟩,⟨-127,101,![4,7,4,7]⟩,⟨-127,99,![4,7,4,7]⟩,⟨-127,98,![4,7,4,7]⟩,⟨-127,97,![4,7,4,7]⟩,⟨-127,96,![4,7,4,7]⟩,⟨-127,95,![4,7,4,7]⟩,⟨-127,93,![4,7,4,7]⟩,⟨-127,92,![4,7,4,7]⟩,⟨-127,91,![4,7,4,7]⟩,⟨-127,90,![4,7,4,7]⟩,⟨-127,89,![4,7,4,7]⟩,⟨-127,87,![4,7,4,7]⟩,⟨-127,86,![4,7,4,7]⟩,⟨-127,85,![4,7,4,7]⟩,⟨-127,84,![4,7,4,7]⟩,⟨-127,81,![4,6,4,6]⟩],![⟨-127,75,![4,6,4,6]⟩,⟨-126,69,![4,6,4,6]⟩,⟨-126,63,![4,6,4,6]⟩,⟨-126,58,![4,6,4,6]⟩,⟨-126,52,![4,6,4,6]⟩,⟨-126,46,![4,6,4,6]⟩,⟨-121,40,![5,6,5,6]⟩,⟨-104,34,![5,6,5,6]⟩,⟨-86,28,![5,6,5,6]⟩,⟨-69,23,![5,6,5,6]⟩,⟨-51,17,![5,6,5,6]⟩,⟨-34,11,![5,6,5,6]⟩,⟨-16,5,![5,6,5,6]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩]],![![⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨-52,52,![0,15,0,14]⟩,⟨-55,58,![0,14,0,14]⟩,⟨-57,65,![0,14,0,14]⟩,⟨-60,71,![0,14,0,14]⟩,⟨-63,78,![0,14,0,14]⟩],![⟨-66,84,![0,14,0,14]⟩,⟨-69,90,![0,14,0,14]⟩,⟨-72,97,![0,14,0,14]⟩,⟨-75,103,![0,14,0,14]⟩,⟨-78,110,![0,14,0,14]⟩,⟨-81,115,![0,13,0,13]⟩,⟨-84,115,![0,13,0,13]⟩,⟨-86,115,![0,13,1,13]⟩,⟨-87,115,![1,13,1,13]⟩,⟨-88,115,![1,13,1,13]⟩,⟨-89,116,![1,13,1,13]⟩,⟨-90,116,![1,13,1,13]⟩,⟨-91,116,![1,13,1,13]⟩,⟨-92,116,![1,13,1,13]⟩,⟨-93,116,![1,13,1,13]⟩,⟨-94,116,![1,13,1,13]⟩,⟨-95,116,![1,13,1,13]⟩,⟨-96,117,![1,13,1,13]⟩,⟨-97,117,![1,13,1,13]⟩,⟨-98,117,![1,13,1,13]⟩],![⟨-99,117,![1,13,1,13]⟩,⟨-100,117,![1,13,1,13]⟩,⟨-101,117,![1,13,1,13]⟩,⟨-102,118,![1,13,1,13]⟩,⟨-103,118,![1,13,1,13]⟩,⟨-104,118,![1,13,1,13]⟩,⟨-105,118,![1,13,1,13]⟩,⟨-106,118,![1,13,1,13]⟩,⟨-107,118,![1,13,1,13]⟩,⟨-108,118,![1,13,1,13]⟩,⟨-109,119,![1,13,1,13]⟩,⟨-110,119,![1,13,1,13]⟩,⟨-111,119,![1,13,1,13]⟩,⟨-112,119,![1,13,1,13]⟩,⟨-113,119,![2,13,2,13]⟩,⟨-113,119,![2,13,2,13]⟩,⟨-114,120,![2,13,2,13]⟩,⟨-114,120,![2,13,2,13]⟩,⟨-114,120,![2,13,2,13]⟩,⟨-115,120,![2,13,2,13]⟩],![⟨-115,120,![2,13,2,13]⟩,⟨-115,120,![2,13,2,13]⟩,⟨-116,121,![2,13,2,13]⟩,⟨-116,121,![2,13,2,13]⟩,⟨-116,121,![2,13,2,13]⟩,⟨-117,121,![2,13,2,13]⟩,⟨-117,121,![2,13,2,13]⟩,⟨-117,121,![2,13,2,13]⟩,⟨-118,121,![2,13,2,13]⟩,⟨-118,122,![2,13,2,13]⟩,⟨-118,122,![2,13,2,13]⟩,⟨-119,122,![2,13,2,13]⟩,⟨-119,122,![2,13,2,13]⟩,⟨-119,122,![2,13,2,13]⟩,⟨-120,122,![2,13,2,13]⟩,⟨-120,123,![2,13,2,13]⟩,⟨-120,123,![2,13,2,13]⟩,⟨-121,123,![2,13,2,13]⟩,⟨-121,123,![2,13,2,13]⟩,⟨-121,123,![2,13,2,13]⟩],![⟨-122,123,![2,13,2,13]⟩,⟨-122,123,![2,13,2,13]⟩,⟨-122,124,![2,13,2,13]⟩,⟨-123,124,![2,13,2,13]⟩,⟨-123,124,![2,13,2,13]⟩,⟨-124,124,![2,13,2,13]⟩,⟨-124,124,![2,13,2,13]⟩,⟨-124,124,![2,13,2,13]⟩,⟨-125,125,![2,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩],![⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-125,125,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩],![⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,126,![3,12,3,12]⟩,⟨-126,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,12]⟩,⟨-127,127,![3,12,3,11]⟩],![⟨-127,127,![3,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,127,![4,11,4,11]⟩,⟨-127,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩],![⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-126,126,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩],![⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,11]⟩,⟨-125,125,![4,11,4,10]⟩,⟨-124,124,![5,10,5,10]⟩,⟨-124,124,![5,10,5,10]⟩,⟨-124,124,![5,10,5,10]⟩,⟨-124,123,![5,10,5,10]⟩,⟨-124,123,![5,10,5,10]⟩,⟨-124,122,![5,10,5,10]⟩,⟨-123,122,![5,10,5,10]⟩,⟨-123,122,![5,10,5,10]⟩],![⟨-123,121,![5,10,5,10]⟩,⟨-123,121,![5,10,5,10]⟩,⟨-123,121,![5,10,5,10]⟩,⟨-123,120,![5,10,5,10]⟩,⟨-123,120,![5,10,5,10]⟩,⟨-122,120,![5,10,5,10]⟩,⟨-122,119,![5,10,5,10]⟩,⟨-122,119,![5,10,5,10]⟩,⟨-122,119,![5,10,5,10]⟩,⟨-122,118,![5,10,5,10]⟩,⟨-122,118,![5,10,5,10]⟩,⟨-121,118,![5,10,5,10]⟩,⟨-121,117,![5,10,5,10]⟩,⟨-121,117,![5,10,5,10]⟩,⟨-121,117,![5,10,5,10]⟩,⟨-121,116,![5,10,5,10]⟩,⟨-121,116,![5,10,5,10]⟩,⟨-121,116,![5,10,5,10]⟩,⟨-120,115,![5,10,5,10]⟩,⟨-120,115,![5,10,5,10]⟩],![⟨-120,115,![5,10,5,10]⟩,⟨-120,114,![5,10,5,10]⟩,⟨-120,114,![5,10,5,10]⟩,⟨-120,114,![5,10,5,10]⟩,⟨-119,113,![5,10,5,10]⟩,⟨-119,113,![5,10,5,10]⟩,⟨-119,112,![5,9,5,9]⟩,⟨-119,111,![5,9,5,9]⟩,⟨-119,110,![5,9,5,9]⟩,⟨-119,109,![5,9,5,9]⟩,⟨-118,108,![5,9,5,9]⟩,⟨-118,107,![5,9,5,9]⟩,⟨-118,106,![5,9,5,9]⟩,⟨-118,105,![5,9,5,9]⟩,⟨-118,104,![5,9,5,9]⟩,⟨-118,103,![5,9,5,9]⟩,⟨-118,102,![5,9,5,9]⟩,⟨-117,101,![5,9,5,9]⟩,⟨-117,100,![5,9,5,9]⟩,⟨-117,99,![5,9,5,9]⟩],![⟨-117,98,![5,9,5,9]⟩,⟨-117,97,![5,9,5,9]⟩,⟨-117,96,![5,9,5,9]⟩,⟨-116,95,![5,9,5,9]⟩,⟨-116,94,![5,9,5,9]⟩,⟨-116,93,![5,9,5,9]⟩,⟨-116,92,![5,9,5,9]⟩,⟨-116,91,![5,9,5,9]⟩,⟨-116,90,![5,9,5,9]⟩,⟨-116,89,![5,9,5,9]⟩,⟨-115,88,![5,9,5,9]⟩,⟨-115,87,![5,9,5,9]⟩,⟨-115,86,![5,9,5,8]⟩,⟨-115,84,![5,8,5,8]⟩,⟨-115,81,![5,8,5,8]⟩,⟨-110,78,![6,8,6,8]⟩,⟨-103,75,![6,8,6,8]⟩,⟨-97,72,![6,8,6,8]⟩,⟨-90,69,![6,8,6,8]⟩,⟨-84,66,![6,8,6,8]⟩],![⟨-78,63,![6,8,6,8]⟩,⟨-71,60,![6,8,6,8]⟩,⟨-65,57,![6,8,6,8]⟩,⟨-58,55,![6,8,6,8]⟩,⟨-52,52,![6,8,7,8]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩]],![![⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨-51,52,![15,10,15,10]⟩,⟨-54,56,![0,10,0,10]⟩,⟨-56,59,![0,10,0,10]⟩,⟨-58,63,![0,10,0,10]⟩,⟨-60,67,![0,10,0,10]⟩],![⟨-62,71,![0,10,0,10]⟩,⟨-64,75,![0,10,0,10]⟩,⟨-66,79,![0,10,0,10]⟩,⟨-68,83,![0,10,0,10]⟩,⟨-70,87,![0,10,0,10]⟩,⟨-73,91,![0,10,0,10]⟩,⟨-75,95,![0,10,0,10]⟩,⟨-77,99,![0,10,0,10]⟩,⟨-79,103,![0,10,0,10]⟩,⟨-81,107,![0,10,0,10]⟩,⟨-83,110,![0,9,0,9]⟩,⟨-85,110,![0,9,0,9]⟩,⟨-87,110,![0,9,0,9]⟩,⟨-90,111,![0,9,0,9]⟩,⟨-92,111,![0,9,0,9]⟩,⟨-94,111,![0,9,0,9]⟩,⟨-96,111,![0,9,0,9]⟩,⟨-98,112,![0,9,0,9]⟩,⟨-100,112,![0,9,0,9]⟩,⟨-101,112,![0,9,1,9]⟩],![⟨-102,112,![1,9,1,9]⟩,⟨-102,113,![1,9,1,9]⟩,⟨-103,113,![1,9,1,9]⟩,⟨-103,113,![1,9,1,9]⟩,⟨-104,113,![1,9,1,9]⟩,⟨-104,114,![1,9,1,9]⟩,⟨-105,114,![1,9,1,9]⟩,⟨-105,114,![1,9,1,9]⟩,⟨-106,114,![1,9,1,9]⟩,⟨-106,115,![1,9,1,9]⟩,⟨-107,115,![1,9,1,9]⟩,⟨-107,115,![1,9,1,9]⟩,⟨-107,115,![1,9,1,9]⟩,⟨-108,116,![1,9,1,9]⟩,⟨-108,116,![1,9,1,9]⟩,⟨-109,116,![1,9,1,9]⟩,⟨-109,116,![1,9,1,9]⟩,⟨-110,117,![1,9,1,9]⟩,⟨-110,117,![1,9,1,9]⟩,⟨-111,117,![1,9,1,9]⟩],![⟨-111,117,![1,9,1,9]⟩,⟨-112,118,![1,9,1,9]⟩,⟨-112,118,![1,9,1,9]⟩,⟨-113,118,![1,9,1,9]⟩,⟨-113,118,![1,9,1,9]⟩,⟨-114,119,![1,9,1,9]⟩,⟨-114,119,![1,9,1,9]⟩,⟨-115,119,![1,9,1,9]⟩,⟨-115,119,![1,9,1,9]⟩,⟨-115,120,![1,9,1,9]⟩,⟨-116,120,![1,9,1,9]⟩,⟨-116,120,![1,9,1,9]⟩,⟨-117,120,![1,9,1,9]⟩,⟨-117,121,![1,9,1,9]⟩,⟨-118,121,![1,9,1,9]⟩,⟨-118,121,![1,9,1,9]⟩,⟨-119,121,![1,9,1,9]⟩,⟨-119,122,![1,9,1,9]⟩,⟨-120,122,![1,9,1,9]⟩,⟨-120,122,![1,9,1,9]⟩],![⟨-121,122,![1,9,1,9]⟩,⟨-121,123,![1,9,1,9]⟩,⟨-122,123,![1,9,1,9]⟩,⟨-122,123,![1,9,1,9]⟩,⟨-123,124,![1,9,1,9]⟩,⟨-123,124,![1,9,1,9]⟩,⟨-124,124,![1,9,1,9]⟩,⟨-124,124,![1,9,1,9]⟩,⟨-124,125,![1,9,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩],![⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩],![⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩],![⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩],![⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩],![⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,124,![2,8,3,7]⟩,⟨-124,124,![3,7,3,7]⟩,⟨-124,124,![3,7,3,7]⟩,⟨-124,123,![3,7,3,7]⟩,⟨-124,123,![3,7,3,7]⟩,⟨-123,122,![3,7,3,7]⟩,⟨-123,122,![3,7,3,7]⟩,⟨-123,121,![3,7,3,7]⟩,⟨-122,121,![3,7,3,7]⟩],![⟨-122,120,![3,7,3,7]⟩,⟨-122,120,![3,7,3,7]⟩,⟨-122,119,![3,7,3,7]⟩,⟨-121,119,![3,7,3,7]⟩,⟨-121,118,![3,7,3,7]⟩,⟨-121,118,![3,7,3,7]⟩,⟨-121,117,![3,7,3,7]⟩,⟨-120,117,![3,7,3,7]⟩,⟨-120,116,![3,7,3,7]⟩,⟨-120,116,![3,7,3,7]⟩,⟨-120,115,![3,7,3,7]⟩,⟨-119,115,![3,7,3,7]⟩,⟨-119,115,![3,7,3,7]⟩,⟨-119,114,![3,7,3,7]⟩,⟨-119,114,![3,7,3,7]⟩,⟨-118,113,![3,7,3,7]⟩,⟨-118,113,![3,7,3,7]⟩,⟨-118,112,![3,7,3,7]⟩,⟨-118,112,![3,7,3,7]⟩,⟨-117,111,![3,7,3,7]⟩],![⟨-117,111,![3,7,3,7]⟩,⟨-117,110,![3,7,3,7]⟩,⟨-117,110,![3,7,3,7]⟩,⟨-116,109,![3,7,3,7]⟩,⟨-116,109,![3,7,3,7]⟩,⟨-116,108,![3,7,3,7]⟩,⟨-116,108,![3,7,3,7]⟩,⟨-115,107,![3,7,3,7]⟩,⟨-115,107,![3,7,3,7]⟩,⟨-115,107,![3,7,3,7]⟩,⟨-115,106,![3,7,3,7]⟩,⟨-114,106,![3,7,3,7]⟩,⟨-114,105,![3,7,3,7]⟩,⟨-114,105,![3,7,3,7]⟩,⟨-114,104,![3,7,3,7]⟩,⟨-113,104,![3,7,3,7]⟩,⟨-113,103,![3,7,3,7]⟩,⟨-113,103,![3,7,3,7]⟩,⟨-113,102,![3,7,3,7]⟩,⟨-112,102,![3,7,3,7]⟩],![⟨-112,101,![3,7,3,6]⟩,⟨-112,100,![3,6,3,6]⟩,⟨-112,98,![3,6,3,6]⟩,⟨-111,96,![3,6,3,6]⟩,⟨-111,94,![3,6,3,6]⟩,⟨-111,92,![3,6,3,6]⟩,⟨-111,90,![3,6,3,6]⟩,⟨-110,87,![3,6,3,6]⟩,⟨-110,85,![3,6,3,6]⟩,⟨-110,83,![3,6,3,6]⟩,⟨-107,81,![4,6,4,6]⟩,⟨-103,79,![4,6,4,6]⟩,⟨-99,77,![4,6,4,6]⟩,⟨-95,75,![4,6,4,6]⟩,⟨-91,73,![4,6,4,6]⟩,⟨-87,70,![4,6,4,6]⟩,⟨-83,68,![4,6,4,6]⟩,⟨-79,66,![4,6,4,6]⟩,⟨-75,64,![4,6,4,6]⟩,⟨-71,62,![4,6,4,6]⟩],![⟨-67,60,![4,6,4,6]⟩,⟨-63,58,![4,6,4,6]⟩,⟨-59,56,![4,6,4,6]⟩,⟨-56,54,![4,6,4,6]⟩,⟨-52,51,![4,5,4,5]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩]],![![⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨-51,52,![15,10,15,10]⟩,⟨-54,56,![0,10,0,10]⟩,⟨-56,59,![0,10,0,10]⟩,⟨-58,63,![0,10,0,10]⟩,⟨-60,67,![0,10,0,10]⟩],![⟨-62,71,![0,10,0,10]⟩,⟨-64,75,![0,10,0,10]⟩,⟨-66,79,![0,10,0,10]⟩,⟨-68,83,![0,10,0,10]⟩,⟨-70,87,![0,10,0,10]⟩,⟨-73,91,![0,10,0,10]⟩,⟨-75,95,![0,10,0,10]⟩,⟨-77,99,![0,10,0,10]⟩,⟨-79,103,![0,10,0,10]⟩,⟨-81,107,![0,10,0,10]⟩,⟨-83,110,![0,9,0,9]⟩,⟨-85,110,![0,9,0,9]⟩,⟨-87,110,![0,9,0,9]⟩,⟨-90,111,![0,9,0,9]⟩,⟨-92,111,![0,9,0,9]⟩,⟨-94,111,![0,9,0,9]⟩,⟨-96,111,![0,9,0,9]⟩,⟨-98,112,![0,9,0,9]⟩,⟨-100,112,![0,9,0,9]⟩,⟨-101,112,![0,9,1,9]⟩],![⟨-102,112,![1,9,1,9]⟩,⟨-102,113,![1,9,1,9]⟩,⟨-103,113,![1,9,1,9]⟩,⟨-103,113,![1,9,1,9]⟩,⟨-104,113,![1,9,1,9]⟩,⟨-104,114,![1,9,1,9]⟩,⟨-105,114,![1,9,1,9]⟩,⟨-105,114,![1,9,1,9]⟩,⟨-106,114,![1,9,1,9]⟩,⟨-106,115,![1,9,1,9]⟩,⟨-107,115,![1,9,1,9]⟩,⟨-107,115,![1,9,1,9]⟩,⟨-107,115,![1,9,1,9]⟩,⟨-108,116,![1,9,1,9]⟩,⟨-108,116,![1,9,1,9]⟩,⟨-109,116,![1,9,1,9]⟩,⟨-109,116,![1,9,1,9]⟩,⟨-110,117,![1,9,1,9]⟩,⟨-110,117,![1,9,1,9]⟩,⟨-111,117,![1,9,1,9]⟩],![⟨-111,117,![1,9,1,9]⟩,⟨-112,118,![1,9,1,9]⟩,⟨-112,118,![1,9,1,9]⟩,⟨-113,118,![1,9,1,9]⟩,⟨-113,118,![1,9,1,9]⟩,⟨-114,119,![1,9,1,9]⟩,⟨-114,119,![1,9,1,9]⟩,⟨-115,119,![1,9,1,9]⟩,⟨-115,119,![1,9,1,9]⟩,⟨-115,120,![1,9,1,9]⟩,⟨-116,120,![1,9,1,9]⟩,⟨-116,120,![1,9,1,9]⟩,⟨-117,120,![1,9,1,9]⟩,⟨-117,121,![1,9,1,9]⟩,⟨-118,121,![1,9,1,9]⟩,⟨-118,121,![1,9,1,9]⟩,⟨-119,121,![1,9,1,9]⟩,⟨-119,122,![1,9,1,9]⟩,⟨-120,122,![1,9,1,9]⟩,⟨-120,122,![1,9,1,9]⟩],![⟨-121,122,![1,9,1,9]⟩,⟨-121,123,![1,9,1,9]⟩,⟨-122,123,![1,9,1,9]⟩,⟨-122,123,![1,9,1,9]⟩,⟨-123,124,![1,9,1,9]⟩,⟨-123,124,![1,9,1,9]⟩,⟨-124,124,![1,9,1,9]⟩,⟨-124,124,![1,9,1,9]⟩,⟨-124,125,![1,9,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩],![⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩],![⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩],![⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩],![⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩],![⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,125,![2,8,2,8]⟩,⟨-125,124,![2,8,3,7]⟩,⟨-124,124,![3,7,3,7]⟩,⟨-124,124,![3,7,3,7]⟩,⟨-124,123,![3,7,3,7]⟩,⟨-124,123,![3,7,3,7]⟩,⟨-123,122,![3,7,3,7]⟩,⟨-123,122,![3,7,3,7]⟩,⟨-123,121,![3,7,3,7]⟩,⟨-122,121,![3,7,3,7]⟩],![⟨-122,120,![3,7,3,7]⟩,⟨-122,120,![3,7,3,7]⟩,⟨-122,119,![3,7,3,7]⟩,⟨-121,119,![3,7,3,7]⟩,⟨-121,118,![3,7,3,7]⟩,⟨-121,118,![3,7,3,7]⟩,⟨-121,117,![3,7,3,7]⟩,⟨-120,117,![3,7,3,7]⟩,⟨-120,116,![3,7,3,7]⟩,⟨-120,116,![3,7,3,7]⟩,⟨-120,115,![3,7,3,7]⟩,⟨-119,115,![3,7,3,7]⟩,⟨-119,115,![3,7,3,7]⟩,⟨-119,114,![3,7,3,7]⟩,⟨-119,114,![3,7,3,7]⟩,⟨-118,113,![3,7,3,7]⟩,⟨-118,113,![3,7,3,7]⟩,⟨-118,112,![3,7,3,7]⟩,⟨-118,112,![3,7,3,7]⟩,⟨-117,111,![3,7,3,7]⟩],![⟨-117,111,![3,7,3,7]⟩,⟨-117,110,![3,7,3,7]⟩,⟨-117,110,![3,7,3,7]⟩,⟨-116,109,![3,7,3,7]⟩,⟨-116,109,![3,7,3,7]⟩,⟨-116,108,![3,7,3,7]⟩,⟨-116,108,![3,7,3,7]⟩,⟨-115,107,![3,7,3,7]⟩,⟨-115,107,![3,7,3,7]⟩,⟨-115,107,![3,7,3,7]⟩,⟨-115,106,![3,7,3,7]⟩,⟨-114,106,![3,7,3,7]⟩,⟨-114,105,![3,7,3,7]⟩,⟨-114,105,![3,7,3,7]⟩,⟨-114,104,![3,7,3,7]⟩,⟨-113,104,![3,7,3,7]⟩,⟨-113,103,![3,7,3,7]⟩,⟨-113,103,![3,7,3,7]⟩,⟨-113,102,![3,7,3,7]⟩,⟨-112,102,![3,7,3,7]⟩],![⟨-112,101,![3,7,3,6]⟩,⟨-112,100,![3,6,3,6]⟩,⟨-112,98,![3,6,3,6]⟩,⟨-111,96,![3,6,3,6]⟩,⟨-111,94,![3,6,3,6]⟩,⟨-111,92,![3,6,3,6]⟩,⟨-111,90,![3,6,3,6]⟩,⟨-110,87,![3,6,3,6]⟩,⟨-110,85,![3,6,3,6]⟩,⟨-110,83,![3,6,3,6]⟩,⟨-107,81,![4,6,4,6]⟩,⟨-103,79,![4,6,4,6]⟩,⟨-99,77,![4,6,4,6]⟩,⟨-95,75,![4,6,4,6]⟩,⟨-91,73,![4,6,4,6]⟩,⟨-87,70,![4,6,4,6]⟩,⟨-83,68,![4,6,4,6]⟩,⟨-79,66,![4,6,4,6]⟩,⟨-75,64,![4,6,4,6]⟩,⟨-71,62,![4,6,4,6]⟩],![⟨-67,60,![4,6,4,6]⟩,⟨-63,58,![4,6,4,6]⟩,⟨-59,56,![4,6,4,6]⟩,⟨-56,54,![4,6,4,6]⟩,⟨-52,51,![4,5,4,5]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩,⟨0,0,![0,0,0,0]⟩]]]
def boxRow (b : Fin 4) (r : Fin 280) : BoxRow := boxData b ⟨(r.val/20)%14,Nat.mod_lt _ (by decide)⟩ ⟨r.val%20,Nat.mod_lt _ (by decide)⟩
def lower (b : Fin 4) (r : Fin 280) : ℤ := (boxRow b r).lo
def upper (b : Fin 4) (r : Fin 280) : ℤ := (boxRow b r).hi
def cornerInt (b : Fin 4) (r : Fin 280) (c : Fin 4) : ℤ × ℤ :=
  ![((r.val:ℤ)-140,lower b r),((r.val:ℤ)-140,upper b r),
    ((r.val:ℤ)-139,lower b r),((r.val:ℤ)-139,upper b r)] c

def nextVertex (i : Fin 16) : Fin 16 := ⟨(i.val+1)%16,Nat.mod_lt _ (by decide)⟩
def triangleCheck (u v p : ℤ × ℤ) : Prop :=
  0 < crossInt u v ∧ 0 ≤ crossInt p v ∧ 0 ≤ crossInt u p ∧
  100000000*(crossInt p v+crossInt u p) ≤ 128*crossInt u v
instance (u v p : ℤ × ℤ) : Decidable (triangleCheck u v p) := inferInstanceAs
  (Decidable (0 < crossInt u v ∧ 0 ≤ crossInt p v ∧ 0 ≤ crossInt u p ∧
    100000000*(crossInt p v+crossInt u p) ≤ 128*crossInt u v))
def boxCheck (b : Fin 4) (r : Fin 280) : Prop :=
  lower b r ≤ upper b r ∧ (lower b r < upper b r → ∀ c : Fin 4,
    triangleCheck (verticesInt b ((boxRow b r).edge c))
      (verticesInt b (nextVertex ((boxRow b r).edge c))) (cornerInt b r c))
instance (b : Fin 4) (r : Fin 280) : Decidable (boxCheck b r) := inferInstanceAs
  (Decidable (lower b r ≤ upper b r ∧ (lower b r < upper b r → ∀ c : Fin 4,
    triangleCheck (verticesInt b ((boxRow b r).edge c))
      (verticesInt b (nextVertex ((boxRow b r).edge c))) (cornerInt b r c))))


def rowBlock (q : Fin 14) (t : Fin 20) : Fin 280 :=
  ⟨q.val*20+t.val, by
    have hq : q.val ≤ 13 := Nat.le_of_lt_succ q.isLt
    have ht : t.val ≤ 19 := Nat.le_of_lt_succ t.isLt
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right 20 hq) ht) (by decide)⟩
lemma boxes_batch_0_0 : ∀ t : Fin 20, boxCheck 0 (rowBlock 0 t) := by decide
lemma boxes_batch_0_1 : ∀ t : Fin 20, boxCheck 0 (rowBlock 1 t) := by decide
lemma boxes_batch_0_2 : ∀ t : Fin 20, boxCheck 0 (rowBlock 2 t) := by decide
lemma boxes_batch_0_3 : ∀ t : Fin 20, boxCheck 0 (rowBlock 3 t) := by decide
lemma boxes_batch_0_4 : ∀ t : Fin 20, boxCheck 0 (rowBlock 4 t) := by decide
lemma boxes_batch_0_5 : ∀ t : Fin 20, boxCheck 0 (rowBlock 5 t) := by decide
lemma boxes_batch_0_6 : ∀ t : Fin 20, boxCheck 0 (rowBlock 6 t) := by decide
lemma boxes_batch_0_7 : ∀ t : Fin 20, boxCheck 0 (rowBlock 7 t) := by decide
lemma boxes_batch_0_8 : ∀ t : Fin 20, boxCheck 0 (rowBlock 8 t) := by decide
lemma boxes_batch_0_9 : ∀ t : Fin 20, boxCheck 0 (rowBlock 9 t) := by decide
lemma boxes_batch_0_10 : ∀ t : Fin 20, boxCheck 0 (rowBlock 10 t) := by decide
lemma boxes_batch_0_11 : ∀ t : Fin 20, boxCheck 0 (rowBlock 11 t) := by decide
lemma boxes_batch_0_12 : ∀ t : Fin 20, boxCheck 0 (rowBlock 12 t) := by decide
lemma boxes_batch_0_13 : ∀ t : Fin 20, boxCheck 0 (rowBlock 13 t) := by decide
lemma boxes_batch_1_0 : ∀ t : Fin 20, boxCheck 1 (rowBlock 0 t) := by decide
lemma boxes_batch_1_1 : ∀ t : Fin 20, boxCheck 1 (rowBlock 1 t) := by decide
lemma boxes_batch_1_2 : ∀ t : Fin 20, boxCheck 1 (rowBlock 2 t) := by decide
lemma boxes_batch_1_3 : ∀ t : Fin 20, boxCheck 1 (rowBlock 3 t) := by decide
lemma boxes_batch_1_4 : ∀ t : Fin 20, boxCheck 1 (rowBlock 4 t) := by decide
lemma boxes_batch_1_5 : ∀ t : Fin 20, boxCheck 1 (rowBlock 5 t) := by decide
lemma boxes_batch_1_6 : ∀ t : Fin 20, boxCheck 1 (rowBlock 6 t) := by decide
lemma boxes_batch_1_7 : ∀ t : Fin 20, boxCheck 1 (rowBlock 7 t) := by decide
lemma boxes_batch_1_8 : ∀ t : Fin 20, boxCheck 1 (rowBlock 8 t) := by decide
lemma boxes_batch_1_9 : ∀ t : Fin 20, boxCheck 1 (rowBlock 9 t) := by decide
lemma boxes_batch_1_10 : ∀ t : Fin 20, boxCheck 1 (rowBlock 10 t) := by decide
lemma boxes_batch_1_11 : ∀ t : Fin 20, boxCheck 1 (rowBlock 11 t) := by decide
lemma boxes_batch_1_12 : ∀ t : Fin 20, boxCheck 1 (rowBlock 12 t) := by decide
lemma boxes_batch_1_13 : ∀ t : Fin 20, boxCheck 1 (rowBlock 13 t) := by decide
lemma boxes_batch_2_0 : ∀ t : Fin 20, boxCheck 2 (rowBlock 0 t) := by decide
lemma boxes_batch_2_1 : ∀ t : Fin 20, boxCheck 2 (rowBlock 1 t) := by decide
lemma boxes_batch_2_2 : ∀ t : Fin 20, boxCheck 2 (rowBlock 2 t) := by decide
lemma boxes_batch_2_3 : ∀ t : Fin 20, boxCheck 2 (rowBlock 3 t) := by decide
lemma boxes_batch_2_4 : ∀ t : Fin 20, boxCheck 2 (rowBlock 4 t) := by decide
lemma boxes_batch_2_5 : ∀ t : Fin 20, boxCheck 2 (rowBlock 5 t) := by decide
lemma boxes_batch_2_6 : ∀ t : Fin 20, boxCheck 2 (rowBlock 6 t) := by decide
lemma boxes_batch_2_7 : ∀ t : Fin 20, boxCheck 2 (rowBlock 7 t) := by decide
lemma boxes_batch_2_8 : ∀ t : Fin 20, boxCheck 2 (rowBlock 8 t) := by decide
lemma boxes_batch_2_9 : ∀ t : Fin 20, boxCheck 2 (rowBlock 9 t) := by decide
lemma boxes_batch_2_10 : ∀ t : Fin 20, boxCheck 2 (rowBlock 10 t) := by decide
lemma boxes_batch_2_11 : ∀ t : Fin 20, boxCheck 2 (rowBlock 11 t) := by decide
lemma boxes_batch_2_12 : ∀ t : Fin 20, boxCheck 2 (rowBlock 12 t) := by decide
lemma boxes_batch_2_13 : ∀ t : Fin 20, boxCheck 2 (rowBlock 13 t) := by decide
lemma boxes_batch_3_0 : ∀ t : Fin 20, boxCheck 3 (rowBlock 0 t) := by decide
lemma boxes_batch_3_1 : ∀ t : Fin 20, boxCheck 3 (rowBlock 1 t) := by decide
lemma boxes_batch_3_2 : ∀ t : Fin 20, boxCheck 3 (rowBlock 2 t) := by decide
lemma boxes_batch_3_3 : ∀ t : Fin 20, boxCheck 3 (rowBlock 3 t) := by decide
lemma boxes_batch_3_4 : ∀ t : Fin 20, boxCheck 3 (rowBlock 4 t) := by decide
lemma boxes_batch_3_5 : ∀ t : Fin 20, boxCheck 3 (rowBlock 5 t) := by decide
lemma boxes_batch_3_6 : ∀ t : Fin 20, boxCheck 3 (rowBlock 6 t) := by decide
lemma boxes_batch_3_7 : ∀ t : Fin 20, boxCheck 3 (rowBlock 7 t) := by decide
lemma boxes_batch_3_8 : ∀ t : Fin 20, boxCheck 3 (rowBlock 8 t) := by decide
lemma boxes_batch_3_9 : ∀ t : Fin 20, boxCheck 3 (rowBlock 9 t) := by decide
lemma boxes_batch_3_10 : ∀ t : Fin 20, boxCheck 3 (rowBlock 10 t) := by decide
lemma boxes_batch_3_11 : ∀ t : Fin 20, boxCheck 3 (rowBlock 11 t) := by decide
lemma boxes_batch_3_12 : ∀ t : Fin 20, boxCheck 3 (rowBlock 12 t) := by decide
lemma boxes_batch_3_13 : ∀ t : Fin 20, boxCheck 3 (rowBlock 13 t) := by decide
lemma boxes_body_0 : ∀ q : Fin 14, ∀ t : Fin 20, boxCheck 0 (rowBlock q t) := by
  intro q t
  fin_cases q
  · exact boxes_batch_0_0 t
  · exact boxes_batch_0_1 t
  · exact boxes_batch_0_2 t
  · exact boxes_batch_0_3 t
  · exact boxes_batch_0_4 t
  · exact boxes_batch_0_5 t
  · exact boxes_batch_0_6 t
  · exact boxes_batch_0_7 t
  · exact boxes_batch_0_8 t
  · exact boxes_batch_0_9 t
  · exact boxes_batch_0_10 t
  · exact boxes_batch_0_11 t
  · exact boxes_batch_0_12 t
  · exact boxes_batch_0_13 t
lemma boxes_body_1 : ∀ q : Fin 14, ∀ t : Fin 20, boxCheck 1 (rowBlock q t) := by
  intro q t
  fin_cases q
  · exact boxes_batch_1_0 t
  · exact boxes_batch_1_1 t
  · exact boxes_batch_1_2 t
  · exact boxes_batch_1_3 t
  · exact boxes_batch_1_4 t
  · exact boxes_batch_1_5 t
  · exact boxes_batch_1_6 t
  · exact boxes_batch_1_7 t
  · exact boxes_batch_1_8 t
  · exact boxes_batch_1_9 t
  · exact boxes_batch_1_10 t
  · exact boxes_batch_1_11 t
  · exact boxes_batch_1_12 t
  · exact boxes_batch_1_13 t
lemma boxes_body_2 : ∀ q : Fin 14, ∀ t : Fin 20, boxCheck 2 (rowBlock q t) := by
  intro q t
  fin_cases q
  · exact boxes_batch_2_0 t
  · exact boxes_batch_2_1 t
  · exact boxes_batch_2_2 t
  · exact boxes_batch_2_3 t
  · exact boxes_batch_2_4 t
  · exact boxes_batch_2_5 t
  · exact boxes_batch_2_6 t
  · exact boxes_batch_2_7 t
  · exact boxes_batch_2_8 t
  · exact boxes_batch_2_9 t
  · exact boxes_batch_2_10 t
  · exact boxes_batch_2_11 t
  · exact boxes_batch_2_12 t
  · exact boxes_batch_2_13 t
lemma boxes_body_3 : ∀ q : Fin 14, ∀ t : Fin 20, boxCheck 3 (rowBlock q t) := by
  intro q t
  fin_cases q
  · exact boxes_batch_3_0 t
  · exact boxes_batch_3_1 t
  · exact boxes_batch_3_2 t
  · exact boxes_batch_3_3 t
  · exact boxes_batch_3_4 t
  · exact boxes_batch_3_5 t
  · exact boxes_batch_3_6 t
  · exact boxes_batch_3_7 t
  · exact boxes_batch_3_8 t
  · exact boxes_batch_3_9 t
  · exact boxes_batch_3_10 t
  · exact boxes_batch_3_11 t
  · exact boxes_batch_3_12 t
  · exact boxes_batch_3_13 t

lemma boxes_checked : ∀ b : Fin 4, ∀ r : Fin 280, boxCheck b r := by
  intro b r
  let q : Fin 14 := ⟨r.val/20, (Nat.div_lt_iff_lt_mul (by decide : 0 < 20)).mpr r.isLt⟩
  let t : Fin 20 := ⟨r.val%20,Nat.mod_lt _ (by decide)⟩
  have hr : rowBlock q t = r := by
    apply Fin.ext
    simpa [rowBlock,q,t,Nat.mul_comm] using Nat.div_add_mod r.val 20
  rw [← hr]
  fin_cases b
  · exact boxes_body_0 q t
  · exact boxes_body_1 q t
  · exact boxes_body_2 q t
  · exact boxes_body_3 q t

def areaNumerator : Fin 4 → ℤ := ![63232,57918,56626,56626]
set_option maxRecDepth 100000 in
lemma area_sum_body_0 : (∑ r : Fin 280, (upper 0 r-lower 0 r)) = areaNumerator 0 := by decide
set_option maxRecDepth 100000 in
lemma area_sum_body_1 : (∑ r : Fin 280, (upper 1 r-lower 1 r)) = areaNumerator 1 := by decide
set_option maxRecDepth 100000 in
lemma area_sum_body_2 : (∑ r : Fin 280, (upper 2 r-lower 2 r)) = areaNumerator 2 := by decide
set_option maxRecDepth 100000 in
lemma area_sum_body_3 : (∑ r : Fin 280, (upper 3 r-lower 3 r)) = areaNumerator 3 := by decide
lemma area_sum_checked : ∀ b : Fin 4,
    (∑ r : Fin 280, (upper b r-lower b r)) = areaNumerator b := by
  intro b
  fin_cases b
  · exact area_sum_body_0
  · exact area_sum_body_1
  · exact area_sum_body_2
  · exact area_sum_body_3

lemma center_row_positive : ∀ b : Fin 4, lower b 140 < upper b 140 := by decide

lemma cross_rvec (D G : ℝ) (a b : ℤ × ℤ) :
    cross (rvec D a) (rvec G b) = (crossInt a b : ℝ)/(D*G) := by
  simp only [cross, rvec, Matrix.cons_val_zero, Matrix.cons_val_one,
    crossInt, Int.cast_sub, Int.cast_mul, div_mul_div_comm, ← sub_div]

lemma vertex_symmetry (b : Fin 4) (i : Fin 16) :
    vertex b (symmIndex b i) = -vertex b i := by
  have h := vertices_int_symmetric b i
  ext c
  fin_cases c <;> simp [vertex, rvec, h, neg_div]

lemma body_zero (b : Fin 4) : (0 : E) ∈ body b := by
  exact hull_zero (vertex b) (fun i => ⟨symmIndex b i,vertex_symmetry b i⟩)

lemma grid_triangle_member {K : Set E} (hc : Convex ℝ K) (h0 : (0:E) ∈ K)
    {u v p : ℤ × ℤ} (hu : rvec 100000000 u ∈ K) (hv : rvec 100000000 v ∈ K)
    (hcheck : triangleCheck u v p) : rvec 128 p ∈ K := by
  rcases hcheck with ⟨hd,ha,hb,hs⟩
  apply triangle_mem hc h0 hu hv
  · rw [cross_rvec]
    exact div_pos (by exact_mod_cast hd) (by norm_num)
  · rw [cross_rvec]
    exact div_nonneg (by exact_mod_cast ha) (by norm_num)
  · rw [cross_rvec]
    exact div_nonneg (by exact_mod_cast hb) (by norm_num)
  · rw [cross_rvec, cross_rvec, cross_rvec]
    have hcast : (100000000:ℝ)*((crossInt p v:ℝ)+(crossInt u p:ℝ)) ≤
        128*(crossInt u v:ℝ) := by exact_mod_cast hs
    norm_num
    linarith

lemma corner_member (b : Fin 4) (r : Fin 280) (hp : lower b r < upper b r)
    (c : Fin 4) : rvec 128 (cornerInt b r c) ∈ body b := by
  apply grid_triangle_member (convex_convexHull _ _) (body_zero b)
    (u := verticesInt b ((boxRow b r).edge c))
    (v := verticesInt b (nextVertex ((boxRow b r).edge c)))
  · exact subset_convexHull ℝ _ ⟨(boxRow b r).edge c,rfl⟩
  · exact subset_convexHull ℝ _ ⟨nextVertex ((boxRow b r).edge c),rfl⟩
  · exact (boxes_checked b r).2 hp c

lemma row_rectangle_subset (b : Fin 4) (r : Fin 280)
    (hp : lower b r < upper b r) :
    Icc (rectLo (lower b) r) (rectHi (upper b) r) ⊆ body b := by
  have hlt : (lower b r:ℝ)/128 < (upper b r:ℝ)/128 := by
    apply div_lt_div_of_pos_right (by exact_mod_cast hp) (by norm_num)
  apply rectangle_subset (K := body b) (convex_convexHull ℝ (range (vertex b)))
    (by linarith)
    hlt
  · simpa [body, rvec, cornerInt, rectLo, rectHi] using corner_member b r hp 0
  · simpa [body, rvec, cornerInt, rectLo, rectHi] using corner_member b r hp 1
  · simpa [body, rvec, cornerInt, rectLo, rectHi] using corner_member b r hp 2
  · simpa [body, rvec, cornerInt, rectLo, rectHi] using corner_member b r hp 3

lemma row_subset (b : Fin 4) (r : Fin 280) : rect (lower b) (upper b) r ⊆ body b := by
  by_cases hp : lower b r < upper b r
  · exact (openBox_subset_Icc _ _).trans (row_rectangle_subset b r hp)
  · intro x hx
    have hh := hx 1 (mem_univ 1)
    change (lower b r:ℝ)/128 < x 1 ∧ x 1 < (upper b r:ℝ)/128 at hh
    have hle : (upper b r:ℝ) ≤ (lower b r:ℝ) := by exact_mod_cast le_of_not_gt hp
    exfalso
    linarith

lemma body_interior (b : Fin 4) : (interior (body b)).Nonempty := by
  apply interior_nonempty_of_rectangle
    (a := ((140:ℝ)-140)/128) (b := ((140:ℝ)-139)/128)
    (c := (lower b 140:ℝ)/128) (d := (upper b 140:ℝ)/128)
  · norm_num
  · apply div_lt_div_of_pos_right (by exact_mod_cast center_row_positive b) (by norm_num)
  · exact row_rectangle_subset b 140 (center_row_positive b)

lemma body_volume_lower (b : Fin 4) :
    ENNReal.ofReal ((areaNumerator b:ℝ)/16384) ≤ volume (body b) := by
  exact rectangles_lower_bound (lower b) (upper b) (areaNumerator b)
    (fun r => (boxes_checked b r).1) (area_sum_checked b) (row_subset b)

lemma pairing_vertices_eq (a b c d : Fin 16) :
    pairing (vertex 0 a) (vertex 1 b) (vertex 2 c) (vertex 3 d) =
      (intPairing a b c d:ℝ)/100000000^3 := by
  simp only [pairing, cubic4, vertex, rvec, Matrix.cons_val_zero,
    Matrix.cons_val_one, intPairing, intCubic4, Int.cast_add, Int.cast_mul]
  ring

lemma pairing_vertices (a b c d : Fin 16) :
    pairing (vertex 0 a) (vertex 1 b) (vertex 2 c) (vertex 3 d) ≤ 4 := by
  rw [pairing_vertices_eq]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 100000000^3)).mpr
  exact_mod_cast vertices_int_polarity a b c d

lemma body_polarity {a b c d : E} (ha : a ∈ body 0) (hb : b ∈ body 1)
    (hc : c ∈ body 2) (hd : d ∈ body 3) : pairing a b c d ≤ 4 := by
  apply pairing_bound_hulls ?_ a ha b hb c hc d hd
  rintro a ⟨i,rfl⟩ b ⟨j,rfl⟩ c ⟨k,rfl⟩ d ⟨l,rfl⟩
  exact pairing_vertices i j k l

lemma bodies_symmetric_convex (b : Fin 4) :
    OMA.S_arxiv_2203_14815.SymmetricConvexBody (body b) := by
  refine ⟨(finite_range (vertex b)).isCompact_convexHull ℝ,
    convex_convexHull _ _, body_interior b, ?_⟩
  exact hull_neg (vertex b) (fun i => ⟨symmIndex b i,vertex_symmetry b i⟩)

lemma target_pairing (x : Fin 4 → E) :
    OMA.S_arxiv_2203_14815.elementaryPairing 3 x = pairing (x 0) (x 1) (x 2) (x 3) := by
  have hp : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
      {{0,1,2},{0,1,3},{0,2,3},{1,2,3}} := by decide
  have h0 : ({0,1,2} : Finset (Fin 4)) ∉
      ({{0,1,3},{0,2,3},{1,2,3}} : Finset (Finset (Fin 4))) := by decide
  have h1 : ({0,1,3} : Finset (Fin 4)) ∉
      ({{0,2,3},{1,2,3}} : Finset (Finset (Fin 4))) := by decide
  have h2 : ({0,2,3} : Finset (Fin 4)) ≠ {1,2,3} := by decide
  simp [OMA.S_arxiv_2203_14815.elementaryPairing, hp, pairing, cubic4,
    Fin.sum_univ_succ,Finset.sum_insert,Finset.prod_insert,h0,h1,h2] <;> ring

lemma target_ball : OMA.S_arxiv_2203_14815.lpUnitBall 2 3 = ball3 := by
  ext x
  simp [OMA.S_arxiv_2203_14815.lpUnitBall, ball3, Fin.sum_univ_succ]

lemma areas_nonnegative (b : Fin 4) : 0 ≤ (areaNumerator b:ℝ)/16384 := by
  fin_cases b <;> norm_num [areaNumerator]

lemma strict_volume_comparison :
    ENNReal.ofReal (71/20:ℝ)^4 < ∏ b : Fin 4, ENNReal.ofReal ((areaNumerator b:ℝ)/16384) := by
  rw [← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_prod_of_nonneg (fun b _ => areas_nonnegative b)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by
    norm_num [areaNumerator, Fin.prod_univ_succ])).mpr
  norm_num [areaNumerator, Fin.prod_univ_succ]


end JSantalo
open JSantalo

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2203_14815.main) := by
  intro hmain
  have hpol : ∀ x : Fin 4 → E, (∀ i, x i ∈ body i) →
      OMA.S_arxiv_2203_14815.elementaryPairing 3 x ≤ (Nat.choose 4 3:ℝ) := by
    intro x hx
    rw [target_pairing]
    norm_num
    exact body_polarity (hx 0) (hx 1) (hx 2) (hx 3)
  have ht := hmain 2 3 4 (by norm_num) (by norm_num) (by norm_num)
    body bodies_symmetric_convex hpol
  rw [target_ball] at ht
  have hprod : (∏ b : Fin 4, ENNReal.ofReal ((areaNumerator b:ℝ)/16384)) ≤
      ∏ b : Fin 4, volume (body b) :=
    Finset.prod_le_prod' (fun b _ => body_volume_lower b)
  have hball : volume ball3^4 ≤ ENNReal.ofReal (71/20:ℝ)^4 :=
    pow_le_pow_left' ball3_volume_upper 4
  exact strict_volume_comparison.not_ge (hprod.trans (ht.trans hball))
