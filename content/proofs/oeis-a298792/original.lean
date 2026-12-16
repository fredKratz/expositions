import OMAStatements.S_oeis_a298792
import Mathlib

/-!
Proof of the conjectured formulas for A298792.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + L (k + j). A Boolean
checker, evaluated by the kernel, verifies that every neighbour of a coded vertex has a code of
value at most one more, that every coded vertex other than the base vertex has a neighbour of value
exactly one less, and that codes are injective. So the ball of radius n is the image of the codes
of value at most n, and the coordination sequence is a sum of explicit quasi-linear counts. Each
conjectured identity then follows from finitely many cases checked by the kernel.
-/

namespace GalCert

/-- A target code given by affine forms in two free variables `k1 j1`. -/
structure Tgt where
  r : ℕ
  b : ℕ
  ka : ℕ
  kb : ℕ
  kc : ℕ
  ja : ℕ
  jb : ℕ
  jc : ℕ
  e : ℕ

def Tgt.dflt : Tgt := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A rule: `s b e` is a target in the same region at base `b` (offsets derived by the checker),
`f t` an explicit target. -/
inductive Rule where
  | s (b e : ℕ)
  | f (t : Tgt)

structure Base (m : ℕ) where
  x : ℤ
  y : ℤ
  i : Fin m
  v : ℕ
  out : List (List Rule)
  pred : List Rule

structure Region (m : ℕ) where
  kind : ℕ
  Tx : ℤ
  Ty : ℤ
  Ux : ℤ
  Uy : ℤ
  tests : List (ℤ × ℤ × ℤ)
  px : ℤ
  py : ℤ
  pc : ℤ
  pM : ℤ
  qx : ℤ
  qy : ℤ
  qc : ℤ
  qM : ℤ
  bases : List (Base m)
  LT : ℕ
  LU : ℕ

structure Cfg (m : ℕ) where
  adj : Fin m → List (ℤ × ℤ × Fin m)
  x0 : ℤ × ℤ × Fin m
  L : ℕ
  regs : List (Region m)
  certs : List (List (List (Bool × ℕ × ℕ)))
  r0 : ℕ
  b0 : ℕ

variable {m : ℕ} [NeZero m]

def Base.dflt : Base m := ⟨0, 0, 0, 0, [], []⟩
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, [], 0, 0⟩
def edflt : ℤ × ℤ × Fin m := (0, 0, 0)

def nbrs (adj : Fin m → List (ℤ × ℤ × Fin m)) (v : ℤ × ℤ × Fin m) : Finset (ℤ × ℤ × Fin m) :=
  ((adj v.2.2).map (fun d => (v.1 + d.1, v.2.1 + d.2.1, d.2.2))).toFinset

def ball (adj : Fin m → List (ℤ × ℤ × Fin m)) (x0 : ℤ × ℤ × Fin m) : ℕ → Finset (ℤ × ℤ × Fin m)
  | 0 => {x0}
  | n + 1 => ball adj x0 n ∪ (ball adj x0 n).biUnion (nbrs adj)

def sh (p d : ℤ × ℤ × Fin m) : ℤ × ℤ × Fin m := (p.1 + d.1, p.2.1 + d.2.1, d.2.2)

namespace Cfg
variable (C : Cfg m)

def reg (r : ℕ) : Region m := C.regs.getD r Region.dflt
def bas (r b : ℕ) : Base m := (C.reg r).bases.getD b Base.dflt

def dec (r b k j : ℕ) : ℤ × ℤ × Fin m :=
  ((C.bas r b).x + (k : ℤ) * (C.reg r).Tx + (j : ℤ) * (C.reg r).Ux,
   (C.bas r b).y + (k : ℤ) * (C.reg r).Ty + (j : ℤ) * (C.reg r).Uy, (C.bas r b).i)

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + (C.reg r).LT * k + (C.reg r).LU * j

def Valid (r b k j : ℕ) : Prop :=
  r < C.regs.length ∧ b < (C.reg r).bases.length ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
    (2 ≤ (C.reg r).kind ∨ j = 0)

def ncases (kind : ℕ) : ℕ := if kind = 0 then 1 else if kind = 1 then 2 else 4

/-- Closure/Lipschitz rule check for source base `B` in region `R`, edge `d`, case `(kk, jj)`. -/
def okOut (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux = B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy = B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (B'.i = d.2.2) &&
  decide (R'.LT * t.ka + R'.LU * t.ja ≤ R.LT * kk) && decide (R'.LT * t.kb + R'.LU * t.jb ≤ R.LU * jj) &&
  decide (B'.v + R'.LT * t.kc + R'.LU * t.jc ≤ B.v + R.LT * kk + R.LU * jj + 1)

/-- Descending rule check: the target code is a neighbour one step closer. -/
def okPred (R : Region m) (B : Base m) (kk jj : ℕ) (t : Tgt) : Bool :=
  let R' := C.reg t.r
  let B' := C.bas t.r t.b
  let d := (C.adj B'.i).getD t.e edflt
  decide (t.r < C.regs.length) && decide (t.b < R'.bases.length) &&
  decide (t.e < (C.adj B'.i).length) &&
  (decide (1 ≤ R'.kind) || (t.ka == 0 && t.kb == 0 && t.kc == 0)) &&
  (decide (2 ≤ R'.kind) || (t.ja == 0 && t.jb == 0 && t.jc == 0)) &&
  decide ((t.ka : ℤ) * R'.Tx + (t.ja : ℤ) * R'.Ux = (kk : ℤ) * R.Tx) &&
  decide ((t.kb : ℤ) * R'.Tx + (t.jb : ℤ) * R'.Ux = (jj : ℤ) * R.Ux) &&
  decide (B'.x + (t.kc : ℤ) * R'.Tx + (t.jc : ℤ) * R'.Ux + d.1 = B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux) &&
  decide ((t.ka : ℤ) * R'.Ty + (t.ja : ℤ) * R'.Uy = (kk : ℤ) * R.Ty) &&
  decide ((t.kb : ℤ) * R'.Ty + (t.jb : ℤ) * R'.Uy = (jj : ℤ) * R.Uy) &&
  decide (B'.y + (t.kc : ℤ) * R'.Ty + (t.jc : ℤ) * R'.Uy + d.2.1 = B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy) &&
  decide (d.2.2 = B.i) &&
  decide (R'.LT * t.ka + R'.LU * t.ja = R.LT * kk) && decide (R'.LT * t.kb + R'.LU * t.jb = R.LU * jj) &&
  decide (B'.v + R'.LT * t.kc + R'.LU * t.jc + 1 = B.v + R.LT * kk + R.LU * jj)

def tst (f : ℤ × ℤ × ℤ) (x y : ℤ) : Prop := f.2.2 ≤ f.1 * x + f.2.1 * y

/-- Zone membership of a base, and invariance of the zone under the region's translations. -/
def okZone (R : Region m) (B : Base m) : Bool :=
  R.tests.all (fun f => decide (f.2.2 ≤ f.1 * B.x + f.2.1 * B.y) &&
    (decide (R.kind = 0) || decide (0 ≤ f.1 * R.Tx + f.2.1 * R.Ty)) &&
    (decide (R.kind ≤ 1) || decide (0 ≤ f.1 * R.Ux + f.2.1 * R.Uy)))

def okCoord (R : Region m) (B : Base m) : Bool :=
  (decide (R.kind = 0) ||
    (decide (R.pc ≤ R.px * B.x + R.py * B.y) && decide (R.px * B.x + R.py * B.y < R.pc + R.pM))) &&
  (decide (R.kind ≤ 1) ||
    (decide (R.qc ≤ R.qx * B.x + R.qy * B.y) && decide (R.qx * B.x + R.qy * B.y < R.qc + R.qM)))

def okRegCoord (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.pM) && decide (R.px * R.Tx + R.py * R.Ty = R.pM))) &&
  (decide (R.kind ≤ 1) || (decide (R.px * R.Ux + R.py * R.Uy = 0) && decide (0 < R.qM) &&
    decide (R.qx * R.Ux + R.qy * R.Uy = R.qM) && decide (R.qx * R.Tx + R.qy * R.Ty = 0)))

/-- Offsets `(kc, jc)` with `kc T + jc U = (dx, dy)` in region `R`, read off by the coordinate functionals. -/
def offs (R : Region m) (dx dy : ℤ) : ℕ × ℕ :=
  (if R.kind = 0 then 0 else ((R.px * dx + R.py * dy) / R.pM).toNat,
   if R.kind ≤ 1 then 0 else ((R.qx * dx + R.qy * dy) / R.qM).toNat)

def expOut (r : ℕ) (R : Region m) (B : Base m) (d : ℤ × ℤ × Fin m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let o := offs R (B.x + d.1 + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x)
      (B.y + d.2.1 + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def expPred (r : ℕ) (R : Region m) (B : Base m) (kk jj : ℕ) : Rule → Tgt
  | .f t => t
  | .s b e =>
    let B' := R.bases.getD b Base.dflt
    let d := (C.adj B'.i).getD e edflt
    let o := offs R (B.x + (kk : ℤ) * R.Tx + (jj : ℤ) * R.Ux - B'.x - d.1)
      (B.y + (kk : ℤ) * R.Ty + (jj : ℤ) * R.Uy - B'.y - d.2.1)
    ⟨r, b, kk, 0, o.1, 0, jj, o.2, e⟩

def ci (k j : ℕ) : ℕ := (if k = 0 then 0 else 1) + (if j = 0 then 0 else 2)
def kkOf (c : ℕ) : ℕ := c % 2
def jjOf (c : ℕ) : ℕ := c / 2

def okBase (r b : ℕ) : Bool :=
  let R := C.reg r
  let B := C.bas r b
  okZone R B && okCoord R B && decide (R.kind ≤ 2) &&
  (!decide (B.v = 0) || decide (C.dec r b 0 0 = C.x0)) &&
  (List.range (C.adj B.i).length).all (fun e => (List.range (ncases R.kind)).all (fun c =>
    C.okOut R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c)
      (expOut r R B ((C.adj B.i).getD e edflt) (kkOf c) (jjOf c) ((B.out.getD e []).getD c (.f Tgt.dflt))))) &&
  (List.range (ncases R.kind)).all (fun c =>
    (decide (kkOf c = 0 ∧ jjOf c = 0 ∧ B.v = 0)) ||
      C.okPred R B (kkOf c) (jjOf c) (C.expPred r R B (kkOf c) (jjOf c) (B.pred.getD c (.f Tgt.dflt)))) &&
  (List.range R.bases.length).all (fun b2 =>
    decide (b2 = b) || !(decide ((C.bas r b2).x = B.x ∧ (C.bas r b2).y = B.y ∧ (C.bas r b2).i = B.i)))

def testOf (r : ℕ) (s : Bool) (r2 idx : ℕ) : ℤ × ℤ × ℤ :=
  (C.reg (if s then r2 else r)).tests.getD idx (0, 0, 0)

def okCert (r1 r2 : ℕ) (l : List (Bool × ℕ × ℕ)) : Bool :=
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).1)).sum = 0) &&
  decide ((l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.1)).sum = 0) &&
  decide (0 < (l.map (fun t => (t.2.2 : ℤ) * (C.testOf r1 t.1 r2 t.2.1).2.2)).sum)

def hasCert (r1 r2 : ℕ) : Bool :=
  C.okCert r1 r2 ((C.certs.getD r1 []).getD r2 [])

/-- Step lengths: positive and dividing the global period `L`. -/
def okSteps (L : ℕ) (R : Region m) : Bool :=
  (decide (R.kind = 0) || (decide (0 < R.LT) && decide (L % R.LT = 0))) &&
  (decide (R.kind ≤ 1) || (decide (0 < R.LU) && decide (L % R.LU = 0)))

def check : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0) &&
  (List.range C.regs.length).all (fun r => okRegCoord (C.reg r) &&
    (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)) &&
  (List.range C.regs.length).all (fun r1 => (List.range C.regs.length).all (fun r2 =>
    decide (r1 = r2) || C.hasCert r1 r2)) &&
  (List.range C.regs.length).all (fun r => okSteps C.L (C.reg r))

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] (C : Cfg m)

theorem all_range {p : ℕ → Bool} {n : ℕ} (h : (List.range n).all p = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem kk_ci (k j : ℕ) : kkOf (ci k j) = if k = 0 then 0 else 1 := by
  unfold kkOf ci; split_ifs <;> simp_all

theorem jj_ci (k j : ℕ) : jjOf (ci k j) = if j = 0 then 0 else 1 := by
  unfold jjOf ci; split_ifs <;> simp_all

theorem ci_lt {K k j : ℕ} (hK : K ≤ 2) (h1 : 1 ≤ K ∨ k = 0) (h2 : 2 ≤ K ∨ j = 0) :
    ci k j < ncases K := by
  unfold ci ncases; split_ifs <;> omega

theorem kk_eq (k : ℕ) : ((k : ℤ)) = ((if k = 0 then 0 else 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) +
    ((if k = 0 then 0 else 1 : ℕ) : ℤ) := by
  split_ifs with h
  · simp [h]
  · have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr h
    push_cast [Nat.cast_sub this]; ring

theorem kk_eqN (k : ℕ) : k = (if k = 0 then 0 else 1) * (k - 1) + (if k = 0 then 0 else 1) := by
  split_ifs with h <;> omega

theorem aff_le {vB vB' LT LU LT' LU' ka kb kc ja jb jc kk jj K1 J1 : ℕ}
    (h1 : LT' * ka + LU' * ja ≤ LT * kk) (h2 : LT' * kb + LU' * jb ≤ LU * jj)
    (h3 : vB' + LT' * kc + LU' * jc ≤ vB + LT * kk + LU * jj + 1) :
    vB' + LT' * (ka * K1 + kb * J1 + kc) + LU' * (ja * K1 + jb * J1 + jc) ≤
      vB + LT * (kk * K1 + kk) + LU * (jj * J1 + jj) + 1 := by
  have e1 : vB' + LT' * (ka * K1 + kb * J1 + kc) + LU' * (ja * K1 + jb * J1 + jc) =
      (vB' + LT' * kc + LU' * jc) + K1 * (LT' * ka + LU' * ja) + J1 * (LT' * kb + LU' * jb) := by ring
  have e2 : vB + LT * (kk * K1 + kk) + LU * (jj * J1 + jj) + 1 =
      (vB + LT * kk + LU * jj + 1) + K1 * (LT * kk) + J1 * (LU * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' LT LU LT' LU' ka kb kc ja jb jc kk jj K1 J1 : ℕ}
    (h1 : LT' * ka + LU' * ja = LT * kk) (h2 : LT' * kb + LU' * jb = LU * jj)
    (h3 : vB' + LT' * kc + LU' * jc + 1 = vB + LT * kk + LU * jj) :
    vB' + LT' * (ka * K1 + kb * J1 + kc) + LU' * (ja * K1 + jb * J1 + jc) + 1 =
      vB + LT * (kk * K1 + kk) + LU * (jj * J1 + jj) := by
  have e1 : vB' + LT' * (ka * K1 + kb * J1 + kc) + LU' * (ja * K1 + jb * J1 + jc) + 1 =
      (vB' + LT' * kc + LU' * jc + 1) + K1 * (LT' * ka + LU' * ja) + J1 * (LT' * kb + LU' * jb) := by ring
  have e2 : vB + LT * (kk * K1 + kk) + LU * (jj * J1 + jj) =
      (vB + LT * kk + LU * jj) + K1 * (LT * kk) + J1 * (LU * jj) := by ring
  rw [e1, e2, h1, h2, h3]

structure Facts (C : Cfg m) : Prop where
  Lpos : 0 < C.L
  r0 : C.r0 < C.regs.length
  b0 : C.b0 < (C.reg C.r0).bases.length
  v0 : (C.bas C.r0 C.b0).v = 0
  d0 : C.dec C.r0 C.b0 0 0 = C.x0
  reg : ∀ r < C.regs.length, okRegCoord (C.reg r) = true
  base : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, C.okBase r b = true
  cert : ∀ r1 < C.regs.length, ∀ r2 < C.regs.length, r1 ≠ r2 → C.hasCert r1 r2 = true
  steps : ∀ r < C.regs.length, okSteps C.L (C.reg r) = true

theorem facts (hc : C.check = true) : Facts C := by
  unfold check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_, fun r hr => all_range h8 hr⟩
  · intro r hr
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact this.1
  · intro r hr b hb
    have := all_range h6 hr
    simp only [Bool.and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hne

section
variable {C}

def StepsOK (C : Cfg m) : Prop :=
  ∀ r, (1 ≤ (C.reg r).kind → 0 < (C.reg r).LT ∧ (C.reg r).LT ∣ C.L) ∧
    (2 ≤ (C.reg r).kind → 0 < (C.reg r).LU ∧ (C.reg r).LU ∣ C.L)

theorem steps_all (hc : C.check = true) : StepsOK C := by
  have F := facts C hc
  intro r
  rcases Nat.lt_or_ge r C.regs.length with hr | hr
  · have h := F.steps r hr
    unfold okSteps at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · rcases h1 with h1 | h1
      · omega
      · exact ⟨h1.1, Nat.dvd_of_mod_eq_zero h1.2⟩
    · rcases h2 with h2 | h2
      · omega
      · exact ⟨h2.1, Nat.dvd_of_mod_eq_zero h2.2⟩
  · have e : C.reg r = Region.dflt := by
      unfold reg; rw [List.getD_eq_default _ _ (by omega)]
    rw [e]
    refine ⟨fun hk => ?_, fun hk => ?_⟩ <;> simp [Region.dflt] at hk


theorem okBase_parts {r b : ℕ} (h : C.okBase r b = true) :
    okZone (C.reg r) (C.bas r b) = true ∧ okCoord (C.reg r) (C.bas r b) = true ∧ (C.reg r).kind ≤ 2 ∧
    ((C.bas r b).v = 0 → C.dec r b 0 0 = C.x0) ∧
    (∀ e < (C.adj (C.bas r b).i).length, ∀ c < ncases (C.reg r).kind,
      C.okOut (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
        (expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf c) (jjOf c)
          (((C.bas r b).out.getD e []).getD c (.f Tgt.dflt))) = true) ∧
    (∀ c < ncases (C.reg r).kind, (kkOf c = 0 ∧ jjOf c = 0 ∧ (C.bas r b).v = 0) ∨
      C.okPred (C.reg r) (C.bas r b) (kkOf c) (jjOf c)
        (C.expPred r (C.reg r) (C.bas r b) (kkOf c) (jjOf c) ((C.bas r b).pred.getD c (.f Tgt.dflt))) = true) ∧
    (∀ b2 < (C.reg r).bases.length, (C.bas r b2).x = (C.bas r b).x → (C.bas r b2).y = (C.bas r b).y →
      (C.bas r b2).i = (C.bas r b).i → b2 = b) := by
  unfold okBase at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨hz, hco⟩, hk⟩, h0⟩, ho⟩, hp⟩, hd⟩ := h
  refine ⟨hz, hco, hk, ?_, ?_, ?_, ?_⟩
  · intro hv; rcases h0 with h0 | h0
    · exact absurd hv h0
    · exact h0
  · intro e he c hc
    exact all_range (all_range ho he) hc
  · intro c hc
    have := all_range hp hc
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this
  · intro b2 hb2 hx hy hi
    have := all_range hd hb2
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact h
    · exact absurd ⟨hx, hy, hi⟩ h

theorem out_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) {e : ℕ}
    (he : e < (C.adj (C.bas r b).i).length) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧
      C.dec r' b' k' j' = sh (C.dec r b k j) ((C.adj (C.bas r b).i).getD e edflt) ∧
      C.val r' b' k' j' ≤ C.val r b k j + 1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, ho, -, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := ho e he (ci k j) hci
  set t := expOut r (C.reg r) (C.bas r b) ((C.adj (C.bas r b).i).getD e edflt) (kkOf (ci k j))
    (jjOf (ci k j)) (((C.bas r b).out.getD e []).getD (ci k j) (.f Tgt.dflt))
  set d := (C.adj (C.bas r b).i).getD e edflt
  rw [kk_ci, jj_ci] at h
  unfold okOut at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eq k
    have ej := kk_eq j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold dec sh
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
    · simp only
      push_cast
      rw [ek, ej]
      linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
    · exact hi
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_le (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this

theorem pred_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (hpos : 0 < C.val r b k j) :
    ∃ r' b' k' j', C.Valid r' b' k' j' ∧ C.val r' b' k' j' + 1 = C.val r b k j ∧
      C.dec r b k j ∈ nbrs C.adj (C.dec r' b' k' j') := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨-, -, hK, -, -, hp, -⟩ := okBase_parts (F.base r hr b hb)
  have hci := ci_lt hK hk1 hj1
  have h := hp (ci k j) hci
  set t := C.expPred r (C.reg r) (C.bas r b) (kkOf (ci k j)) (jjOf (ci k j))
    ((C.bas r b).pred.getD (ci k j) (.f Tgt.dflt))
  rw [kk_ci, jj_ci] at h
  rcases h with ⟨h1, h2, h3⟩ | h
  · exfalso
    unfold val at hpos
    split_ifs at h1 h2 with hk0 hj0 <;> simp_all
  unfold okPred at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr', hb'⟩, he⟩, hK1⟩, hK2⟩, ex1⟩, ex2⟩, ex3⟩, ey1⟩, ey2⟩, ey3⟩, hi⟩, hv1⟩, hv2⟩, hv3⟩ := h
  refine ⟨t.r, t.b, t.ka * (k - 1) + t.kb * (j - 1) + t.kc, t.ja * (k - 1) + t.jb * (j - 1) + t.jc,
    ⟨hr', hb', ?_, ?_⟩, ?_, ?_⟩
  · obtain h | h := hK1
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · obtain h | h := hK2
    · exact Or.inl h
    · right; rw [h.1.1, h.1.2, h.2]; simp
  · have ek := kk_eqN k
    have ej := kk_eqN j
    set kk := (if k = 0 then 0 else 1 : ℕ)
    set jj := (if j = 0 then 0 else 1 : ℕ)
    unfold val
    have := aff_eq (K1 := k - 1) (J1 := j - 1) hv1 hv2 hv3
    rw [← ek, ← ej] at this
    exact this
  · unfold nbrs
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(C.adj (C.bas t.r t.b).i).getD t.e edflt, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    · have ek := kk_eq k
      have ej := kk_eq j
      set kk := (if k = 0 then 0 else 1 : ℕ)
      set jj := (if j = 0 then 0 else 1 : ℕ)
      unfold dec
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ex3 + ((k - 1 : ℕ) : ℤ) * ex1 + ((j - 1 : ℕ) : ℤ) * ex2
      · simp only
        push_cast
        rw [ek, ej]
        linear_combination ey3 + ((k - 1 : ℕ) : ℤ) * ey1 + ((j - 1 : ℕ) : ℤ) * ey2
      · exact hi

end
end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem zone_sound (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j) :
    ∀ f ∈ (C.reg r).tests, f.2.2 ≤ f.1 * (C.dec r b k j).1 + f.2.1 * (C.dec r b k j).2.1 := by
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  have F := facts C hc
  obtain ⟨hz, -, -, -, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  intro f hf
  unfold okZone at hz
  rw [List.all_eq_true] at hz
  have h := hz f hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have t1 : 0 ≤ (k : ℤ) * (f.1 * (C.reg r).Tx + f.2.1 * (C.reg r).Ty) := by
    rcases h1 with h1 | h1
    · rcases hk1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h1
  have t2 : 0 ≤ (j : ℤ) * (f.1 * (C.reg r).Ux + f.2.1 * (C.reg r).Uy) := by
    rcases h2 with h2 | h2
    · rcases hj1 with h | h
      · omega
      · simp [h]
    · exact mul_nonneg (by positivity) h2
  unfold dec
  linarith

theorem cert_sum (x y : ℤ) (l : List (Bool × ℕ × ℕ)) (tf : Bool → ℕ → ℤ × ℤ × ℤ)
    (h : ∀ t ∈ l, (tf t.1 t.2.1).2.2 ≤ (tf t.1 t.2.1).1 * x + (tf t.1 t.2.1).2.1 * y) :
    (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.2)).sum ≤
      x * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).1)).sum +
      y * (l.map (fun t => (t.2.2 : ℤ) * (tf t.1 t.2.1).2.1)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := h a (List.mem_cons_self ..)
    have hl := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have : (a.2.2 : ℤ) * (tf a.1 a.2.1).2.2 ≤ (a.2.2 : ℤ) * ((tf a.1 a.2.1).1 * x + (tf a.1 a.2.1).2.1 * y) :=
      mul_le_mul_of_nonneg_left ha (by positivity)
    nlinarith [this, hl]

theorem getD_test {l : List (ℤ × ℤ × ℤ)} {x y : ℤ}
    (h : ∀ f ∈ l, f.2.2 ≤ f.1 * x + f.2.1 * y) (i : ℕ) :
    (l.getD i (0, 0, 0)).2.2 ≤ (l.getD i (0, 0, 0)).1 * x + (l.getD i (0, 0, 0)).2.1 * y := by
  rcases lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simp

theorem no_two_zones (hc : C.check = true) {r1 r2 : ℕ} (h1 : r1 < C.regs.length)
    (h2 : r2 < C.regs.length) (hne : r1 ≠ r2) (x y : ℤ)
    (z1 : ∀ f ∈ (C.reg r1).tests, f.2.2 ≤ f.1 * x + f.2.1 * y)
    (z2 : ∀ f ∈ (C.reg r2).tests, f.2.2 ≤ f.1 * x + f.2.1 * y) : False := by
  have F := facts C hc
  have hh := F.cert r1 h1 r2 h2 hne
  unfold hasCert okCert at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨s1, s2⟩, s3⟩ := hh
  set c2 := (C.certs.getD r1 []).getD r2 []
  have := cert_sum x y c2 (fun s i => C.testOf r1 s r2 i) (by
    intro t _
    unfold testOf
    split_ifs
    · exact getD_test z2 _
    · exact getD_test z1 _)
  beta_reduce at this
  rw [s1, s2] at this
  linarith

theorem coord_unique {a a' c M : ℤ} {k k' : ℕ} (hM : 0 < M) (ha : c ≤ a) (ha' : a < c + M)
    (hb : c ≤ a') (hb' : a' < c + M) (h : a + k * M = a' + k' * M) : k = k' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hl
    nlinarith
  · have : (k' : ℤ) + 1 ≤ k := by exact_mod_cast hl
    nlinarith

theorem dec_inj (hc : C.check = true) {r b k j r' b' k' j' : ℕ} (hv : C.Valid r b k j)
    (hv' : C.Valid r' b' k' j') (h : C.dec r b k j = C.dec r' b' k' j') :
    r = r' ∧ b = b' ∧ k = k' ∧ j = j' := by
  have F := facts C hc
  by_cases hr : r = r'
  · subst hr
    refine ⟨rfl, ?_⟩
    obtain ⟨hr, hb, hk1, hj1⟩ := hv
    obtain ⟨-, hb', hk1', hj1'⟩ := hv'
    obtain ⟨-, hco, hK, -, -, -, hd⟩ := okBase_parts (F.base r hr b hb)
    obtain ⟨-, hco', -, -, -, -, -⟩ := okBase_parts (F.base r hr b' hb')
    have hrc := F.reg r hr
    unfold okRegCoord at hrc
    unfold okCoord at hco hco'
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hrc hco hco'
    unfold dec at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hx, hy, hi⟩ := h
    have hkk : k = k' := by
      rcases hrc.1 with h0 | ⟨hM, hT⟩
      · rcases hk1 with h | h
        · omega
        · rcases hk1' with h' | h'
          · omega
          · omega
      · rcases hco.1 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.1 with h0 | ⟨q1, q2⟩
        · omega
        have hU : (j : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) =
            (j' : ℤ) * ((C.reg r).px * (C.reg r).Ux + (C.reg r).py * (C.reg r).Uy) := by
          rcases hrc.2 with h2 | ⟨⟨⟨hU0, -⟩, -⟩, -⟩
          · rcases hj1 with h | h
            · omega
            rcases hj1' with h' | h'
            · omega
            simp [h, h']
          · rw [hU0]; simp
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hT]
        have := congrArg (fun z => (C.reg r).px * z) hx
        have h2 := congrArg (fun z => (C.reg r).py * z) hy
        linear_combination this + h2 - hU
    subst hkk
    have hjj : j = j' := by
      rcases hrc.2 with h0 | ⟨⟨⟨hU0, hM⟩, hQ⟩, hT0⟩
      · rcases hj1 with h | h
        · omega
        · rcases hj1' with h' | h'
          · omega
          · omega
      · rcases hco.2 with h0 | ⟨p1, p2⟩
        · omega
        rcases hco'.2 with h0 | ⟨q1, q2⟩
        · omega
        refine coord_unique hM p1 p2 q1 q2 ?_
        rw [← hQ]
        have := congrArg (fun z => (C.reg r).qx * z) hx
        have h2 := congrArg (fun z => (C.reg r).qy * z) hy
        linear_combination this + h2 - (k : ℤ) * hT0 + (k : ℤ) * hT0
    subst hjj
    refine ⟨?_, rfl, rfl⟩
    exact (hd b' hb' (by linarith) (by linarith) hi.symm).symm
  · exfalso
    have z1 := zone_sound hc hv
    have z2 := zone_sound hc hv'
    rw [← h] at z2
    exact no_two_zones hc hv.1 hv'.1 hr _ _ z1 z2

theorem val_zero (hc : C.check = true) {r b k j : ℕ} (hv : C.Valid r b k j)
    (h0 : C.val r b k j = 0) : C.dec r b k j = C.x0 := by
  have F := facts C hc
  obtain ⟨hr, hb, hk1, hj1⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  have S := steps_all hc r
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hk : k = 0 := by
    rcases hk1 with h | h
    · have hp := (S.1 h).1
      rcases Nat.eq_zero_or_pos k with h' | h'
      · exact h'
      · exfalso; have := Nat.mul_pos hp h'; omega
    · exact h
  have hj : j = 0 := by
    rcases hj1 with h | h
    · have hp := (S.2 h).1
      rcases Nat.eq_zero_or_pos j with h' | h'
      · exact h'
      · exfalso; have := Nat.mul_pos hp h'; omega
    · exact h
  subst hk hj
  exact hz hv0

theorem mem_nbrs {adj : Fin m → List (ℤ × ℤ × Fin m)} {x y : ℤ × ℤ × Fin m} :
    y ∈ nbrs adj x ↔ ∃ e < (adj x.2.2).length, y = sh x ((adj x.2.2).getD e edflt) := by
  unfold nbrs sh
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hd
    exact ⟨e, he, by rw [List.getD_eq_getElem _ _ he]⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, by rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he, rfl⟩

theorem ball_iff (hc : C.check = true) (n : ℕ) (x : ℤ × ℤ × Fin m) :
    x ∈ ball C.adj C.x0 n ↔ ∃ r b k j, C.Valid r b k j ∧ C.val r b k j ≤ n ∧ C.dec r b k j = x := by
  have F := facts C hc
  induction n generalizing x with
  | zero =>
    simp only [ball, Finset.mem_singleton, Nat.le_zero]
    constructor
    · rintro rfl
      refine ⟨C.r0, C.b0, 0, 0, ⟨F.r0, F.b0, Or.inr rfl, Or.inr rfl⟩, ?_, F.d0⟩
      unfold val; rw [F.v0]; simp
    · rintro ⟨r, b, k, j, hv, h0, rfl⟩
      exact val_zero hc hv h0
  | succ n ih =>
    simp only [ball, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨z, hz, hxz⟩)
      · obtain ⟨r, b, k, j, hv, hle, hd⟩ := (ih x).mp h
        exact ⟨r, b, k, j, hv, by omega, hd⟩
      · obtain ⟨r, b, k, j, hv, hle, rfl⟩ := (ih z).mp hz
        obtain ⟨e, he, rfl⟩ := mem_nbrs.mp hxz
        have he' : e < (C.adj (C.bas r b).i).length := he
        obtain ⟨r', b', k', j', hv', hd', hval⟩ := out_sound hc hv he'
        exact ⟨r', b', k', j', hv', by omega, hd'⟩
    · rintro ⟨r, b, k, j, hv, hle, rfl⟩
      rcases Nat.lt_or_ge n (C.val r b k j) with hlt | hge
      · right
        obtain ⟨r', b', k', j', hv', hval, hmem⟩ := pred_sound hc hv (by omega)
        exact ⟨C.dec r' b' k' j', (ih _).mpr ⟨r', b', k', j', hv', by omega, rfl⟩, hmem⟩
      · left
        exact (ih _).mpr ⟨r, b, k, j, hv, hge, rfl⟩

end Cfg
end GalCert
namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m]

/-- Number of `(k, j)` with `a k + b j = N`, counted through `k ≤ N / a`. -/
def cnt (a b N : ℕ) : ℕ := ((List.range (N / a + 1)).filter (fun k => decide (b ∣ N - a * k))).length

theorem card_filter_range (p : ℕ → Prop) [DecidablePred p] (M : ℕ) :
    ((Finset.range M).filter p).card = ((List.range M).filter (fun k => decide (p k))).length := by
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]

theorem cnt_eq (a b N : ℕ) :
    cnt a b N = ((Finset.range (N / a + 1)).filter (fun k => b ∣ N - a * k)).card :=
  (card_filter_range _ _).symm

def pcard (C : Cfg m) (r b n : ℕ) : ℕ :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then 1 else 0)
  else if (C.reg r).kind = 1 then
    (if (C.bas r b).v ≤ n ∧ (C.reg r).LT ∣ (n - (C.bas r b).v) then 1 else 0)
  else if (C.bas r b).v ≤ n then cnt (C.reg r).LT (C.reg r).LU (n - (C.bas r b).v) else 0

def A (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

theorem emb_inj (r b : ℕ) : Function.Injective (fun p : ℕ × ℕ => (r, b, p.1, p.2)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.2.2.2

theorem emb_inj2 (r b a c N : ℕ) : Function.Injective (fun k : ℕ => (r, b, k, (N - a * k) / c)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact h.2.2.1

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.reg r).kind = 1 then
    (if (C.bas r b).v ≤ n ∧ (C.reg r).LT ∣ (n - (C.bas r b).v) then
      {(r, b, (n - (C.bas r b).v) / (C.reg r).LT, 0)} else ∅)
  else if (C.bas r b).v ≤ n then
    ((Finset.range ((n - (C.bas r b).v) / (C.reg r).LT + 1)).filter
      (fun k => (C.reg r).LU ∣ (n - (C.bas r b).v) - (C.reg r).LT * k)).map
      ⟨_, emb_inj2 r b (C.reg r).LT (C.reg r).LU (n - (C.bas r b).v)⟩
  else ∅

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

variable {C : Cfg m}

theorem mem_piece (hS : StepsOK C) {r b n r' b' k j : ℕ} :
    (r', b', k, j) ∈ C.piece r b n ↔ r' = r ∧ b' = b ∧ (1 ≤ (C.reg r).kind ∨ k = 0) ∧
      (2 ≤ (C.reg r).kind ∨ j = 0) ∧ C.val r b k j = n := by
  unfold piece val
  by_cases h0 : (C.reg r).kind = 0
  · simp only [h0, if_true]
    by_cases h1 : (C.bas r b).v = n
    · simp only [h1, if_true, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨rfl, rfl, Or.inr rfl, Or.inr rfl, by simp⟩
      · rintro ⟨rfl, rfl, hk, hj, hv⟩
        have hk' : k = 0 := by omega
        have hj' : j = 0 := by omega
        exact ⟨rfl, rfl, hk', hj'⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, hk, hj, hv⟩
      have hk' : k = 0 := by omega
      have hj' : j = 0 := by omega
      subst hk' hj'
      simp at hv
      exact h1 hv
  · simp only [h0, if_false]
    have ha : 0 < (C.reg r).LT := ((hS r).1 (by omega)).1
    by_cases h2 : (C.reg r).kind = 1
    · simp only [h2, if_true]
      by_cases h1 : (C.bas r b).v ≤ n ∧ (C.reg r).LT ∣ (n - (C.bas r b).v)
      · simp only [h1, and_self, if_true, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
          rw [Nat.mul_div_cancel' h1.2]; omega
        · rintro ⟨hr', hb', hk, hj, hv⟩
          subst r' b'
          have hj' : j = 0 := by omega
          subst hj'
          refine ⟨rfl, rfl, ?_, rfl⟩
          rw [show n - (C.bas r b).v = (C.reg r).LT * k by omega, Nat.mul_div_cancel_left _ ha]
      · simp only [h1, if_false, Finset.notMem_empty, false_iff]
        rintro ⟨rfl, rfl, -, hj, hv⟩
        have hj' : j = 0 := by omega
        subst hj'
        exact h1 ⟨by omega, ⟨k, by omega⟩⟩
    · simp only [h2, if_false]
      have hc : 0 < (C.reg r).LU := ((hS r).2 (by omega)).1
      by_cases h1 : (C.bas r b).v ≤ n
      · simp only [h1, if_true]
        rw [Finset.mem_map]
        constructor
        · rintro ⟨k', hk', he⟩
          rw [Finset.mem_filter, Finset.mem_range] at hk'
          simp only [Function.Embedding.coeFn_mk, Prod.mk.injEq] at he
          obtain ⟨hr', hb', rfl, rfl⟩ := he
          subst r' b'
          have hle : k' * (C.reg r).LT ≤ n - (C.bas r b).v := (Nat.le_div_iff_mul_le ha).mp (by omega)
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), ?_⟩
          rw [Nat.mul_div_cancel' hk'.2]
          rw [Nat.mul_comm] at hle
          omega
        · rintro ⟨hr', hb', -, -, hv⟩
          subst r' b'
          refine ⟨k, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            have hle : k ≤ (n - (C.bas r b).v) / (C.reg r).LT := (Nat.le_div_iff_mul_le ha).mpr (by rw [Nat.mul_comm]; omega)
            exact ⟨by omega, ⟨j, by omega⟩⟩
          · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
            show (n - (C.bas r b).v - (C.reg r).LT * k) / (C.reg r).LU = j
            rw [show n - (C.bas r b).v - (C.reg r).LT * k = (C.reg r).LU * j by omega, Nat.mul_div_cancel_left _ hc]
      · simp only [h1, if_false, Finset.notMem_empty, false_iff]
        rintro ⟨rfl, rfl, -, -, hv⟩
        exact h1 (by omega)

theorem mem_Sph (hS : StepsOK C) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hS).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hS).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hS : StepsOK C) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hS).mp h
  exact ⟨this.1, this.2.1⟩

theorem card_piece (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard
  split_ifs <;> simp [cnt_eq]

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_Sph (hS : StepsOK C) (n : ℕ) : (C.Sph n).card = C.A n := by
  unfold Sph A
  rw [Finset.card_biUnion, lsum_range]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_biUnion, lsum_range]
    · apply Finset.sum_congr rfl
      intro b _
      exact card_piece r b n
    · intro b1 _ b2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c h1 h2
      exact hne ((piece_fst hS h1).2.symm.trans (piece_fst hS h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hS h1).1.symm.trans (piece_fst hS h2).1)

theorem ball_mono (n : ℕ) : ball C.adj C.x0 n ⊆ ball C.adj C.x0 (n + 1) := by
  intro x hx
  simp only [ball, Finset.mem_union]
  exact Or.inl hx

theorem sphere_eq (hc : C.check = true) (n : ℕ) :
    ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n =
      (C.Sph (n + 1)).image (fun c => C.dec c.1 c.2.1 c.2.2.1 c.2.2.2) := by
  have F := facts C hc
  ext x
  rw [Finset.mem_sdiff, Finset.mem_image, ball_iff hc, ball_iff hc]
  constructor
  · rintro ⟨⟨r, b, k, j, hv, hle, rfl⟩, hn⟩
    refine ⟨(r, b, k, j), (mem_Sph (steps_all hc)).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph (steps_all hc)).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have F := facts C hc
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [sphere_eq hc, Finset.card_image_of_injOn, card_Sph (steps_all hc)]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph (steps_all hc)).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph (steps_all hc)).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem cnt_add {a b L : ℕ} (ha : 0 < a) (haL : a ∣ L) (N : ℕ) :
    cnt a b (N + L) = ((Finset.range (L / a)).filter (fun k => b ∣ N + L - a * k)).card + cnt a b N := by
  rw [cnt_eq, cnt_eq]
  have e : (N + L) / a + 1 = L / a + (N / a + 1) := by
    obtain ⟨q, rfl⟩ := haL
    rw [Nat.add_mul_div_left _ _ ha, Nat.mul_div_cancel_left _ ha]; ring
  rw [e, Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  have : N + L - a * (L / a + x) = N - a * x := by
    rw [Nat.mul_add, Nat.mul_div_cancel' haL]; omega
  rw [this]

theorem gcnt_per {a b L : ℕ} (hbL : b ∣ L) (N : ℕ) :
    ((Finset.range (L / a)).filter (fun k => b ∣ N + L + L - a * k)).card =
      ((Finset.range (L / a)).filter (fun k => b ∣ N + L - a * k)).card := by
  congr 1
  apply Finset.filter_congr
  intro k hk
  rw [Finset.mem_range] at hk
  have h1 : a * k ≤ a * (L / a) := Nat.mul_le_mul_left a (le_of_lt hk)
  have h2 := Nat.mul_div_le L a
  rw [show N + L + L - a * k = (N + L - a * k) + L by omega]
  exact Nat.dvd_add_left hbL

theorem pcard_rec (hS : StepsOK C) {r b n : ℕ} (hv : (C.bas r b).v < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  unfold pcard
  set v := (C.bas r b).v
  by_cases h0 : (C.reg r).kind = 0
  · simp only [h0, if_true]
    split_ifs <;> omega
  have ⟨ha, haL⟩ := (hS r).1 (by omega)
  by_cases h1 : (C.reg r).kind = 1
  · simp only [h0, h1, if_false, if_true]
    have d2 : (C.reg r).LT ∣ (n - v) + 2 * C.L ↔ (C.reg r).LT ∣ (n - v) :=
      Nat.dvd_add_left (Dvd.dvd.mul_left haL 2)
    have d1 : (C.reg r).LT ∣ (n - v) + C.L ↔ (C.reg r).LT ∣ (n - v) := Nat.dvd_add_left haL
    rw [show n + 2 * C.L - v = (n - v) + 2 * C.L by omega, show n + C.L - v = (n - v) + C.L by omega]
    simp only [d2, d1]
    split_ifs <;> omega
  · simp only [h0, h1, if_false]
    have ⟨_, hbL⟩ := (hS r).2 (by omega)
    have e1 := cnt_add (b := (C.reg r).LU) ha haL (n - v)
    have e2 := cnt_add (b := (C.reg r).LU) ha haL (n - v + C.L)
    have e3 := gcnt_per (a := (C.reg r).LT) hbL (n - v)
    rw [show n + 2 * C.L - v = (n - v) + C.L + C.L by omega, show n + C.L - v = (n - v) + C.L by omega]
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  have F := facts C hc
  unfold A
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro r hr
  rw [List.mem_range] at hr
  rw [← List.sum_map_add, ← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro b hb
  rw [List.mem_range] at hb
  exact pcard_rec (steps_all hc) (lt_of_le_of_lt (hV r hr b hb) hn)

end Cfg

theorem zero_of_window {g : ℕ → ℤ} {L N : ℕ} (hL0 : 0 < L) (hrec : ∀ n, N ≤ n → g (n + 2 * L) + g n = 2 * g (n + L))
    (hw : ∀ n, N ≤ n → n < N + 2 * L → g n = 0) : ∀ n, N ≤ n → g n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n (N + 2 * L) with h | h
    · exact hw n hn h
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 * L := ⟨n - 2 * L, by omega⟩
      have h1 := hrec n' (by omega)
      rw [ih n' (by omega) (by omega), ih (n' + L) (by omega) (by omega)] at h1
      linarith

open PowerSeries in
noncomputable def polyOf : List ℤ → PowerSeries ℤ
  | [] => 0
  | c :: l => PowerSeries.C c + PowerSeries.X * polyOf l

def conv (a : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: l, 0 => c * a 0
  | c :: l, n + 1 => c * a (n + 1) + conv a l n

open PowerSeries in
theorem coeff_mul_polyOf (a : ℕ → ℤ) (l : List ℤ) (n : ℕ) :
    coeff n (mk a * polyOf l) = conv a l n := by
  induction l generalizing n with
  | nil => simp [polyOf, conv]
  | cons c l ih =>
    rw [polyOf, mul_add, mul_comm (mk a) (C c), mul_left_comm, map_add, coeff_C_mul, coeff_mk]
    cases n with
    | zero => simp [conv]
    | succ n => rw [coeff_succ_X_mul, ih]; simp [conv]

open PowerSeries in
theorem coeff_polyOf (l : List ℤ) (n : ℕ) : coeff n (polyOf l) = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [polyOf]
  | cons c l ih =>
    cases n with
    | zero => simp [polyOf]
    | succ n => rw [polyOf, map_add, coeff_C, coeff_succ_X_mul, ih]; simp

open PowerSeries in
theorem gf_of_conv (a : ℕ → ℤ) (dl pl : List ℤ) (h : ∀ n, conv a dl n = pl.getD n 0) :
    mk a * polyOf dl = polyOf pl := by
  ext n
  rw [coeff_mul_polyOf, coeff_polyOf, h]

end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

def vbound (C : Cfg m) (V : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r =>
    (List.range (C.reg r).bases.length).all (fun b => decide ((C.bas r b).v ≤ V)))

theorem vbound_spec {V : ℕ} (h : C.vbound V = true) :
    ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V := by
  intro r hr b hb
  have := all_range (all_range h hr) hb
  simpa using this

theorem lin_rec (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2) (n : ℕ) (hn : V ≤ n) :
    (cs.map fun p => p.1 * (C.A (n + 2 * C.L + p.2) : ℤ)).sum +
      (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum =
      2 * (cs.map fun p => p.1 * (C.A (n + C.L + p.2) : ℤ)).sum := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
    have hp := hs p (List.mem_cons_self ..)
    have h2 := A_rec hc (vbound_spec hV) (n := n + p.2) (by omega)
    rw [show n + p.2 + 2 * C.L = n + 2 * C.L + p.2 by omega,
      show n + p.2 + C.L = n + C.L + p.2 by omega] at h2
    have h3 : (C.A (n + 2 * C.L + p.2) : ℤ) + C.A (n + p.2) = 2 * C.A (n + C.L + p.2) := by
      exact_mod_cast h2
    linear_combination h1 + p.1 * h3

theorem lin_zero (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  have F := facts C hc
  intro n
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · refine zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum)
      (L := C.L) (N := V) F.Lpos (fun n hn => lin_rec hc hV cs hs n hn) (fun n _ h2 => hw n h2) n
      (by omega)

end Cfg
end GalCert

namespace GalCert

theorem conv_cs (a : ℕ → ℤ) (l : List ℤ) (k : ℕ) :
    conv a l (k + l.length) = ((List.range l.length).map fun i => l.getD i 0 * a (k + l.length - i)).sum := by
  induction l generalizing k with
  | nil => simp [conv]
  | cons c l ih =>
    rw [List.length_cons, show k + (l.length + 1) = (k + l.length) + 1 by omega, conv, ih,
      List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, Nat.sub_zero, Function.comp_def, List.getD_cons_succ]
    congr 2
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    congr 2
    omega

def csOf (l : List ℤ) (M : ℕ) : List (ℤ × ℕ) := (List.range l.length).map fun i => (l.getD i 0, M - i)

theorem csOf_pos (l : List ℤ) (M : ℕ) (hM : l.length ≤ M) : ∀ p ∈ csOf l M, 1 ≤ p.2 := by
  intro p hp
  unfold csOf at hp
  rw [List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.mem_range] at hi
  simp only
  omega

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem gf_from (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (a : ℕ → ℤ)
    (ha : ∀ n, 1 ≤ n → a n = C.A n) (dl pl : List ℤ) (M : ℕ) (hM : dl.length ≤ M)
    (hP : pl.length ≤ M)
    (hw : ∀ n < V + 2 * C.L, ((csOf dl M).map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0)
    (hsmall : ∀ n < M, conv a dl n = pl.getD n 0) :
    PowerSeries.mk a * polyOf dl = polyOf pl := by
  apply gf_of_conv
  intro n
  rcases Nat.lt_or_ge n M with h | h
  · exact hsmall n h
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + M := ⟨n - M, by omega⟩
    rw [List.getD_eq_default _ _ (by omega),
      show k + M = (k + (M - dl.length)) + dl.length by omega, conv_cs]
    have hz := lin_zero hc hV (csOf dl M) (csOf_pos dl M hM) hw k
    unfold csOf at hz
    rw [List.map_map] at hz
    refine Eq.trans ?_ hz
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    simp only [Function.comp_apply]
    rw [ha _ (by omega), show k + (M - dl.length) + dl.length - i = k + (M - i) by omega]

end Cfg
end GalCert

namespace GalCert
namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem lin_const (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (cs : List (ℤ × ℕ))
    (κ : ℤ) (hs : ∀ p ∈ cs, 1 ≤ p.2)
    (hw : ∀ n < V + 2 * C.L, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = κ) :
    ∀ n, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = κ := by
  have F := facts C hc
  intro n
  have key := zero_of_window (g := fun n => (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum - κ)
    (L := C.L) (N := V) F.Lpos (fun n hn => by
      have := lin_rec hc hV cs hs n hn
      linarith) (fun n _ h2 => by rw [hw n h2]; ring)
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · have := key n (by omega)
    linarith

theorem closed_of_window (hc : C.check = true) {V : ℕ} (hV : C.vbound V = true) (c : ℕ → ℤ)
    (n1 : ℕ) (hn1 : 1 ≤ n1) (hcrec : ∀ n, n1 ≤ n → c (n + 2 * C.L) + c n = 2 * c (n + C.L))
    (hw : ∀ n < V + 2 * C.L, (C.A (n + n1) : ℤ) = c (n + n1)) :
    ∀ n, (C.A (n + n1) : ℤ) = c (n + n1) := by
  have F := facts C hc
  intro n
  have key := zero_of_window (g := fun n => (C.A (n + n1) : ℤ) - c (n + n1))
    (L := C.L) (N := V) F.Lpos (fun n hn => by
      have h2 := A_rec hc (vbound_spec hV) (n := n + n1) (by omega)
      have h3 : (C.A (n + n1 + 2 * C.L) : ℤ) + C.A (n + n1) = 2 * C.A (n + n1 + C.L) := by
        exact_mod_cast h2
      have h4 := hcrec (n + n1) (by omega)
      rw [show n + 2 * C.L + n1 = n + n1 + 2 * C.L by omega,
        show n + C.L + n1 = n + n1 + C.L by omega]
      linarith) (fun n _ h2 => by rw [hw n h2]; ring)
  rcases Nat.lt_or_ge n (V + 2 * C.L) with h | h
  · exact hw n h
  · have := key n (by omega)
    linarith

end Cfg
end GalCert

namespace GalCert

theorem window_of_table {A : ℕ → ℕ} {tbl : List ℕ} {W : ℕ} (hA : ∀ n < W, A n = tbl.getD n 0)
    (cs : List (ℤ × ℕ)) (N : ℕ) (κ : ℤ) (hcs : (cs.map fun p => decide (N + p.2 ≤ W)).all id = true)
    (ht : ∀ n < N, (cs.map fun p => p.1 * ((tbl.getD (n + p.2) 0 : ℕ) : ℤ)).sum = κ) :
    ∀ n < N, (cs.map fun p => p.1 * (A (n + p.2) : ℤ)).sum = κ := by
  intro n hn
  rw [← ht n hn]
  congr 1
  apply List.map_congr_left
  intro p hp
  have h := List.all_eq_true.mp hcs (decide (N + p.2 ≤ W)) (List.mem_map_of_mem hp)
  simp only [id, decide_eq_true_eq] at h
  rw [hA _ (by omega)]

theorem closed_of_table {A : ℕ → ℕ} {tbl : List ℕ} {W : ℕ} (hA : ∀ n < W, A n = tbl.getD n 0)
    (c : ℕ → ℤ) (n1 N : ℕ) (hW : N + n1 ≤ W)
    (ht : ∀ n < N, ((tbl.getD (n + n1) 0 : ℕ) : ℤ) = c (n + n1)) :
    ∀ n < N, (A (n + n1) : ℤ) = c (n + n1) := by
  intro n hn
  rw [hA _ (by omega)]
  exact ht n hn

end GalCert


namespace P298792
open OMA.S_oeis_a298792

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 12) := [
  ⟨0,0,0,0,0,[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0)],0,0,0,0,0,0,0,0,
   [⟨0,0,0,0,[[.s 2 0],[.s 4 0],[.s 9 0]],[.f ⟨0,0,0,0,0,0,0,0,0⟩]⟩,
    ⟨0,0,1,2,[[.s 3 0],[.s 5 0],[.s 9 0]],[.s 9 1]⟩,
    ⟨0,0,2,1,[[.s 0 0],[.s 6 0],[.s 8 0]],[.s 0 0]⟩,
    ⟨0,0,3,3,[[.s 1 0],[.s 7 0],[.s 8 0]],[.s 1 0]⟩,
    ⟨0,0,4,1,[[.s 0 0],[.f ⟨6,7,0,0,0,0,0,0,0⟩],[.f ⟨6,10,0,0,0,0,0,0,0⟩]],[.s 0 1]⟩,
    ⟨0,0,5,3,[[.s 1 0],[.f ⟨8,6,0,0,0,0,0,0,0⟩],[.f ⟨8,10,0,0,0,0,0,0,0⟩]],[.s 1 1]⟩,
    ⟨0,0,6,2,[[.f ⟨2,5,0,0,0,0,0,0,0⟩],[.f ⟨2,11,0,0,0,0,0,0,0⟩],[.s 2 0]],[.s 2 1]⟩,
    ⟨0,0,7,4,[[.f ⟨12,4,0,0,0,0,0,0,0⟩],[.f ⟨12,11,0,0,0,0,0,0,0⟩],[.s 3 0]],[.s 3 1]⟩,
    ⟨0,0,8,2,[[.s 2 0],[.s 3 0],[.s 10 0]],[.s 2 2]⟩,
    ⟨0,0,9,1,[[.s 0 0],[.s 1 0],[.s 11 0]],[.s 0 2]⟩,
    ⟨0,0,10,3,[[.f ⟨12,4,0,0,0,0,0,0,0⟩],[.f ⟨2,5,0,0,0,0,0,0,0⟩],[.s 8 0]],[.s 8 2]⟩,
    ⟨0,0,11,2,[[.s 9 0],[.f ⟨8,6,0,0,0,0,0,0,0⟩],[.f ⟨6,7,0,0,0,0,0,0,0⟩]],[.s 9 2]⟩],0,0⟩,
  ⟨1,-2,-2,0,0,[(1,-1,0),(-1,1,0),(-1,-1,2)],-1,-1,2,4,0,0,0,0,
   [⟨-1,-1,0,8,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 4 0,.s 4 0]⟩,
    ⟨-1,-1,1,9,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 5 0,.s 5 0]⟩,
    ⟨-1,-1,2,9,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 0 0,.s 0 0]⟩,
    ⟨-1,-1,3,10,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 1 0,.s 1 0]⟩,
    ⟨-1,-1,4,7,[[.s 0 0,.s 0 0],[.f ⟨2,7,0,0,0,0,0,0,0⟩,.f ⟨13,19,1,0,0,0,0,0,0⟩],[.f ⟨2,10,0,0,0,0,0,0,0⟩,.f ⟨13,22,1,0,0,0,0,0,0⟩]],[.f ⟨2,7,0,0,0,0,0,0,0⟩,.f ⟨13,19,1,0,0,0,0,0,0⟩]⟩,
    ⟨-1,-1,5,8,[[.s 1 0,.s 1 0],[.f ⟨12,6,0,0,0,0,0,0,0⟩,.f ⟨24,18,0,0,0,1,0,0,0⟩],[.f ⟨12,10,0,0,0,0,0,0,0⟩,.f ⟨24,22,0,0,0,1,0,0,0⟩]],[.f ⟨12,6,0,0,0,0,0,0,0⟩,.f ⟨24,18,0,0,0,1,0,0,0⟩]⟩,
    ⟨-1,-1,6,10,[[.f ⟨13,41,0,0,0,0,0,0,0⟩,.f ⟨13,41,1,0,1,0,0,0,0⟩],[.f ⟨13,47,0,0,0,0,0,0,0⟩,.f ⟨13,47,1,0,1,0,0,0,0⟩],[.s 2 0,.s 2 0]],[.s 2 1,.s 2 1]⟩,
    ⟨-1,-1,7,11,[[.f ⟨24,40,0,0,0,0,0,0,0⟩,.f ⟨24,40,0,0,0,1,0,1,0⟩],[.f ⟨24,47,0,0,0,0,0,0,0⟩,.f ⟨24,47,0,0,0,1,0,1,0⟩],[.s 3 0,.s 3 0]],[.s 3 1,.s 3 1]⟩,
    ⟨-1,-1,8,10,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 2 2,.s 2 2]⟩,
    ⟨-1,-1,9,8,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 11 0,.s 11 0]⟩,
    ⟨-1,-1,10,11,[[.f ⟨24,40,0,0,0,0,0,0,0⟩,.f ⟨24,40,0,0,0,1,0,1,0⟩],[.f ⟨13,41,0,0,0,0,0,0,0⟩,.f ⟨13,41,1,0,1,0,0,0,0⟩],[.s 8 0,.s 8 0]],[.s 8 2,.s 8 2]⟩,
    ⟨-1,-1,11,7,[[.s 9 0,.s 9 0],[.f ⟨12,6,0,0,0,0,0,0,0⟩,.f ⟨24,18,0,0,0,1,0,0,0⟩],[.f ⟨2,7,0,0,0,0,0,0,0⟩,.f ⟨13,19,1,0,0,0,0,0,0⟩]],[.f ⟨2,7,0,0,0,0,0,0,1⟩,.f ⟨13,19,1,0,0,0,0,0,1⟩]⟩,
    ⟨-2,-2,0,16,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 16 0,.s 16 0]⟩,
    ⟨-2,-2,1,17,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 17 0,.s 17 0]⟩,
    ⟨-2,-2,2,17,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 12 0,.s 12 0]⟩,
    ⟨-2,-2,3,18,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 13 0,.s 13 0]⟩,
    ⟨-2,-2,4,15,[[.s 12 0,.s 12 0],[.f ⟨13,43,0,0,0,0,0,0,0⟩,.f ⟨13,43,1,0,1,0,0,0,0⟩],[.f ⟨13,46,0,0,0,0,0,0,0⟩,.f ⟨13,46,1,0,1,0,0,0,0⟩]],[.f ⟨13,43,0,0,0,0,0,0,0⟩,.f ⟨13,43,1,0,1,0,0,0,0⟩]⟩,
    ⟨-2,-2,5,16,[[.s 13 0,.s 13 0],[.f ⟨24,42,0,0,0,0,0,0,0⟩,.f ⟨24,42,0,0,0,1,0,1,0⟩],[.f ⟨24,46,0,0,0,0,0,0,0⟩,.f ⟨24,46,0,0,0,1,0,1,0⟩]],[.f ⟨24,42,0,0,0,0,0,0,0⟩,.f ⟨24,42,0,0,0,1,0,1,0⟩]⟩,
    ⟨-2,-2,6,18,[[.f ⟨13,17,0,0,0,0,0,0,0⟩,.f ⟨13,17,1,0,1,0,0,0,0⟩],[.f ⟨13,23,0,0,0,0,0,0,0⟩,.f ⟨13,23,1,0,1,0,0,0,0⟩],[.s 14 0,.s 14 0]],[.s 14 1,.s 14 1]⟩,
    ⟨-2,-2,7,19,[[.f ⟨24,16,0,0,0,0,0,0,0⟩,.f ⟨24,16,0,0,0,1,0,1,0⟩],[.f ⟨24,23,0,0,0,0,0,0,0⟩,.f ⟨24,23,0,0,0,1,0,1,0⟩],[.s 15 0,.s 15 0]],[.s 15 1,.s 15 1]⟩,
    ⟨-2,-2,8,18,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 14 2,.s 14 2]⟩,
    ⟨-2,-2,9,16,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 23 0,.s 23 0]⟩,
    ⟨-2,-2,10,19,[[.f ⟨24,16,0,0,0,0,0,0,0⟩,.f ⟨24,16,0,0,0,1,0,1,0⟩],[.f ⟨13,17,0,0,0,0,0,0,0⟩,.f ⟨13,17,1,0,1,0,0,0,0⟩],[.s 20 0,.s 20 0]],[.s 20 2,.s 20 2]⟩,
    ⟨-2,-2,11,15,[[.s 21 0,.s 21 0],[.f ⟨24,42,0,0,0,0,0,0,0⟩,.f ⟨24,42,0,0,0,1,0,1,0⟩],[.f ⟨13,43,0,0,0,0,0,0,0⟩,.f ⟨13,43,1,0,1,0,0,0,0⟩]],[.f ⟨13,43,0,0,0,0,0,0,1⟩,.f ⟨13,43,1,0,1,0,0,0,1⟩]⟩],16,0⟩,
  ⟨1,0,-2,0,0,[(1,0,0),(-1,0,0),(0,-1,1)],0,-1,1,2,0,0,0,0,
   [⟨0,-1,0,5,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 9 0,.s 9 0]⟩,
    ⟨0,-1,1,4,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 5 0,.s 5 0]⟩,
    ⟨0,-1,2,6,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 0 0,.s 0 0]⟩,
    ⟨0,-1,3,5,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 1 0,.s 1 0]⟩,
    ⟨0,-1,4,5,[[.s 0 0,.s 0 0],[.f ⟨4,7,0,0,0,0,0,0,0⟩,.f ⟨14,19,1,0,0,0,0,0,0⟩],[.f ⟨4,10,0,0,0,0,0,0,0⟩,.f ⟨14,22,1,0,0,0,0,0,0⟩]],[.f ⟨4,7,0,0,0,0,0,0,0⟩,.f ⟨14,19,1,0,0,0,0,0,0⟩]⟩,
    ⟨0,-1,5,3,[[.s 1 0,.s 1 0],[.f ⟨0,6,0,0,0,0,0,0,0⟩,.s 18 0],[.f ⟨0,10,0,0,0,0,0,0,0⟩,.s 22 0]],[.f ⟨0,6,0,0,0,0,0,0,0⟩,.s 18 0]⟩,
    ⟨0,-1,6,7,[[.s 17 0,.s 17 0],[.s 23 0,.s 23 0],[.s 2 0,.s 2 0]],[.s 2 1,.s 2 1]⟩,
    ⟨0,-1,7,6,[[.f ⟨1,4,0,0,0,0,0,0,0⟩,.f ⟨13,28,0,0,0,1,0,0,0⟩],[.f ⟨1,11,0,0,0,0,0,0,0⟩,.f ⟨13,35,0,0,0,1,0,0,0⟩],[.s 3 0,.s 3 0]],[.s 3 1,.s 3 1]⟩,
    ⟨0,-1,8,6,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 3 2,.s 3 2]⟩,
    ⟨0,-1,9,4,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 11 0,.s 11 0]⟩,
    ⟨0,-1,10,7,[[.f ⟨1,4,0,0,0,0,0,0,0⟩,.f ⟨13,28,0,0,0,1,0,0,0⟩],[.s 17 0,.s 17 0],[.s 8 0,.s 8 0]],[.s 8 2,.s 8 2]⟩,
    ⟨0,-1,11,3,[[.s 9 0,.s 9 0],[.f ⟨0,6,0,0,0,0,0,0,0⟩,.s 18 0],[.f ⟨4,7,0,0,0,0,0,0,0⟩,.f ⟨14,19,1,0,0,0,0,0,0⟩]],[.f ⟨0,6,0,0,0,0,0,0,1⟩,.s 18 1]⟩,
    ⟨0,-2,0,10,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 21 0,.s 21 0]⟩,
    ⟨0,-2,1,9,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 17 0,.s 17 0]⟩,
    ⟨0,-2,2,11,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 12 0,.s 12 0]⟩,
    ⟨0,-2,3,10,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 13 0,.s 13 0]⟩,
    ⟨0,-2,4,10,[[.s 12 0,.s 12 0],[.f ⟨3,7,0,0,0,0,0,0,0⟩,.f ⟨14,7,1,0,0,0,0,0,0⟩],[.f ⟨3,10,0,0,0,0,0,0,0⟩,.f ⟨14,10,1,0,0,0,0,0,0⟩]],[.f ⟨3,7,0,0,0,0,0,0,0⟩,.f ⟨14,7,1,0,0,0,0,0,0⟩]⟩,
    ⟨0,-2,5,8,[[.s 13 0,.s 13 0],[.s 6 0,.s 6 0],[.s 10 0,.s 10 0]],[.s 6 0,.s 6 0]⟩,
    ⟨0,-2,6,12,[[.s 5 0,.s 5 0],[.s 11 0,.s 11 0],[.s 14 0,.s 14 0]],[.s 14 1,.s 14 1]⟩,
    ⟨0,-2,7,11,[[.f ⟨13,40,0,0,0,0,0,0,0⟩,.f ⟨13,40,0,0,0,1,0,1,0⟩],[.f ⟨13,47,0,0,0,0,0,0,0⟩,.f ⟨13,47,0,0,0,1,0,1,0⟩],[.s 15 0,.s 15 0]],[.s 15 1,.s 15 1]⟩,
    ⟨0,-2,8,11,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 15 2,.s 15 2]⟩,
    ⟨0,-2,9,9,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 23 0,.s 23 0]⟩,
    ⟨0,-2,10,12,[[.f ⟨13,40,0,0,0,0,0,0,0⟩,.f ⟨13,40,0,0,0,1,0,1,0⟩],[.s 5 0,.s 5 0],[.s 20 0,.s 20 0]],[.s 20 2,.s 20 2]⟩,
    ⟨0,-2,11,8,[[.s 21 0,.s 21 0],[.s 6 0,.s 6 0],[.f ⟨3,7,0,0,0,0,0,0,0⟩,.f ⟨14,7,1,0,0,0,0,0,0⟩]],[.s 6 1,.s 6 1]⟩],10,0⟩,
  ⟨1,2,-4,0,0,[(2,1,0),(-2,-1,0),(1,-2,5)],1,-2,5,10,0,0,0,0,
   [⟨1,-2,0,10,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 9 0,.s 9 0]⟩,
    ⟨1,-2,1,8,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 5 0,.s 5 0]⟩,
    ⟨1,-2,2,11,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 0 0,.s 0 0]⟩,
    ⟨1,-2,3,9,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 1 0,.s 1 0]⟩,
    ⟨1,-2,4,11,[[.s 0 0,.s 0 0],[.f ⟨4,19,0,0,0,0,0,0,0⟩,.f ⟨15,43,1,0,0,0,0,0,0⟩],[.f ⟨4,22,0,0,0,0,0,0,0⟩,.f ⟨15,46,1,0,0,0,0,0,0⟩]],[.s 0 1,.s 0 1]⟩,
    ⟨1,-2,5,7,[[.s 1 0,.s 1 0],[.f ⟨4,6,0,0,0,0,0,0,0⟩,.f ⟨15,18,1,0,0,0,0,0,0⟩],[.f ⟨4,10,0,0,0,0,0,0,0⟩,.f ⟨15,22,1,0,0,0,0,0,0⟩]],[.f ⟨4,10,0,0,0,0,0,0,1⟩,.f ⟨15,22,1,0,0,0,0,0,1⟩]⟩,
    ⟨1,-2,6,12,[[.f ⟨14,17,0,0,0,0,0,0,0⟩,.f ⟨14,17,0,0,0,1,0,1,0⟩],[.f ⟨14,23,0,0,0,0,0,0,0⟩,.f ⟨14,23,0,0,0,1,0,1,0⟩],[.s 2 0,.s 2 0]],[.s 2 1,.s 2 1]⟩,
    ⟨1,-2,7,9,[[.f ⟨2,16,0,0,0,0,0,0,0⟩,.f ⟨14,28,0,0,0,1,0,0,0⟩],[.f ⟨2,23,0,0,0,0,0,0,0⟩,.f ⟨14,35,0,0,0,1,0,0,0⟩],[.s 3 0,.s 3 0]],[.f ⟨2,23,0,0,0,0,0,0,2⟩,.f ⟨14,35,0,0,0,1,0,0,2⟩]⟩,
    ⟨1,-2,8,10,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 3 2,.s 3 2]⟩,
    ⟨1,-2,9,9,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 1 2,.s 1 2]⟩,
    ⟨1,-2,10,11,[[.f ⟨2,16,0,0,0,0,0,0,0⟩,.f ⟨14,28,0,0,0,1,0,0,0⟩],[.f ⟨14,17,0,0,0,0,0,0,0⟩,.f ⟨14,17,0,0,0,1,0,1,0⟩],[.s 8 0,.s 8 0]],[.f ⟨2,16,0,0,0,0,0,0,2⟩,.f ⟨14,28,0,0,0,1,0,0,2⟩]⟩,
    ⟨1,-2,11,9,[[.s 9 0,.s 9 0],[.f ⟨4,6,0,0,0,0,0,0,0⟩,.f ⟨15,18,1,0,0,0,0,0,0⟩],[.f ⟨4,19,0,0,0,0,0,0,0⟩,.f ⟨15,43,1,0,0,0,0,0,0⟩]],[.f ⟨4,6,0,0,0,0,0,0,1⟩,.f ⟨15,18,1,0,0,0,0,0,1⟩]⟩,
    ⟨2,-4,0,20,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 21 0,.s 21 0]⟩,
    ⟨2,-4,1,18,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 17 0,.s 17 0]⟩,
    ⟨2,-4,2,21,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 12 0,.s 12 0]⟩,
    ⟨2,-4,3,19,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 13 0,.s 13 0]⟩,
    ⟨2,-4,4,21,[[.s 12 0,.s 12 0],[.f ⟨15,31,0,0,0,0,0,0,0⟩,.f ⟨15,31,1,0,1,0,0,0,0⟩],[.f ⟨15,34,0,0,0,0,0,0,0⟩,.f ⟨15,34,1,0,1,0,0,0,0⟩]],[.s 12 1,.s 12 1]⟩,
    ⟨2,-4,5,17,[[.s 13 0,.s 13 0],[.f ⟨15,6,0,0,0,0,0,0,0⟩,.f ⟨15,6,1,0,1,0,0,0,0⟩],[.f ⟨15,10,0,0,0,0,0,0,0⟩,.f ⟨15,10,1,0,1,0,0,0,0⟩]],[.f ⟨15,10,0,0,0,0,0,0,1⟩,.f ⟨15,10,1,0,1,0,0,0,1⟩]⟩,
    ⟨2,-4,6,22,[[.f ⟨14,41,0,0,0,0,0,0,0⟩,.f ⟨14,41,0,0,0,1,0,1,0⟩],[.f ⟨14,47,0,0,0,0,0,0,0⟩,.f ⟨14,47,0,0,0,1,0,1,0⟩],[.s 14 0,.s 14 0]],[.s 14 1,.s 14 1]⟩,
    ⟨2,-4,7,19,[[.f ⟨14,4,0,0,0,0,0,0,0⟩,.f ⟨14,4,0,0,0,1,0,1,0⟩],[.f ⟨14,11,0,0,0,0,0,0,0⟩,.f ⟨14,11,0,0,0,1,0,1,0⟩],[.s 15 0,.s 15 0]],[.f ⟨14,11,0,0,0,0,0,0,2⟩,.f ⟨14,11,0,0,0,1,0,1,2⟩]⟩,
    ⟨2,-4,8,20,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 15 2,.s 15 2]⟩,
    ⟨2,-4,9,19,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 13 2,.s 13 2]⟩,
    ⟨2,-4,10,21,[[.f ⟨14,4,0,0,0,0,0,0,0⟩,.f ⟨14,4,0,0,0,1,0,1,0⟩],[.f ⟨14,41,0,0,0,0,0,0,0⟩,.f ⟨14,41,0,0,0,1,0,1,0⟩],[.s 20 0,.s 20 0]],[.f ⟨14,4,0,0,0,0,0,0,2⟩,.f ⟨14,4,0,0,0,1,0,1,2⟩]⟩,
    ⟨2,-4,11,19,[[.s 21 0,.s 21 0],[.f ⟨15,6,0,0,0,0,0,0,0⟩,.f ⟨15,6,1,0,1,0,0,0,0⟩],[.f ⟨15,31,0,0,0,0,0,0,0⟩,.f ⟨15,31,1,0,1,0,0,0,0⟩]],[.f ⟨15,6,0,0,0,0,0,0,1⟩,.f ⟨15,6,1,0,1,0,0,0,1⟩]⟩],20,0⟩,
  ⟨1,2,-2,0,0,[(1,1,0),(-1,-1,0),(1,-1,2)],1,-1,2,4,0,0,0,0,
   [⟨1,-1,0,6,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 9 0,.s 9 0]⟩,
    ⟨1,-1,1,4,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 5 0,.s 5 0]⟩,
    ⟨1,-1,2,7,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 0 0,.s 0 0]⟩,
    ⟨1,-1,3,5,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 1 0,.s 1 0]⟩,
    ⟨1,-1,4,7,[[.s 0 0,.s 0 0],[.f ⟨5,7,0,0,0,0,0,0,0⟩,.f ⟨16,19,1,0,0,0,0,0,0⟩],[.f ⟨5,10,0,0,0,0,0,0,0⟩,.f ⟨16,22,1,0,0,0,0,0,0⟩]],[.s 0 1,.s 0 1]⟩,
    ⟨1,-1,5,3,[[.s 1 0,.s 1 0],[.f ⟨6,6,0,0,0,0,0,0,0⟩,.f ⟨16,6,1,0,0,0,0,0,0⟩],[.f ⟨6,10,0,0,0,0,0,0,0⟩,.f ⟨16,10,1,0,0,0,0,0,0⟩]],[.f ⟨6,10,0,0,0,0,0,0,1⟩,.f ⟨16,10,1,0,0,0,0,0,1⟩]⟩,
    ⟨1,-1,6,8,[[.f ⟨3,5,0,0,0,0,0,0,0⟩,.f ⟨15,29,0,0,0,1,0,0,0⟩],[.f ⟨3,11,0,0,0,0,0,0,0⟩,.f ⟨15,35,0,0,0,1,0,0,0⟩],[.s 2 0,.s 2 0]],[.f ⟨3,5,0,0,0,0,0,0,1⟩,.f ⟨15,29,0,0,0,1,0,0,1⟩]⟩,
    ⟨1,-1,7,4,[[.f ⟨2,4,0,0,0,0,0,0,0⟩,.f ⟨15,4,0,0,0,1,0,0,0⟩],[.f ⟨2,11,0,0,0,0,0,0,0⟩,.f ⟨15,11,0,0,0,1,0,0,0⟩],[.s 3 0,.s 3 0]],[.f ⟨2,11,0,0,0,0,0,0,2⟩,.f ⟨15,11,0,0,0,1,0,0,2⟩]⟩,
    ⟨1,-1,8,6,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 3 2,.s 3 2]⟩,
    ⟨1,-1,9,5,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 1 2,.s 1 2]⟩,
    ⟨1,-1,10,6,[[.f ⟨2,4,0,0,0,0,0,0,0⟩,.f ⟨15,4,0,0,0,1,0,0,0⟩],[.f ⟨3,5,0,0,0,0,0,0,0⟩,.f ⟨15,29,0,0,0,1,0,0,0⟩],[.s 8 0,.s 8 0]],[.f ⟨2,4,0,0,0,0,0,0,2⟩,.f ⟨15,4,0,0,0,1,0,0,2⟩]⟩,
    ⟨1,-1,11,5,[[.s 9 0,.s 9 0],[.f ⟨6,6,0,0,0,0,0,0,0⟩,.f ⟨16,6,1,0,0,0,0,0,0⟩],[.f ⟨5,7,0,0,0,0,0,0,0⟩,.f ⟨16,19,1,0,0,0,0,0,0⟩]],[.f ⟨6,6,0,0,0,0,0,0,1⟩,.f ⟨16,6,1,0,0,0,0,0,1⟩]⟩,
    ⟨2,-2,0,12,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 21 0,.s 21 0]⟩,
    ⟨2,-2,1,10,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 17 0,.s 17 0]⟩,
    ⟨2,-2,2,13,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 12 0,.s 12 0]⟩,
    ⟨2,-2,3,11,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 13 0,.s 13 0]⟩,
    ⟨2,-2,4,13,[[.s 12 0,.s 12 0],[.f ⟨16,7,0,0,0,0,0,0,0⟩,.f ⟨16,7,1,0,1,0,0,0,0⟩],[.f ⟨16,10,0,0,0,0,0,0,0⟩,.f ⟨16,10,1,0,1,0,0,0,0⟩]],[.s 12 1,.s 12 1]⟩,
    ⟨2,-2,5,9,[[.s 13 0,.s 13 0],[.f ⟨5,6,0,0,0,0,0,0,0⟩,.f ⟨16,18,1,0,0,0,0,0,0⟩],[.f ⟨5,10,0,0,0,0,0,0,0⟩,.f ⟨16,22,1,0,0,0,0,0,0⟩]],[.f ⟨5,10,0,0,0,0,0,0,1⟩,.f ⟨16,22,1,0,0,0,0,0,1⟩]⟩,
    ⟨2,-2,6,14,[[.f ⟨15,5,0,0,0,0,0,0,0⟩,.f ⟨15,5,0,0,0,1,0,1,0⟩],[.f ⟨15,11,0,0,0,0,0,0,0⟩,.f ⟨15,11,0,0,0,1,0,1,0⟩],[.s 14 0,.s 14 0]],[.f ⟨15,5,0,0,0,0,0,0,1⟩,.f ⟨15,5,0,0,0,1,0,1,1⟩]⟩,
    ⟨2,-2,7,10,[[.f ⟨3,4,0,0,0,0,0,0,0⟩,.f ⟨15,28,0,0,0,1,0,0,0⟩],[.f ⟨3,11,0,0,0,0,0,0,0⟩,.f ⟨15,35,0,0,0,1,0,0,0⟩],[.s 15 0,.s 15 0]],[.f ⟨3,11,0,0,0,0,0,0,2⟩,.f ⟨15,35,0,0,0,1,0,0,2⟩]⟩,
    ⟨2,-2,8,12,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 15 2,.s 15 2]⟩,
    ⟨2,-2,9,11,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 13 2,.s 13 2]⟩,
    ⟨2,-2,10,12,[[.f ⟨3,4,0,0,0,0,0,0,0⟩,.f ⟨15,28,0,0,0,1,0,0,0⟩],[.f ⟨15,5,0,0,0,0,0,0,0⟩,.f ⟨15,5,0,0,0,1,0,1,0⟩],[.s 20 0,.s 20 0]],[.f ⟨3,4,0,0,0,0,0,0,2⟩,.f ⟨15,28,0,0,0,1,0,0,2⟩]⟩,
    ⟨2,-2,11,11,[[.s 21 0,.s 21 0],[.f ⟨5,6,0,0,0,0,0,0,0⟩,.f ⟨16,18,1,0,0,0,0,0,0⟩],[.f ⟨16,7,0,0,0,0,0,0,0⟩,.f ⟨16,7,1,0,1,0,0,0,0⟩]],[.f ⟨5,6,0,0,0,0,0,0,1⟩,.f ⟨16,18,1,0,0,0,0,0,1⟩]⟩],12,0⟩,
  ⟨1,4,-2,0,0,[(1,2,0),(-1,-2,0),(2,-1,5)],2,-1,5,10,0,0,0,0,
   [⟨2,-1,0,10,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 2 0,.s 2 0]⟩,
    ⟨2,-1,1,8,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 3 0,.s 3 0]⟩,
    ⟨2,-1,2,9,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 8 0,.s 8 0]⟩,
    ⟨2,-1,3,7,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 7 2,.s 7 2]⟩,
    ⟨2,-1,4,11,[[.s 0 0,.s 0 0],[.f ⟨17,7,0,0,0,0,0,0,0⟩,.f ⟨17,7,1,0,1,0,0,0,0⟩],[.f ⟨17,10,0,0,0,0,0,0,0⟩,.f ⟨17,10,1,0,1,0,0,0,0⟩]],[.s 0 1,.s 0 1]⟩,
    ⟨2,-1,5,8,[[.s 1 0,.s 1 0],[.f ⟨6,18,0,0,0,0,0,0,0⟩,.f ⟨17,42,1,0,0,0,0,0,0⟩],[.f ⟨6,22,0,0,0,0,0,0,0⟩,.f ⟨17,46,1,0,0,0,0,0,0⟩]],[.f ⟨6,22,0,0,0,0,0,0,1⟩,.f ⟨17,46,1,0,0,0,0,0,1⟩]⟩,
    ⟨2,-1,6,10,[[.f ⟨4,17,0,0,0,0,0,0,0⟩,.f ⟨16,41,0,0,0,1,0,0,0⟩],[.f ⟨4,23,0,0,0,0,0,0,0⟩,.f ⟨16,47,0,0,0,1,0,0,0⟩],[.s 2 0,.s 2 0]],[.f ⟨4,17,0,0,0,0,0,0,1⟩,.f ⟨16,41,0,0,0,1,0,0,1⟩]⟩,
    ⟨2,-1,7,6,[[.f ⟨4,4,0,0,0,0,0,0,0⟩,.f ⟨16,28,0,0,0,1,0,0,0⟩],[.f ⟨4,11,0,0,0,0,0,0,0⟩,.f ⟨16,35,0,0,0,1,0,0,0⟩],[.s 3 0,.s 3 0]],[.f ⟨4,11,0,0,0,0,0,0,2⟩,.f ⟨16,35,0,0,0,1,0,0,2⟩]⟩,
    ⟨2,-1,8,8,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 3 2,.s 3 2]⟩,
    ⟨2,-1,9,9,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 1 2,.s 1 2]⟩,
    ⟨2,-1,10,8,[[.f ⟨4,4,0,0,0,0,0,0,0⟩,.f ⟨16,28,0,0,0,1,0,0,0⟩],[.f ⟨4,17,0,0,0,0,0,0,0⟩,.f ⟨16,41,0,0,0,1,0,0,0⟩],[.s 8 0,.s 8 0]],[.f ⟨4,4,0,0,0,0,0,0,2⟩,.f ⟨16,28,0,0,0,1,0,0,2⟩]⟩,
    ⟨2,-1,11,10,[[.s 9 0,.s 9 0],[.f ⟨6,18,0,0,0,0,0,0,0⟩,.f ⟨17,42,1,0,0,0,0,0,0⟩],[.f ⟨17,7,0,0,0,0,0,0,0⟩,.f ⟨17,7,1,0,1,0,0,0,0⟩]],[.s 9 2,.s 9 2]⟩,
    ⟨4,-2,0,20,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 14 0,.s 14 0]⟩,
    ⟨4,-2,1,18,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 15 0,.s 15 0]⟩,
    ⟨4,-2,2,19,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 20 0,.s 20 0]⟩,
    ⟨4,-2,3,17,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 19 2,.s 19 2]⟩,
    ⟨4,-2,4,21,[[.s 12 0,.s 12 0],[.f ⟨17,31,0,0,0,0,0,0,0⟩,.f ⟨17,31,1,0,1,0,0,0,0⟩],[.f ⟨17,34,0,0,0,0,0,0,0⟩,.f ⟨17,34,1,0,1,0,0,0,0⟩]],[.s 12 1,.s 12 1]⟩,
    ⟨4,-2,5,18,[[.s 13 0,.s 13 0],[.f ⟨17,18,0,0,0,0,0,0,0⟩,.f ⟨17,18,1,0,1,0,0,0,0⟩],[.f ⟨17,22,0,0,0,0,0,0,0⟩,.f ⟨17,22,1,0,1,0,0,0,0⟩]],[.f ⟨17,22,0,0,0,0,0,0,1⟩,.f ⟨17,22,1,0,1,0,0,0,1⟩]⟩,
    ⟨4,-2,6,20,[[.f ⟨16,17,0,0,0,0,0,0,0⟩,.f ⟨16,17,0,0,0,1,0,1,0⟩],[.f ⟨16,23,0,0,0,0,0,0,0⟩,.f ⟨16,23,0,0,0,1,0,1,0⟩],[.s 14 0,.s 14 0]],[.f ⟨16,17,0,0,0,0,0,0,1⟩,.f ⟨16,17,0,0,0,1,0,1,1⟩]⟩,
    ⟨4,-2,7,16,[[.f ⟨16,4,0,0,0,0,0,0,0⟩,.f ⟨16,4,0,0,0,1,0,1,0⟩],[.f ⟨16,11,0,0,0,0,0,0,0⟩,.f ⟨16,11,0,0,0,1,0,1,0⟩],[.s 15 0,.s 15 0]],[.f ⟨16,11,0,0,0,0,0,0,2⟩,.f ⟨16,11,0,0,0,1,0,1,2⟩]⟩,
    ⟨4,-2,8,18,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 15 2,.s 15 2]⟩,
    ⟨4,-2,9,19,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 13 2,.s 13 2]⟩,
    ⟨4,-2,10,18,[[.f ⟨16,4,0,0,0,0,0,0,0⟩,.f ⟨16,4,0,0,0,1,0,1,0⟩],[.f ⟨16,17,0,0,0,0,0,0,0⟩,.f ⟨16,17,0,0,0,1,0,1,0⟩],[.s 20 0,.s 20 0]],[.f ⟨16,4,0,0,0,0,0,0,2⟩,.f ⟨16,4,0,0,0,1,0,1,2⟩]⟩,
    ⟨4,-2,11,20,[[.s 21 0,.s 21 0],[.f ⟨17,18,0,0,0,0,0,0,0⟩,.f ⟨17,18,1,0,1,0,0,0,0⟩],[.f ⟨17,31,0,0,0,0,0,0,0⟩,.f ⟨17,31,1,0,1,0,0,0,0⟩]],[.s 21 2,.s 21 2]⟩],20,0⟩,
  ⟨1,2,0,0,0,[(0,1,0),(0,-1,0),(1,0,1)],1,0,1,2,0,0,0,0,
   [⟨1,0,0,5,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 2 0,.s 2 0]⟩,
    ⟨1,0,1,4,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 3 0,.s 3 0]⟩,
    ⟨1,0,2,4,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 8 0,.s 8 0]⟩,
    ⟨1,0,3,3,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 7 2,.s 7 2]⟩,
    ⟨1,0,4,6,[[.s 0 0,.s 0 0],[.s 19 0,.s 19 0],[.s 22 0,.s 22 0]],[.s 0 1,.s 0 1]⟩,
    ⟨1,0,5,5,[[.s 1 0,.s 1 0],[.f ⟨7,6,0,0,0,0,0,0,0⟩,.f ⟨18,18,1,0,0,0,0,0,0⟩],[.f ⟨7,10,0,0,0,0,0,0,0⟩,.f ⟨18,22,1,0,0,0,0,0,0⟩]],[.s 1 1,.s 1 1]⟩,
    ⟨1,0,6,4,[[.f ⟨4,5,0,0,0,0,0,0,0⟩,.f ⟨17,5,0,0,0,1,0,0,0⟩],[.f ⟨4,11,0,0,0,0,0,0,0⟩,.f ⟨17,11,0,0,0,1,0,0,0⟩],[.s 2 0,.s 2 0]],[.f ⟨4,5,0,0,0,0,0,0,1⟩,.f ⟨17,5,0,0,0,1,0,0,1⟩]⟩,
    ⟨1,0,7,2,[[.f ⟨0,4,0,0,0,0,0,0,0⟩,.s 16 0],[.f ⟨0,11,0,0,0,0,0,0,0⟩,.s 23 0],[.s 3 0,.s 3 0]],[.f ⟨0,4,0,0,0,0,0,0,1⟩,.s 16 1]⟩,
    ⟨1,0,8,3,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 10 2,.s 10 2]⟩,
    ⟨1,0,9,5,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 1 2,.s 1 2]⟩,
    ⟨1,0,10,2,[[.f ⟨0,4,0,0,0,0,0,0,0⟩,.s 16 0],[.f ⟨4,5,0,0,0,0,0,0,0⟩,.f ⟨17,5,0,0,0,1,0,0,0⟩],[.s 8 0,.s 8 0]],[.f ⟨0,4,0,0,0,0,0,0,2⟩,.s 16 2]⟩,
    ⟨1,0,11,6,[[.s 9 0,.s 9 0],[.f ⟨7,6,0,0,0,0,0,0,0⟩,.f ⟨18,18,1,0,0,0,0,0,0⟩],[.s 19 0,.s 19 0]],[.s 9 2,.s 9 2]⟩,
    ⟨2,0,0,10,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 14 0,.s 14 0]⟩,
    ⟨2,0,1,9,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 15 0,.s 15 0]⟩,
    ⟨2,0,2,9,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 20 0,.s 20 0]⟩,
    ⟨2,0,3,8,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 19 2,.s 19 2]⟩,
    ⟨2,0,4,11,[[.s 12 0,.s 12 0],[.s 7 0,.s 7 0],[.s 10 0,.s 10 0]],[.s 12 1,.s 12 1]⟩,
    ⟨2,0,5,10,[[.s 13 0,.s 13 0],[.f ⟨18,6,0,0,0,0,0,0,0⟩,.f ⟨18,6,1,0,1,0,0,0,0⟩],[.f ⟨18,10,0,0,0,0,0,0,0⟩,.f ⟨18,10,1,0,1,0,0,0,0⟩]],[.s 13 1,.s 13 1]⟩,
    ⟨2,0,6,9,[[.f ⟨5,5,0,0,0,0,0,0,0⟩,.f ⟨17,17,0,0,0,1,0,0,0⟩],[.f ⟨5,11,0,0,0,0,0,0,0⟩,.f ⟨17,23,0,0,0,1,0,0,0⟩],[.s 14 0,.s 14 0]],[.f ⟨5,5,0,0,0,0,0,0,1⟩,.f ⟨17,17,0,0,0,1,0,0,1⟩]⟩,
    ⟨2,0,7,7,[[.s 4 0,.s 4 0],[.s 11 0,.s 11 0],[.s 15 0,.s 15 0]],[.s 4 1,.s 4 1]⟩,
    ⟨2,0,8,8,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 22 2,.s 22 2]⟩,
    ⟨2,0,9,10,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 13 2,.s 13 2]⟩,
    ⟨2,0,10,7,[[.s 4 0,.s 4 0],[.f ⟨5,5,0,0,0,0,0,0,0⟩,.f ⟨17,17,0,0,0,1,0,0,0⟩],[.s 20 0,.s 20 0]],[.s 4 2,.s 4 2]⟩,
    ⟨2,0,11,11,[[.s 21 0,.s 21 0],[.f ⟨18,6,0,0,0,0,0,0,0⟩,.f ⟨18,6,1,0,1,0,0,0,0⟩],[.s 7 0,.s 7 0]],[.s 21 2,.s 21 2]⟩],10,0⟩,
  ⟨1,2,2,0,0,[(-1,1,0),(1,-1,0),(1,1,2)],1,1,2,4,0,0,0,0,
   [⟨1,1,0,8,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 2 0,.s 2 0]⟩,
    ⟨1,1,1,9,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 3 0,.s 3 0]⟩,
    ⟨1,1,2,7,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 6 2,.s 6 2]⟩,
    ⟨1,1,3,8,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 7 2,.s 7 2]⟩,
    ⟨1,1,4,9,[[.s 0 0,.s 0 0],[.f ⟨18,7,0,0,0,0,0,0,0⟩,.f ⟨18,7,0,0,0,1,0,1,0⟩],[.f ⟨18,10,0,0,0,0,0,0,0⟩,.f ⟨18,10,0,0,0,1,0,1,0⟩]],[.s 0 1,.s 0 1]⟩,
    ⟨1,1,5,10,[[.s 1 0,.s 1 0],[.f ⟨19,6,0,0,0,0,0,0,0⟩,.f ⟨19,6,1,0,1,0,0,0,0⟩],[.f ⟨19,10,0,0,0,0,0,0,0⟩,.f ⟨19,10,1,0,1,0,0,0,0⟩]],[.s 1 1,.s 1 1]⟩,
    ⟨1,1,6,6,[[.f ⟨6,5,0,0,0,0,0,0,0⟩,.f ⟨18,29,0,0,0,1,0,0,0⟩],[.f ⟨6,11,0,0,0,0,0,0,0⟩,.f ⟨18,35,0,0,0,1,0,0,0⟩],[.s 2 0,.s 2 0]],[.f ⟨6,5,0,0,0,0,0,0,1⟩,.f ⟨18,29,0,0,0,1,0,0,1⟩]⟩,
    ⟨1,1,7,7,[[.f ⟨8,4,0,0,0,0,0,0,0⟩,.f ⟨19,28,1,0,0,0,0,0,0⟩],[.f ⟨8,11,0,0,0,0,0,0,0⟩,.f ⟨19,35,1,0,0,0,0,0,0⟩],[.s 3 0,.s 3 0]],[.f ⟨8,4,0,0,0,0,0,0,1⟩,.f ⟨19,28,1,0,0,0,0,0,1⟩]⟩,
    ⟨1,1,8,7,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 10 2,.s 10 2]⟩,
    ⟨1,1,9,9,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 0 2,.s 0 2]⟩,
    ⟨1,1,10,6,[[.f ⟨8,4,0,0,0,0,0,0,0⟩,.f ⟨19,28,1,0,0,0,0,0,0⟩],[.f ⟨6,5,0,0,0,0,0,0,0⟩,.f ⟨18,29,0,0,0,1,0,0,0⟩],[.s 8 0,.s 8 0]],[.f ⟨6,5,0,0,0,0,0,0,2⟩,.f ⟨18,29,0,0,0,1,0,0,2⟩]⟩,
    ⟨1,1,11,10,[[.s 9 0,.s 9 0],[.f ⟨19,6,0,0,0,0,0,0,0⟩,.f ⟨19,6,1,0,1,0,0,0,0⟩],[.f ⟨18,7,0,0,0,0,0,0,0⟩,.f ⟨18,7,0,0,0,1,0,1,0⟩]],[.s 9 2,.s 9 2]⟩,
    ⟨2,2,0,16,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 14 0,.s 14 0]⟩,
    ⟨2,2,1,17,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 15 0,.s 15 0]⟩,
    ⟨2,2,2,15,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 18 2,.s 18 2]⟩,
    ⟨2,2,3,16,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 19 2,.s 19 2]⟩,
    ⟨2,2,4,17,[[.s 12 0,.s 12 0],[.f ⟨18,31,0,0,0,0,0,0,0⟩,.f ⟨18,31,0,0,0,1,0,1,0⟩],[.f ⟨18,34,0,0,0,0,0,0,0⟩,.f ⟨18,34,0,0,0,1,0,1,0⟩]],[.s 12 1,.s 12 1]⟩,
    ⟨2,2,5,18,[[.s 13 0,.s 13 0],[.f ⟨19,30,0,0,0,0,0,0,0⟩,.f ⟨19,30,1,0,1,0,0,0,0⟩],[.f ⟨19,34,0,0,0,0,0,0,0⟩,.f ⟨19,34,1,0,1,0,0,0,0⟩]],[.s 13 1,.s 13 1]⟩,
    ⟨2,2,6,14,[[.f ⟨18,5,0,0,0,0,0,0,0⟩,.f ⟨18,5,0,0,0,1,0,1,0⟩],[.f ⟨18,11,0,0,0,0,0,0,0⟩,.f ⟨18,11,0,0,0,1,0,1,0⟩],[.s 14 0,.s 14 0]],[.f ⟨18,5,0,0,0,0,0,0,1⟩,.f ⟨18,5,0,0,0,1,0,1,1⟩]⟩,
    ⟨2,2,7,15,[[.f ⟨19,4,0,0,0,0,0,0,0⟩,.f ⟨19,4,1,0,1,0,0,0,0⟩],[.f ⟨19,11,0,0,0,0,0,0,0⟩,.f ⟨19,11,1,0,1,0,0,0,0⟩],[.s 15 0,.s 15 0]],[.f ⟨19,4,0,0,0,0,0,0,1⟩,.f ⟨19,4,1,0,1,0,0,0,1⟩]⟩,
    ⟨2,2,8,15,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 22 2,.s 22 2]⟩,
    ⟨2,2,9,17,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 12 2,.s 12 2]⟩,
    ⟨2,2,10,14,[[.f ⟨19,4,0,0,0,0,0,0,0⟩,.f ⟨19,4,1,0,1,0,0,0,0⟩],[.f ⟨18,5,0,0,0,0,0,0,0⟩,.f ⟨18,5,0,0,0,1,0,1,0⟩],[.s 20 0,.s 20 0]],[.f ⟨18,5,0,0,0,0,0,0,2⟩,.f ⟨18,5,0,0,0,1,0,1,2⟩]⟩,
    ⟨2,2,11,18,[[.s 21 0,.s 21 0],[.f ⟨19,30,0,0,0,0,0,0,0⟩,.f ⟨19,30,1,0,1,0,0,0,0⟩],[.f ⟨18,31,0,0,0,0,0,0,0⟩,.f ⟨18,31,0,0,0,1,0,1,0⟩]],[.s 21 2,.s 21 2]⟩],16,0⟩,
  ⟨1,0,2,0,0,[(-1,0,0),(1,0,0),(0,1,1)],0,1,1,2,0,0,0,0,
   [⟨0,1,0,5,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 2 0,.s 2 0]⟩,
    ⟨0,1,1,7,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 3 0,.s 3 0]⟩,
    ⟨0,1,2,4,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 6 2,.s 6 2]⟩,
    ⟨0,1,3,6,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 8 1,.s 8 1]⟩,
    ⟨0,1,4,6,[[.s 0 0,.s 0 0],[.f ⟨7,7,0,0,0,0,0,0,0⟩,.f ⟨19,19,0,0,0,1,0,0,0⟩],[.f ⟨7,10,0,0,0,0,0,0,0⟩,.f ⟨19,22,0,0,0,1,0,0,0⟩]],[.s 0 1,.s 0 1]⟩,
    ⟨0,1,5,8,[[.s 1 0,.s 1 0],[.s 18 0,.s 18 0],[.s 22 0,.s 22 0]],[.s 1 1,.s 1 1]⟩,
    ⟨0,1,6,3,[[.f ⟨0,5,0,0,0,0,0,0,0⟩,.s 17 0],[.f ⟨0,11,0,0,0,0,0,0,0⟩,.s 23 0],[.s 2 0,.s 2 0]],[.f ⟨0,11,0,0,0,0,0,0,1⟩,.s 23 1]⟩,
    ⟨0,1,7,6,[[.f ⟨10,4,0,0,0,0,0,0,0⟩,.f ⟨20,28,1,0,0,0,0,0,0⟩],[.f ⟨10,11,0,0,0,0,0,0,0⟩,.f ⟨20,35,1,0,0,0,0,0,0⟩],[.s 3 0,.s 3 0]],[.f ⟨10,4,0,0,0,0,0,0,1⟩,.f ⟨20,28,1,0,0,0,0,0,1⟩]⟩,
    ⟨0,1,8,5,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 2 2,.s 2 2]⟩,
    ⟨0,1,9,6,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 0 2,.s 0 2]⟩,
    ⟨0,1,10,4,[[.f ⟨10,4,0,0,0,0,0,0,0⟩,.f ⟨20,28,1,0,0,0,0,0,0⟩],[.f ⟨0,5,0,0,0,0,0,0,0⟩,.s 17 0],[.s 8 0,.s 8 0]],[.f ⟨0,5,0,0,0,0,0,0,2⟩,.s 17 2]⟩,
    ⟨0,1,11,7,[[.s 9 0,.s 9 0],[.s 18 0,.s 18 0],[.f ⟨7,7,0,0,0,0,0,0,0⟩,.f ⟨19,19,0,0,0,1,0,0,0⟩]],[.s 9 2,.s 9 2]⟩,
    ⟨0,2,0,10,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 14 0,.s 14 0]⟩,
    ⟨0,2,1,12,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 15 0,.s 15 0]⟩,
    ⟨0,2,2,9,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 18 2,.s 18 2]⟩,
    ⟨0,2,3,11,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 20 1,.s 20 1]⟩,
    ⟨0,2,4,11,[[.s 12 0,.s 12 0],[.f ⟨19,7,0,0,0,0,0,0,0⟩,.f ⟨19,7,0,0,0,1,0,1,0⟩],[.f ⟨19,10,0,0,0,0,0,0,0⟩,.f ⟨19,10,0,0,0,1,0,1,0⟩]],[.s 12 1,.s 12 1]⟩,
    ⟨0,2,5,13,[[.s 13 0,.s 13 0],[.s 6 0,.s 6 0],[.s 10 0,.s 10 0]],[.s 13 1,.s 13 1]⟩,
    ⟨0,2,6,8,[[.s 5 0,.s 5 0],[.s 11 0,.s 11 0],[.s 14 0,.s 14 0]],[.s 11 1,.s 11 1]⟩,
    ⟨0,2,7,11,[[.f ⟨9,4,0,0,0,0,0,0,0⟩,.f ⟨20,40,1,0,0,0,0,0,0⟩],[.f ⟨9,11,0,0,0,0,0,0,0⟩,.f ⟨20,47,1,0,0,0,0,0,0⟩],[.s 15 0,.s 15 0]],[.f ⟨9,4,0,0,0,0,0,0,1⟩,.f ⟨20,40,1,0,0,0,0,0,1⟩]⟩,
    ⟨0,2,8,10,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 14 2,.s 14 2]⟩,
    ⟨0,2,9,11,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 12 2,.s 12 2]⟩,
    ⟨0,2,10,9,[[.f ⟨9,4,0,0,0,0,0,0,0⟩,.f ⟨20,40,1,0,0,0,0,0,0⟩],[.s 5 0,.s 5 0],[.s 20 0,.s 20 0]],[.s 5 2,.s 5 2]⟩,
    ⟨0,2,11,12,[[.s 21 0,.s 21 0],[.s 6 0,.s 6 0],[.f ⟨19,7,0,0,0,0,0,0,0⟩,.f ⟨19,7,0,0,0,1,0,1,0⟩]],[.s 21 2,.s 21 2]⟩],10,0⟩,
  ⟨1,-2,4,0,0,[(-2,-1,0),(2,1,0),(-1,2,5)],-1,2,5,10,0,0,0,0,
   [⟨-1,2,0,10,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 2 0,.s 2 0]⟩,
    ⟨-1,2,1,12,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 3 0,.s 3 0]⟩,
    ⟨-1,2,2,9,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 6 2,.s 6 2]⟩,
    ⟨-1,2,3,11,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 8 1,.s 8 1]⟩,
    ⟨-1,2,4,10,[[.s 0 0,.s 0 0],[.f ⟨8,19,0,0,0,0,0,0,0⟩,.f ⟨20,19,0,0,0,1,0,0,0⟩],[.f ⟨8,22,0,0,0,0,0,0,0⟩,.f ⟨20,22,0,0,0,1,0,0,0⟩]],[.f ⟨8,22,0,0,0,0,0,0,0⟩,.f ⟨20,22,0,0,0,1,0,0,0⟩]⟩,
    ⟨-1,2,5,13,[[.s 1 0,.s 1 0],[.f ⟨20,30,0,0,0,0,0,0,0⟩,.f ⟨20,30,0,0,0,1,0,1,0⟩],[.f ⟨20,34,0,0,0,0,0,0,0⟩,.f ⟨20,34,0,0,0,1,0,1,0⟩]],[.s 1 1,.s 1 1]⟩,
    ⟨-1,2,6,8,[[.f ⟨10,5,0,0,0,0,0,0,0⟩,.f ⟨21,29,1,0,0,0,0,0,0⟩],[.f ⟨10,11,0,0,0,0,0,0,0⟩,.f ⟨21,35,1,0,0,0,0,0,0⟩],[.s 2 0,.s 2 0]],[.f ⟨10,11,0,0,0,0,0,0,1⟩,.f ⟨21,35,1,0,0,0,0,0,1⟩]⟩,
    ⟨-1,2,7,12,[[.f ⟨10,16,0,0,0,0,0,0,0⟩,.f ⟨21,4,1,0,0,0,0,0,0⟩],[.f ⟨10,23,0,0,0,0,0,0,0⟩,.f ⟨21,11,1,0,0,0,0,0,0⟩],[.s 3 0,.s 3 0]],[.f ⟨10,16,0,0,0,0,0,0,1⟩,.f ⟨21,4,1,0,0,0,0,0,1⟩]⟩,
    ⟨-1,2,8,10,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 2 2,.s 2 2]⟩,
    ⟨-1,2,9,11,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 0 2,.s 0 2]⟩,
    ⟨-1,2,10,10,[[.f ⟨10,16,0,0,0,0,0,0,0⟩,.f ⟨21,4,1,0,0,0,0,0,0⟩],[.f ⟨10,5,0,0,0,0,0,0,0⟩,.f ⟨21,29,1,0,0,0,0,0,0⟩],[.s 8 0,.s 8 0]],[.f ⟨10,5,0,0,0,0,0,0,2⟩,.f ⟨21,29,1,0,0,0,0,0,2⟩]⟩,
    ⟨-1,2,11,12,[[.s 9 0,.s 9 0],[.f ⟨20,30,0,0,0,0,0,0,0⟩,.f ⟨20,30,0,0,0,1,0,1,0⟩],[.f ⟨8,19,0,0,0,0,0,0,0⟩,.f ⟨20,19,0,0,0,1,0,0,0⟩]],[.s 9 2,.s 9 2]⟩,
    ⟨-2,4,0,20,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 14 0,.s 14 0]⟩,
    ⟨-2,4,1,22,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 15 0,.s 15 0]⟩,
    ⟨-2,4,2,19,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 18 2,.s 18 2]⟩,
    ⟨-2,4,3,21,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 20 1,.s 20 1]⟩,
    ⟨-2,4,4,20,[[.s 12 0,.s 12 0],[.f ⟨20,43,0,0,0,0,0,0,0⟩,.f ⟨20,43,0,0,0,1,0,1,0⟩],[.f ⟨20,46,0,0,0,0,0,0,0⟩,.f ⟨20,46,0,0,0,1,0,1,0⟩]],[.f ⟨20,46,0,0,0,0,0,0,0⟩,.f ⟨20,46,0,0,0,1,0,1,0⟩]⟩,
    ⟨-2,4,5,23,[[.s 13 0,.s 13 0],[.f ⟨20,6,0,0,0,0,0,0,0⟩,.f ⟨20,6,0,0,0,1,0,1,0⟩],[.f ⟨20,10,0,0,0,0,0,0,0⟩,.f ⟨20,10,0,0,0,1,0,1,0⟩]],[.s 13 1,.s 13 1]⟩,
    ⟨-2,4,6,18,[[.f ⟨21,41,0,0,0,0,0,0,0⟩,.f ⟨21,41,1,0,1,0,0,0,0⟩],[.f ⟨21,47,0,0,0,0,0,0,0⟩,.f ⟨21,47,1,0,1,0,0,0,0⟩],[.s 14 0,.s 14 0]],[.f ⟨21,47,0,0,0,0,0,0,1⟩,.f ⟨21,47,1,0,1,0,0,0,1⟩]⟩,
    ⟨-2,4,7,22,[[.f ⟨21,16,0,0,0,0,0,0,0⟩,.f ⟨21,16,1,0,1,0,0,0,0⟩],[.f ⟨21,23,0,0,0,0,0,0,0⟩,.f ⟨21,23,1,0,1,0,0,0,0⟩],[.s 15 0,.s 15 0]],[.f ⟨21,16,0,0,0,0,0,0,1⟩,.f ⟨21,16,1,0,1,0,0,0,1⟩]⟩,
    ⟨-2,4,8,20,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 14 2,.s 14 2]⟩,
    ⟨-2,4,9,21,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 12 2,.s 12 2]⟩,
    ⟨-2,4,10,20,[[.f ⟨21,16,0,0,0,0,0,0,0⟩,.f ⟨21,16,1,0,1,0,0,0,0⟩],[.f ⟨21,41,0,0,0,0,0,0,0⟩,.f ⟨21,41,1,0,1,0,0,0,0⟩],[.s 20 0,.s 20 0]],[.f ⟨21,41,0,0,0,0,0,0,2⟩,.f ⟨21,41,1,0,1,0,0,0,2⟩]⟩,
    ⟨-2,4,11,22,[[.s 21 0,.s 21 0],[.f ⟨20,6,0,0,0,0,0,0,0⟩,.f ⟨20,6,0,0,0,1,0,1,0⟩],[.f ⟨20,43,0,0,0,0,0,0,0⟩,.f ⟨20,43,0,0,0,1,0,1,0⟩]],[.s 21 2,.s 21 2]⟩],20,0⟩,
  ⟨1,-2,2,0,0,[(-1,-1,0),(1,1,0),(-1,1,2)],-1,1,2,4,0,0,0,0,
   [⟨-1,1,0,6,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 4 0,.s 4 0]⟩,
    ⟨-1,1,1,8,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 9 1,.s 9 1]⟩,
    ⟨-1,1,2,7,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 0 0,.s 0 0]⟩,
    ⟨-1,1,3,9,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 1 0,.s 1 0]⟩,
    ⟨-1,1,4,5,[[.s 0 0,.s 0 0],[.f ⟨8,7,0,0,0,0,0,0,0⟩,.f ⟨21,43,0,0,0,1,0,0,0⟩],[.f ⟨8,10,0,0,0,0,0,0,0⟩,.f ⟨21,46,0,0,0,1,0,0,0⟩]],[.f ⟨8,10,0,0,0,0,0,0,0⟩,.f ⟨21,46,0,0,0,1,0,0,0⟩]⟩,
    ⟨-1,1,5,9,[[.s 1 0,.s 1 0],[.f ⟨9,6,0,0,0,0,0,0,0⟩,.f ⟨21,18,0,0,0,1,0,0,0⟩],[.f ⟨9,10,0,0,0,0,0,0,0⟩,.f ⟨21,22,0,0,0,1,0,0,0⟩]],[.s 1 1,.s 1 1]⟩,
    ⟨-1,1,6,6,[[.f ⟨12,5,0,0,0,0,0,0,0⟩,.f ⟨22,41,1,0,0,0,0,0,0⟩],[.f ⟨12,11,0,0,0,0,0,0,0⟩,.f ⟨22,47,1,0,0,0,0,0,0⟩],[.s 2 0,.s 2 0]],[.f ⟨12,11,0,0,0,0,0,0,1⟩,.f ⟨22,47,1,0,0,0,0,0,1⟩]⟩,
    ⟨-1,1,7,10,[[.f ⟨11,4,0,0,0,0,0,0,0⟩,.f ⟨22,28,1,0,0,0,0,0,0⟩],[.f ⟨11,11,0,0,0,0,0,0,0⟩,.f ⟨22,35,1,0,0,0,0,0,0⟩],[.s 3 0,.s 3 0]],[.f ⟨11,4,0,0,0,0,0,0,1⟩,.f ⟨22,28,1,0,0,0,0,0,1⟩]⟩,
    ⟨-1,1,8,8,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 2 2,.s 2 2]⟩,
    ⟨-1,1,9,7,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 0 2,.s 0 2]⟩,
    ⟨-1,1,10,8,[[.f ⟨11,4,0,0,0,0,0,0,0⟩,.f ⟨22,28,1,0,0,0,0,0,0⟩],[.f ⟨12,5,0,0,0,0,0,0,0⟩,.f ⟨22,41,1,0,0,0,0,0,0⟩],[.s 8 0,.s 8 0]],[.f ⟨12,5,0,0,0,0,0,0,2⟩,.f ⟨22,41,1,0,0,0,0,0,2⟩]⟩,
    ⟨-1,1,11,7,[[.s 9 0,.s 9 0],[.f ⟨9,6,0,0,0,0,0,0,0⟩,.f ⟨21,18,0,0,0,1,0,0,0⟩],[.f ⟨8,7,0,0,0,0,0,0,0⟩,.f ⟨21,43,0,0,0,1,0,0,0⟩]],[.f ⟨8,7,0,0,0,0,0,0,1⟩,.f ⟨21,43,0,0,0,1,0,0,1⟩]⟩,
    ⟨-2,2,0,12,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 16 0,.s 16 0]⟩,
    ⟨-2,2,1,14,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 21 1,.s 21 1]⟩,
    ⟨-2,2,2,13,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 12 0,.s 12 0]⟩,
    ⟨-2,2,3,15,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 13 0,.s 13 0]⟩,
    ⟨-2,2,4,11,[[.s 12 0,.s 12 0],[.f ⟨9,7,0,0,0,0,0,0,0⟩,.f ⟨21,19,0,0,0,1,0,0,0⟩],[.f ⟨9,10,0,0,0,0,0,0,0⟩,.f ⟨21,22,0,0,0,1,0,0,0⟩]],[.f ⟨9,10,0,0,0,0,0,0,0⟩,.f ⟨21,22,0,0,0,1,0,0,0⟩]⟩,
    ⟨-2,2,5,15,[[.s 13 0,.s 13 0],[.f ⟨21,42,0,0,0,0,0,0,0⟩,.f ⟨21,42,0,0,0,1,0,1,0⟩],[.f ⟨21,46,0,0,0,0,0,0,0⟩,.f ⟨21,46,0,0,0,1,0,1,0⟩]],[.s 13 1,.s 13 1]⟩,
    ⟨-2,2,6,12,[[.f ⟨11,5,0,0,0,0,0,0,0⟩,.f ⟨22,29,1,0,0,0,0,0,0⟩],[.f ⟨11,11,0,0,0,0,0,0,0⟩,.f ⟨22,35,1,0,0,0,0,0,0⟩],[.s 14 0,.s 14 0]],[.f ⟨11,11,0,0,0,0,0,0,1⟩,.f ⟨22,35,1,0,0,0,0,0,1⟩]⟩,
    ⟨-2,2,7,16,[[.f ⟨22,40,0,0,0,0,0,0,0⟩,.f ⟨22,40,1,0,1,0,0,0,0⟩],[.f ⟨22,47,0,0,0,0,0,0,0⟩,.f ⟨22,47,1,0,1,0,0,0,0⟩],[.s 15 0,.s 15 0]],[.f ⟨22,40,0,0,0,0,0,0,1⟩,.f ⟨22,40,1,0,1,0,0,0,1⟩]⟩,
    ⟨-2,2,8,14,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 14 2,.s 14 2]⟩,
    ⟨-2,2,9,13,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 12 2,.s 12 2]⟩,
    ⟨-2,2,10,14,[[.f ⟨22,40,0,0,0,0,0,0,0⟩,.f ⟨22,40,1,0,1,0,0,0,0⟩],[.f ⟨11,5,0,0,0,0,0,0,0⟩,.f ⟨22,29,1,0,0,0,0,0,0⟩],[.s 20 0,.s 20 0]],[.f ⟨11,5,0,0,0,0,0,0,2⟩,.f ⟨22,29,1,0,0,0,0,0,2⟩]⟩,
    ⟨-2,2,11,13,[[.s 21 0,.s 21 0],[.f ⟨21,42,0,0,0,0,0,0,0⟩,.f ⟨21,42,0,0,0,1,0,1,0⟩],[.f ⟨9,7,0,0,0,0,0,0,0⟩,.f ⟨21,19,0,0,0,1,0,0,0⟩]],[.f ⟨9,7,0,0,0,0,0,0,1⟩,.f ⟨21,19,0,0,0,1,0,0,1⟩]⟩],12,0⟩,
  ⟨1,-4,2,0,0,[(-1,-2,0),(1,2,0),(-2,1,5)],-2,1,5,10,0,0,0,0,
   [⟨-2,1,0,10,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 4 0,.s 4 0]⟩,
    ⟨-2,1,1,12,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 9 1,.s 9 1]⟩,
    ⟨-2,1,2,11,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 0 0,.s 0 0]⟩,
    ⟨-2,1,3,13,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 1 0,.s 1 0]⟩,
    ⟨-2,1,4,9,[[.s 0 0,.s 0 0],[.f ⟨10,7,0,0,0,0,0,0,0⟩,.f ⟨22,19,0,0,0,1,0,0,0⟩],[.f ⟨10,10,0,0,0,0,0,0,0⟩,.f ⟨22,22,0,0,0,1,0,0,0⟩]],[.f ⟨10,10,0,0,0,0,0,0,0⟩,.f ⟨22,22,0,0,0,1,0,0,0⟩]⟩,
    ⟨-2,1,5,13,[[.s 1 0,.s 1 0],[.f ⟨10,18,0,0,0,0,0,0,0⟩,.f ⟨22,6,0,0,0,1,0,0,0⟩],[.f ⟨10,22,0,0,0,0,0,0,0⟩,.f ⟨22,10,0,0,0,1,0,0,0⟩]],[.s 1 1,.s 1 1]⟩,
    ⟨-2,1,6,11,[[.f ⟨12,17,0,0,0,0,0,0,0⟩,.f ⟨23,5,1,0,0,0,0,0,0⟩],[.f ⟨12,23,0,0,0,0,0,0,0⟩,.f ⟨23,11,1,0,0,0,0,0,0⟩],[.s 2 0,.s 2 0]],[.f ⟨12,23,0,0,0,0,0,0,1⟩,.f ⟨23,11,1,0,0,0,0,0,1⟩]⟩,
    ⟨-2,1,7,14,[[.f ⟨23,40,0,0,0,0,0,0,0⟩,.f ⟨23,40,1,0,1,0,0,0,0⟩],[.f ⟨23,47,0,0,0,0,0,0,0⟩,.f ⟨23,47,1,0,1,0,0,0,0⟩],[.s 3 0,.s 3 0]],[.s 3 1,.s 3 1]⟩,
    ⟨-2,1,8,12,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 2 2,.s 2 2]⟩,
    ⟨-2,1,9,11,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 0 2,.s 0 2]⟩,
    ⟨-2,1,10,13,[[.f ⟨23,40,0,0,0,0,0,0,0⟩,.f ⟨23,40,1,0,1,0,0,0,0⟩],[.f ⟨12,17,0,0,0,0,0,0,0⟩,.f ⟨23,5,1,0,0,0,0,0,0⟩],[.s 8 0,.s 8 0]],[.f ⟨12,17,0,0,0,0,0,0,2⟩,.f ⟨23,5,1,0,0,0,0,0,2⟩]⟩,
    ⟨-2,1,11,11,[[.s 9 0,.s 9 0],[.f ⟨10,18,0,0,0,0,0,0,0⟩,.f ⟨22,6,0,0,0,1,0,0,0⟩],[.f ⟨10,7,0,0,0,0,0,0,0⟩,.f ⟨22,19,0,0,0,1,0,0,0⟩]],[.f ⟨10,7,0,0,0,0,0,0,1⟩,.f ⟨22,19,0,0,0,1,0,0,1⟩]⟩,
    ⟨-4,2,0,20,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 16 0,.s 16 0]⟩,
    ⟨-4,2,1,22,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 21 1,.s 21 1]⟩,
    ⟨-4,2,2,21,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 12 0,.s 12 0]⟩,
    ⟨-4,2,3,23,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 13 0,.s 13 0]⟩,
    ⟨-4,2,4,19,[[.s 12 0,.s 12 0],[.f ⟨22,43,0,0,0,0,0,0,0⟩,.f ⟨22,43,0,0,0,1,0,1,0⟩],[.f ⟨22,46,0,0,0,0,0,0,0⟩,.f ⟨22,46,0,0,0,1,0,1,0⟩]],[.f ⟨22,46,0,0,0,0,0,0,0⟩,.f ⟨22,46,0,0,0,1,0,1,0⟩]⟩,
    ⟨-4,2,5,23,[[.s 13 0,.s 13 0],[.f ⟨22,30,0,0,0,0,0,0,0⟩,.f ⟨22,30,0,0,0,1,0,1,0⟩],[.f ⟨22,34,0,0,0,0,0,0,0⟩,.f ⟨22,34,0,0,0,1,0,1,0⟩]],[.s 13 1,.s 13 1]⟩,
    ⟨-4,2,6,21,[[.f ⟨23,29,0,0,0,0,0,0,0⟩,.f ⟨23,29,1,0,1,0,0,0,0⟩],[.f ⟨23,35,0,0,0,0,0,0,0⟩,.f ⟨23,35,1,0,1,0,0,0,0⟩],[.s 14 0,.s 14 0]],[.f ⟨23,35,0,0,0,0,0,0,1⟩,.f ⟨23,35,1,0,1,0,0,0,1⟩]⟩,
    ⟨-4,2,7,24,[[.f ⟨23,16,0,0,0,0,0,0,0⟩,.f ⟨23,16,1,0,1,0,0,0,0⟩],[.f ⟨23,23,0,0,0,0,0,0,0⟩,.f ⟨23,23,1,0,1,0,0,0,0⟩],[.s 15 0,.s 15 0]],[.s 15 1,.s 15 1]⟩,
    ⟨-4,2,8,22,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 14 2,.s 14 2]⟩,
    ⟨-4,2,9,21,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 12 2,.s 12 2]⟩,
    ⟨-4,2,10,23,[[.f ⟨23,16,0,0,0,0,0,0,0⟩,.f ⟨23,16,1,0,1,0,0,0,0⟩],[.f ⟨23,29,0,0,0,0,0,0,0⟩,.f ⟨23,29,1,0,1,0,0,0,0⟩],[.s 20 0,.s 20 0]],[.f ⟨23,29,0,0,0,0,0,0,2⟩,.f ⟨23,29,1,0,1,0,0,0,2⟩]⟩,
    ⟨-4,2,11,21,[[.s 21 0,.s 21 0],[.f ⟨22,30,0,0,0,0,0,0,0⟩,.f ⟨22,30,0,0,0,1,0,1,0⟩],[.f ⟨22,43,0,0,0,0,0,0,0⟩,.f ⟨22,43,0,0,0,1,0,1,0⟩]],[.f ⟨22,43,0,0,0,0,0,0,1⟩,.f ⟨22,43,0,0,0,1,0,1,1⟩]⟩],20,0⟩,
  ⟨1,-2,0,0,0,[(0,-1,0),(0,1,0),(-1,0,1)],-1,0,1,2,0,0,0,0,
   [⟨-1,0,0,5,[[.s 2 0,.s 2 0],[.s 4 0,.s 4 0],[.s 9 0,.s 9 0]],[.s 4 0,.s 4 0]⟩,
    ⟨-1,0,1,7,[[.s 3 0,.s 3 0],[.s 5 0,.s 5 0],[.s 9 0,.s 9 0]],[.s 9 1,.s 9 1]⟩,
    ⟨-1,0,2,6,[[.s 0 0,.s 0 0],[.s 6 0,.s 6 0],[.s 8 0,.s 8 0]],[.s 0 0,.s 0 0]⟩,
    ⟨-1,0,3,8,[[.s 1 0,.s 1 0],[.s 7 0,.s 7 0],[.s 8 0,.s 8 0]],[.s 1 0,.s 1 0]⟩,
    ⟨-1,0,4,4,[[.s 0 0,.s 0 0],[.f ⟨0,7,0,0,0,0,0,0,0⟩,.s 19 0],[.f ⟨0,10,0,0,0,0,0,0,0⟩,.s 22 0]],[.f ⟨0,10,0,0,0,0,0,0,0⟩,.s 22 0]⟩,
    ⟨-1,0,5,7,[[.s 1 0,.s 1 0],[.f ⟨10,6,0,0,0,0,0,0,0⟩,.f ⟨23,42,0,0,0,1,0,0,0⟩],[.f ⟨10,10,0,0,0,0,0,0,0⟩,.f ⟨23,46,0,0,0,1,0,0,0⟩]],[.f ⟨10,6,0,0,0,0,0,0,0⟩,.f ⟨23,42,0,0,0,1,0,0,0⟩]⟩,
    ⟨-1,0,6,7,[[.f ⟨1,5,0,0,0,0,0,0,0⟩,.f ⟨24,29,1,0,0,0,0,0,0⟩],[.f ⟨1,11,0,0,0,0,0,0,0⟩,.f ⟨24,35,1,0,0,0,0,0,0⟩],[.s 2 0,.s 2 0]],[.s 2 1,.s 2 1]⟩,
    ⟨-1,0,7,9,[[.s 16 0,.s 16 0],[.s 23 0,.s 23 0],[.s 3 0,.s 3 0]],[.s 3 1,.s 3 1]⟩,
    ⟨-1,0,8,7,[[.s 2 0,.s 2 0],[.s 3 0,.s 3 0],[.s 10 0,.s 10 0]],[.s 2 2,.s 2 2]⟩,
    ⟨-1,0,9,6,[[.s 0 0,.s 0 0],[.s 1 0,.s 1 0],[.s 11 0,.s 11 0]],[.s 0 2,.s 0 2]⟩,
    ⟨-1,0,10,8,[[.s 16 0,.s 16 0],[.f ⟨1,5,0,0,0,0,0,0,0⟩,.f ⟨24,29,1,0,0,0,0,0,0⟩],[.s 8 0,.s 8 0]],[.s 8 2,.s 8 2]⟩,
    ⟨-1,0,11,5,[[.s 9 0,.s 9 0],[.f ⟨10,6,0,0,0,0,0,0,0⟩,.f ⟨23,42,0,0,0,1,0,0,0⟩],[.f ⟨0,7,0,0,0,0,0,0,0⟩,.s 19 0]],[.f ⟨0,7,0,0,0,0,0,0,1⟩,.s 19 1]⟩,
    ⟨-2,0,0,10,[[.s 14 0,.s 14 0],[.s 16 0,.s 16 0],[.s 21 0,.s 21 0]],[.s 16 0,.s 16 0]⟩,
    ⟨-2,0,1,12,[[.s 15 0,.s 15 0],[.s 17 0,.s 17 0],[.s 21 0,.s 21 0]],[.s 21 1,.s 21 1]⟩,
    ⟨-2,0,2,11,[[.s 12 0,.s 12 0],[.s 18 0,.s 18 0],[.s 20 0,.s 20 0]],[.s 12 0,.s 12 0]⟩,
    ⟨-2,0,3,13,[[.s 13 0,.s 13 0],[.s 19 0,.s 19 0],[.s 20 0,.s 20 0]],[.s 13 0,.s 13 0]⟩,
    ⟨-2,0,4,9,[[.s 12 0,.s 12 0],[.s 7 0,.s 7 0],[.s 10 0,.s 10 0]],[.s 10 0,.s 10 0]⟩,
    ⟨-2,0,5,12,[[.s 13 0,.s 13 0],[.f ⟨11,6,0,0,0,0,0,0,0⟩,.f ⟨23,30,0,0,0,1,0,0,0⟩],[.f ⟨11,10,0,0,0,0,0,0,0⟩,.f ⟨23,34,0,0,0,1,0,0,0⟩]],[.f ⟨11,6,0,0,0,0,0,0,0⟩,.f ⟨23,30,0,0,0,1,0,0,0⟩]⟩,
    ⟨-2,0,6,12,[[.f ⟨24,41,0,0,0,0,0,0,0⟩,.f ⟨24,41,1,0,1,0,0,0,0⟩],[.f ⟨24,47,0,0,0,0,0,0,0⟩,.f ⟨24,47,1,0,1,0,0,0,0⟩],[.s 14 0,.s 14 0]],[.s 14 1,.s 14 1]⟩,
    ⟨-2,0,7,14,[[.s 4 0,.s 4 0],[.s 11 0,.s 11 0],[.s 15 0,.s 15 0]],[.s 15 1,.s 15 1]⟩,
    ⟨-2,0,8,12,[[.s 14 0,.s 14 0],[.s 15 0,.s 15 0],[.s 22 0,.s 22 0]],[.s 14 2,.s 14 2]⟩,
    ⟨-2,0,9,11,[[.s 12 0,.s 12 0],[.s 13 0,.s 13 0],[.s 23 0,.s 23 0]],[.s 12 2,.s 12 2]⟩,
    ⟨-2,0,10,13,[[.s 4 0,.s 4 0],[.f ⟨24,41,0,0,0,0,0,0,0⟩,.f ⟨24,41,1,0,1,0,0,0,0⟩],[.s 20 0,.s 20 0]],[.s 20 2,.s 20 2]⟩,
    ⟨-2,0,11,10,[[.s 21 0,.s 21 0],[.f ⟨11,6,0,0,0,0,0,0,0⟩,.f ⟨23,30,0,0,0,1,0,0,0⟩],[.s 7 0,.s 7 0]],[.s 7 1,.s 7 1]⟩],10,0⟩,
  ⟨2,-2,-2,0,-2,[(-2,0,1),(2,-2,1)],-2,0,1,4,2,-2,1,4,
   [⟨-2,-4,0,26,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 4 0,.s 4 0,.s 4 0,.s 4 0]⟩,
    ⟨-2,-4,1,25,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 5 0,.s 5 0,.s 5 0,.s 5 0]⟩,
    ⟨-2,-4,2,27,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 0 0,.s 0 0,.s 0 0,.s 0 0]⟩,
    ⟨-2,-4,3,26,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 1 0,.s 1 0,.s 1 0,.s 1 0]⟩,
    ⟨-2,-4,4,25,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 43 0,.s 43 0,.s 43 0,.s 43 0]⟩,
    ⟨-2,-4,5,24,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 18 0,.s 18 0,.s 18 0,.s 18 0]⟩,
    ⟨-2,-4,6,28,[[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.s 2 1,.s 2 1,.s 2 1,.s 2 1]⟩,
    ⟨-2,-4,7,27,[[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.s 3 1,.s 3 1,.s 3 1,.s 3 1]⟩,
    ⟨-2,-4,8,27,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 3 2,.s 3 2,.s 3 2,.s 3 2]⟩,
    ⟨-2,-4,9,25,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]⟩,
    ⟨-2,-4,10,28,[[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 8 2,.s 8 2,.s 8 2,.s 8 2]⟩,
    ⟨-2,-4,11,24,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0]],[.s 18 1,.s 18 1,.s 18 1,.s 18 1]⟩,
    ⟨-2,-3,0,21,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 16 0,.s 16 0,.s 16 0,.s 16 0]⟩,
    ⟨-2,-3,1,20,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 17 0,.s 17 0,.s 17 0,.s 17 0]⟩,
    ⟨-2,-3,2,22,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 12 0,.s 12 0,.s 12 0,.s 12 0]⟩,
    ⟨-2,-3,3,21,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 13 0,.s 13 0,.s 13 0,.s 13 0]⟩,
    ⟨-2,-3,4,20,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 31 0,.s 31 0,.s 31 0,.s 31 0]⟩,
    ⟨-2,-3,5,19,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.f ⟨1,18,0,0,0,0,0,0,0⟩,.f ⟨1,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0],[.f ⟨1,22,0,0,0,0,0,0,0⟩,.f ⟨1,22,1,0,1,0,0,0,0⟩,.s 10 0,.s 10 0]],[.f ⟨1,18,0,0,0,0,0,0,0⟩,.f ⟨1,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0]⟩,
    ⟨-2,-3,6,23,[[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.s 14 1,.s 14 1,.s 14 1,.s 14 1]⟩,
    ⟨-2,-3,7,22,[[.f ⟨1,4,0,0,1,0,0,0,0⟩,.f ⟨1,4,1,0,2,0,0,0,0⟩,.s 28 0,.s 28 0],[.f ⟨1,11,0,0,1,0,0,0,0⟩,.f ⟨1,11,1,0,2,0,0,0,0⟩,.s 35 0,.s 35 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.s 15 1,.s 15 1,.s 15 1,.s 15 1]⟩,
    ⟨-2,-3,8,22,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 15 2,.s 15 2,.s 15 2,.s 15 2]⟩,
    ⟨-2,-3,9,20,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]⟩,
    ⟨-2,-3,10,23,[[.f ⟨1,4,0,0,1,0,0,0,0⟩,.f ⟨1,4,1,0,2,0,0,0,0⟩,.s 28 0,.s 28 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 20 2,.s 20 2,.s 20 2,.s 20 2]⟩,
    ⟨-2,-3,11,19,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.f ⟨1,18,0,0,0,0,0,0,0⟩,.f ⟨1,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0]],[.f ⟨1,18,0,0,0,0,0,0,1⟩,.f ⟨1,18,1,0,1,0,0,0,1⟩,.s 6 1,.s 6 1]⟩,
    ⟨-1,-3,0,18,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 28 0,.s 28 0,.s 28 0,.s 28 0]⟩,
    ⟨-1,-3,1,17,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 29 0,.s 29 0,.s 29 0,.s 29 0]⟩,
    ⟨-1,-3,2,19,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 24 0,.s 24 0,.s 24 0,.s 24 0]⟩,
    ⟨-1,-3,3,18,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 25 0,.s 25 0,.s 25 0,.s 25 0]⟩,
    ⟨-1,-3,4,17,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.f ⟨2,7,0,0,1,0,0,0,0⟩,.s 19 0,.f ⟨2,7,0,1,2,0,0,0,0⟩,.s 19 0],[.f ⟨2,10,0,0,1,0,0,0,0⟩,.s 22 0,.f ⟨2,10,0,1,2,0,0,0,0⟩,.s 22 0]],[.f ⟨2,7,0,0,1,0,0,0,0⟩,.s 19 0,.f ⟨2,7,0,1,2,0,0,0,0⟩,.s 19 0]⟩,
    ⟨-1,-3,5,16,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 42 0,.s 42 0,.s 42 0,.s 42 0]⟩,
    ⟨-1,-3,6,20,[[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.s 26 1,.s 26 1,.s 26 1,.s 26 1]⟩,
    ⟨-1,-3,7,19,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.s 27 1,.s 27 1,.s 27 1,.s 27 1]⟩,
    ⟨-1,-3,8,19,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 27 2,.s 27 2,.s 27 2,.s 27 2]⟩,
    ⟨-1,-3,9,17,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]⟩,
    ⟨-1,-3,10,20,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 32 2,.s 32 2,.s 32 2,.s 32 2]⟩,
    ⟨-1,-3,11,16,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.f ⟨2,7,0,0,1,0,0,0,0⟩,.s 19 0,.f ⟨2,7,0,1,2,0,0,0,0⟩,.s 19 0]],[.s 42 1,.s 42 1,.s 42 1,.s 42 1]⟩,
    ⟨-1,-2,0,13,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 40 0,.s 40 0,.s 40 0,.s 40 0]⟩,
    ⟨-1,-2,1,12,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 41 0,.s 41 0,.s 41 0,.s 41 0]⟩,
    ⟨-1,-2,2,14,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 36 0,.s 36 0,.s 36 0,.s 36 0]⟩,
    ⟨-1,-2,3,13,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 37 0,.s 37 0,.s 37 0,.s 37 0]⟩,
    ⟨-1,-2,4,12,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.f ⟨2,19,0,0,0,0,0,0,0⟩,.s 7 0,.f ⟨2,19,0,1,1,0,0,0,0⟩,.s 7 0],[.f ⟨2,22,0,0,0,0,0,0,0⟩,.s 10 0,.f ⟨2,22,0,1,1,0,0,0,0⟩,.s 10 0]],[.f ⟨2,19,0,0,0,0,0,0,0⟩,.s 7 0,.f ⟨2,19,0,1,1,0,0,0,0⟩,.s 7 0]⟩,
    ⟨-1,-2,5,11,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.f ⟨1,6,0,0,0,0,0,0,0⟩,.f ⟨1,6,1,0,1,0,0,0,0⟩,.s 30 0,.s 30 0],[.f ⟨1,10,0,0,0,0,0,0,0⟩,.f ⟨1,10,1,0,1,0,0,0,0⟩,.s 34 0,.s 34 0]],[.f ⟨1,6,0,0,0,0,0,0,0⟩,.f ⟨1,6,1,0,1,0,0,0,0⟩,.s 30 0,.s 30 0]⟩,
    ⟨-1,-2,6,15,[[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.s 38 1,.s 38 1,.s 38 1,.s 38 1]⟩,
    ⟨-1,-2,7,14,[[.f ⟨1,16,0,0,0,0,0,0,0⟩,.f ⟨1,16,1,0,1,0,0,0,0⟩,.s 4 0,.s 4 0],[.f ⟨1,23,0,0,0,0,0,0,0⟩,.f ⟨1,23,1,0,1,0,0,0,0⟩,.s 11 0,.s 11 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.s 39 1,.s 39 1,.s 39 1,.s 39 1]⟩,
    ⟨-1,-2,8,14,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 39 2,.s 39 2,.s 39 2,.s 39 2]⟩,
    ⟨-1,-2,9,12,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]⟩,
    ⟨-1,-2,10,15,[[.f ⟨1,16,0,0,0,0,0,0,0⟩,.f ⟨1,16,1,0,1,0,0,0,0⟩,.s 4 0,.s 4 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 44 2,.s 44 2,.s 44 2,.s 44 2]⟩,
    ⟨-1,-2,11,11,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.f ⟨1,6,0,0,0,0,0,0,0⟩,.f ⟨1,6,1,0,1,0,0,0,0⟩,.s 30 0,.s 30 0],[.f ⟨2,19,0,0,0,0,0,0,0⟩,.s 7 0,.f ⟨2,19,0,1,1,0,0,0,0⟩,.s 7 0]],[.f ⟨1,6,0,0,0,0,0,0,1⟩,.f ⟨1,6,1,0,1,0,0,0,1⟩,.s 30 1,.s 30 1]⟩],16,10⟩,
  ⟨2,0,-2,2,-4,[(-4,-2,1),(2,0,1)],-4,-2,1,4,2,0,1,4,
   [⟨1,-4,0,20,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]⟩,
    ⟨1,-4,1,18,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 5 0,.s 5 0,.s 5 0,.s 5 0]⟩,
    ⟨1,-4,2,21,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 0 0,.s 0 0,.s 0 0,.s 0 0]⟩,
    ⟨1,-4,3,19,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 1 0,.s 1 0,.s 1 0,.s 1 0]⟩,
    ⟨1,-4,4,20,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.f ⟨3,19,0,0,0,0,0,0,0⟩,.s 31 0,.f ⟨3,19,0,1,1,0,0,0,0⟩,.s 31 0],[.f ⟨3,22,0,0,0,0,0,0,0⟩,.s 34 0,.f ⟨3,22,0,1,1,0,0,0,0⟩,.s 34 0]],[.f ⟨3,19,0,0,0,0,0,0,0⟩,.s 31 0,.f ⟨3,19,0,1,1,0,0,0,0⟩,.s 31 0]⟩,
    ⟨1,-4,5,17,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 22 1,.s 22 1,.s 22 1,.s 22 1]⟩,
    ⟨1,-4,6,22,[[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.s 2 1,.s 2 1,.s 2 1,.s 2 1]⟩,
    ⟨1,-4,7,19,[[.f ⟨2,16,0,0,1,0,0,0,0⟩,.f ⟨2,16,1,0,2,0,0,0,0⟩,.s 28 0,.s 28 0],[.f ⟨2,23,0,0,1,0,0,0,0⟩,.f ⟨2,23,1,0,2,0,0,0,0⟩,.s 35 0,.s 35 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.f ⟨2,23,0,0,1,0,0,0,2⟩,.f ⟨2,23,1,0,2,0,0,0,2⟩,.s 35 2,.s 35 2]⟩,
    ⟨1,-4,8,20,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 3 2,.s 3 2,.s 3 2,.s 3 2]⟩,
    ⟨1,-4,9,19,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 1 2,.s 1 2,.s 1 2,.s 1 2]⟩,
    ⟨1,-4,10,21,[[.f ⟨2,16,0,0,1,0,0,0,0⟩,.f ⟨2,16,1,0,2,0,0,0,0⟩,.s 28 0,.s 28 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.f ⟨2,16,0,0,1,0,0,0,2⟩,.f ⟨2,16,1,0,2,0,0,0,2⟩,.s 28 2,.s 28 2]⟩,
    ⟨1,-4,11,18,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.f ⟨3,19,0,0,0,0,0,0,0⟩,.s 31 0,.f ⟨3,19,0,1,1,0,0,0,0⟩,.s 31 0]],[.s 18 1,.s 18 1,.s 18 1,.s 18 1]⟩,
    ⟨1,-3,0,15,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]⟩,
    ⟨1,-3,1,13,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 17 0,.s 17 0,.s 17 0,.s 17 0]⟩,
    ⟨1,-3,2,16,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 12 0,.s 12 0,.s 12 0,.s 12 0]⟩,
    ⟨1,-3,3,14,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 13 0,.s 13 0,.s 13 0,.s 13 0]⟩,
    ⟨1,-3,4,15,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.f ⟨15,7,0,0,0,0,0,0,0⟩,.s 43 0,.f ⟨15,7,0,1,1,0,0,0,0⟩,.s 43 0],[.f ⟨15,10,0,0,0,0,0,0,0⟩,.s 46 0,.f ⟨15,10,0,1,1,0,0,0,0⟩,.s 46 0]],[.f ⟨15,7,0,0,0,0,0,0,0⟩,.s 43 0,.f ⟨15,7,0,1,1,0,0,0,0⟩,.s 43 0]⟩,
    ⟨1,-3,5,12,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.f ⟨3,6,0,0,0,0,0,0,0⟩,.s 6 0,.f ⟨3,6,0,1,1,0,0,0,0⟩,.s 6 0],[.f ⟨3,10,0,0,0,0,0,0,0⟩,.s 10 0,.f ⟨3,10,0,1,1,0,0,0,0⟩,.s 10 0]],[.f ⟨3,10,0,0,0,0,0,0,1⟩,.s 10 1,.f ⟨3,10,0,1,1,0,0,0,1⟩,.s 10 1]⟩,
    ⟨1,-3,6,17,[[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.s 14 1,.s 14 1,.s 14 1,.s 14 1]⟩,
    ⟨1,-3,7,14,[[.f ⟨2,4,0,0,1,0,0,0,0⟩,.f ⟨2,4,1,0,2,0,0,0,0⟩,.s 40 0,.s 40 0],[.f ⟨2,11,0,0,1,0,0,0,0⟩,.f ⟨2,11,1,0,2,0,0,0,0⟩,.s 47 0,.s 47 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.f ⟨2,11,0,0,1,0,0,0,2⟩,.f ⟨2,11,1,0,2,0,0,0,2⟩,.s 47 2,.s 47 2]⟩,
    ⟨1,-3,8,15,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 15 2,.s 15 2,.s 15 2,.s 15 2]⟩,
    ⟨1,-3,9,14,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 13 2,.s 13 2,.s 13 2,.s 13 2]⟩,
    ⟨1,-3,10,16,[[.f ⟨2,4,0,0,1,0,0,0,0⟩,.f ⟨2,4,1,0,2,0,0,0,0⟩,.s 40 0,.s 40 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.f ⟨2,4,0,0,1,0,0,0,2⟩,.f ⟨2,4,1,0,2,0,0,0,2⟩,.s 40 2,.s 40 2]⟩,
    ⟨1,-3,11,13,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.f ⟨3,6,0,0,0,0,0,0,0⟩,.s 6 0,.f ⟨3,6,0,1,1,0,0,0,0⟩,.s 6 0],[.f ⟨15,7,0,0,0,0,0,0,0⟩,.s 43 0,.f ⟨15,7,0,1,1,0,0,0,0⟩,.s 43 0]],[.f ⟨3,6,0,0,0,0,0,0,1⟩,.s 6 1,.f ⟨3,6,0,1,1,0,0,0,1⟩,.s 6 1]⟩,
    ⟨2,-6,0,30,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]⟩,
    ⟨2,-6,1,28,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 29 0,.s 29 0,.s 29 0,.s 29 0]⟩,
    ⟨2,-6,2,31,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 24 0,.s 24 0,.s 24 0,.s 24 0]⟩,
    ⟨2,-6,3,29,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 25 0,.s 25 0,.s 25 0,.s 25 0]⟩,
    ⟨2,-6,4,30,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.f ⟨3,7,0,0,1,0,0,0,0⟩,.s 7 0,.f ⟨3,7,0,1,2,0,0,0,0⟩,.s 7 0],[.f ⟨3,10,0,0,1,0,0,0,0⟩,.s 10 0,.f ⟨3,10,0,1,2,0,0,0,0⟩,.s 10 0]],[.f ⟨3,7,0,0,1,0,0,0,0⟩,.s 7 0,.f ⟨3,7,0,1,2,0,0,0,0⟩,.s 7 0]⟩,
    ⟨2,-6,5,27,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 46 1,.s 46 1,.s 46 1,.s 46 1]⟩,
    ⟨2,-6,6,32,[[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.s 26 1,.s 26 1,.s 26 1,.s 26 1]⟩,
    ⟨2,-6,7,29,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.s 11 2,.s 11 2,.s 11 2,.s 11 2]⟩,
    ⟨2,-6,8,30,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 27 2,.s 27 2,.s 27 2,.s 27 2]⟩,
    ⟨2,-6,9,29,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 25 2,.s 25 2,.s 25 2,.s 25 2]⟩,
    ⟨2,-6,10,31,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 4 2,.s 4 2,.s 4 2,.s 4 2]⟩,
    ⟨2,-6,11,28,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.f ⟨3,7,0,0,1,0,0,0,0⟩,.s 7 0,.f ⟨3,7,0,1,2,0,0,0,0⟩,.s 7 0]],[.s 42 1,.s 42 1,.s 42 1,.s 42 1]⟩,
    ⟨2,-5,0,25,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]⟩,
    ⟨2,-5,1,23,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 41 0,.s 41 0,.s 41 0,.s 41 0]⟩,
    ⟨2,-5,2,26,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 36 0,.s 36 0,.s 36 0,.s 36 0]⟩,
    ⟨2,-5,3,24,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 37 0,.s 37 0,.s 37 0,.s 37 0]⟩,
    ⟨2,-5,4,25,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.f ⟨15,19,0,0,0,0,0,0,0⟩,.s 19 0,.f ⟨15,19,0,1,1,0,0,0,0⟩,.s 19 0],[.f ⟨15,22,0,0,0,0,0,0,0⟩,.s 22 0,.f ⟨15,22,0,1,1,0,0,0,0⟩,.s 22 0]],[.f ⟨15,19,0,0,0,0,0,0,0⟩,.s 19 0,.f ⟨15,19,0,1,1,0,0,0,0⟩,.s 19 0]⟩,
    ⟨2,-5,5,22,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.f ⟨3,18,0,0,0,0,0,0,0⟩,.s 30 0,.f ⟨3,18,0,1,1,0,0,0,0⟩,.s 30 0],[.f ⟨3,22,0,0,0,0,0,0,0⟩,.s 34 0,.f ⟨3,22,0,1,1,0,0,0,0⟩,.s 34 0]],[.f ⟨3,22,0,0,0,0,0,0,1⟩,.s 34 1,.f ⟨3,22,0,1,1,0,0,0,1⟩,.s 34 1]⟩,
    ⟨2,-5,6,27,[[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.s 38 1,.s 38 1,.s 38 1,.s 38 1]⟩,
    ⟨2,-5,7,24,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.s 23 2,.s 23 2,.s 23 2,.s 23 2]⟩,
    ⟨2,-5,8,25,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 39 2,.s 39 2,.s 39 2,.s 39 2]⟩,
    ⟨2,-5,9,24,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 37 2,.s 37 2,.s 37 2,.s 37 2]⟩,
    ⟨2,-5,10,26,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 16 2,.s 16 2,.s 16 2,.s 16 2]⟩,
    ⟨2,-5,11,23,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.f ⟨3,18,0,0,0,0,0,0,0⟩,.s 30 0,.f ⟨3,18,0,1,1,0,0,0,0⟩,.s 30 0],[.f ⟨15,19,0,0,0,0,0,0,0⟩,.s 19 0,.f ⟨15,19,0,1,1,0,0,0,0⟩,.s 19 0]],[.f ⟨3,18,0,0,0,0,0,0,1⟩,.s 30 1,.f ⟨3,18,0,1,1,0,0,0,1⟩,.s 30 1]⟩],10,20⟩,
  ⟨2,2,-4,2,-2,[(-2,-2,1),(4,2,1)],-2,-2,1,4,4,2,1,4,
   [⟨2,-3,0,16,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]⟩,
    ⟨2,-3,1,14,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 5 0,.s 5 0,.s 5 0,.s 5 0]⟩,
    ⟨2,-3,2,17,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 0 0,.s 0 0,.s 0 0,.s 0 0]⟩,
    ⟨2,-3,3,15,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 1 0,.s 1 0,.s 1 0,.s 1 0]⟩,
    ⟨2,-3,4,17,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.f ⟨4,7,0,0,1,0,0,0,0⟩,.s 19 0,.f ⟨4,7,0,1,2,0,0,0,0⟩,.s 19 0],[.f ⟨4,10,0,0,1,0,0,0,0⟩,.s 22 0,.f ⟨4,10,0,1,2,0,0,0,0⟩,.s 22 0]],[.s 0 1,.s 0 1,.s 0 1,.s 0 1]⟩,
    ⟨2,-3,5,13,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.f ⟨4,18,0,0,0,0,0,0,0⟩,.s 42 0,.f ⟨4,18,0,1,1,0,0,0,0⟩,.s 42 0],[.f ⟨4,22,0,0,0,0,0,0,0⟩,.s 46 0,.f ⟨4,22,0,1,1,0,0,0,0⟩,.s 46 0]],[.f ⟨4,22,0,0,0,0,0,0,1⟩,.s 46 1,.f ⟨4,22,0,1,1,0,0,0,1⟩,.s 46 1]⟩,
    ⟨2,-3,6,18,[[.f ⟨3,17,0,0,0,0,0,0,0⟩,.f ⟨3,17,1,0,1,0,0,0,0⟩,.s 41 0,.s 41 0],[.f ⟨3,23,0,0,0,0,0,0,0⟩,.f ⟨3,23,1,0,1,0,0,0,0⟩,.s 47 0,.s 47 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.f ⟨3,17,0,0,0,0,0,0,1⟩,.f ⟨3,17,1,0,1,0,0,0,1⟩,.s 41 1,.s 41 1]⟩,
    ⟨2,-3,7,14,[[.f ⟨14,16,0,0,0,0,0,0,0⟩,.f ⟨14,16,0,0,0,1,0,1,0⟩,.s 16 0,.s 16 0],[.f ⟨14,23,0,0,0,0,0,0,0⟩,.f ⟨14,23,0,0,0,1,0,1,0⟩,.s 23 0,.s 23 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.f ⟨14,23,0,0,0,0,0,0,2⟩,.f ⟨14,23,0,0,0,1,0,1,2⟩,.s 23 2,.s 23 2]⟩,
    ⟨2,-3,8,16,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 3 2,.s 3 2,.s 3 2,.s 3 2]⟩,
    ⟨2,-3,9,15,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 1 2,.s 1 2,.s 1 2,.s 1 2]⟩,
    ⟨2,-3,10,16,[[.f ⟨14,16,0,0,0,0,0,0,0⟩,.f ⟨14,16,0,0,0,1,0,1,0⟩,.s 16 0,.s 16 0],[.f ⟨3,17,0,0,0,0,0,0,0⟩,.f ⟨3,17,1,0,1,0,0,0,0⟩,.s 41 0,.s 41 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.f ⟨14,16,0,0,0,0,0,0,2⟩,.f ⟨14,16,0,0,0,1,0,1,2⟩,.s 16 2,.s 16 2]⟩,
    ⟨2,-3,11,15,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.f ⟨4,18,0,0,0,0,0,0,0⟩,.s 42 0,.f ⟨4,18,0,1,1,0,0,0,0⟩,.s 42 0],[.f ⟨4,7,0,0,1,0,0,0,0⟩,.s 19 0,.f ⟨4,7,0,1,2,0,0,0,0⟩,.s 19 0]],[.f ⟨4,18,0,0,0,0,0,0,1⟩,.s 42 1,.f ⟨4,18,0,1,1,0,0,0,1⟩,.s 42 1]⟩,
    ⟨3,-5,0,26,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]⟩,
    ⟨3,-5,1,24,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 17 0,.s 17 0,.s 17 0,.s 17 0]⟩,
    ⟨3,-5,2,27,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 12 0,.s 12 0,.s 12 0,.s 12 0]⟩,
    ⟨3,-5,3,25,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 13 0,.s 13 0,.s 13 0,.s 13 0]⟩,
    ⟨3,-5,4,27,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 12 1,.s 12 1,.s 12 1,.s 12 1]⟩,
    ⟨3,-5,5,23,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 34 1,.s 34 1,.s 34 1,.s 34 1]⟩,
    ⟨3,-5,6,28,[[.f ⟨3,5,0,0,1,0,0,0,0⟩,.f ⟨3,5,1,0,2,0,0,0,0⟩,.s 29 0,.s 29 0],[.f ⟨3,11,0,0,1,0,0,0,0⟩,.f ⟨3,11,1,0,2,0,0,0,0⟩,.s 35 0,.s 35 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.f ⟨3,5,0,0,1,0,0,0,1⟩,.f ⟨3,5,1,0,2,0,0,0,1⟩,.s 29 1,.s 29 1]⟩,
    ⟨3,-5,7,24,[[.f ⟨14,40,0,0,0,0,0,0,0⟩,.f ⟨14,40,0,0,0,1,0,1,0⟩,.s 4 0,.s 4 0],[.f ⟨14,47,0,0,0,0,0,0,0⟩,.f ⟨14,47,0,0,0,1,0,1,0⟩,.s 11 0,.s 11 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.f ⟨14,47,0,0,0,0,0,0,2⟩,.f ⟨14,47,0,0,0,1,0,1,2⟩,.s 11 2,.s 11 2]⟩,
    ⟨3,-5,8,26,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 15 2,.s 15 2,.s 15 2,.s 15 2]⟩,
    ⟨3,-5,9,25,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 13 2,.s 13 2,.s 13 2,.s 13 2]⟩,
    ⟨3,-5,10,26,[[.f ⟨14,40,0,0,0,0,0,0,0⟩,.f ⟨14,40,0,0,0,1,0,1,0⟩,.s 4 0,.s 4 0],[.f ⟨3,5,0,0,1,0,0,0,0⟩,.f ⟨3,5,1,0,2,0,0,0,0⟩,.s 29 0,.s 29 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.f ⟨14,40,0,0,0,0,0,0,2⟩,.f ⟨14,40,0,0,0,1,0,1,2⟩,.s 4 2,.s 4 2]⟩,
    ⟨3,-5,11,25,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0]],[.s 30 1,.s 30 1,.s 30 1,.s 30 1]⟩,
    ⟨3,-4,0,22,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]⟩,
    ⟨3,-4,1,20,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 29 0,.s 29 0,.s 29 0,.s 29 0]⟩,
    ⟨3,-4,2,23,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 24 0,.s 24 0,.s 24 0,.s 24 0]⟩,
    ⟨3,-4,3,21,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 25 0,.s 25 0,.s 25 0,.s 25 0]⟩,
    ⟨3,-4,4,23,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.f ⟨4,19,0,0,1,0,0,0,0⟩,.s 43 0,.f ⟨4,19,0,1,2,0,0,0,0⟩,.s 43 0],[.f ⟨4,22,0,0,1,0,0,0,0⟩,.s 46 0,.f ⟨4,22,0,1,2,0,0,0,0⟩,.s 46 0]],[.s 24 1,.s 24 1,.s 24 1,.s 24 1]⟩,
    ⟨3,-4,5,19,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.f ⟨4,6,0,0,1,0,0,0,0⟩,.s 18 0,.f ⟨4,6,0,1,2,0,0,0,0⟩,.s 18 0],[.f ⟨4,10,0,0,1,0,0,0,0⟩,.s 22 0,.f ⟨4,10,0,1,2,0,0,0,0⟩,.s 22 0]],[.f ⟨4,10,0,0,1,0,0,0,1⟩,.s 22 1,.f ⟨4,10,0,1,2,0,0,0,1⟩,.s 22 1]⟩,
    ⟨3,-4,6,24,[[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.s 17 1,.s 17 1,.s 17 1,.s 17 1]⟩,
    ⟨3,-4,7,20,[[.f ⟨3,16,0,0,0,0,0,0,0⟩,.f ⟨3,16,1,0,1,0,0,0,0⟩,.s 40 0,.s 40 0],[.f ⟨3,23,0,0,0,0,0,0,0⟩,.f ⟨3,23,1,0,1,0,0,0,0⟩,.s 47 0,.s 47 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.f ⟨3,23,0,0,0,0,0,0,2⟩,.f ⟨3,23,1,0,1,0,0,0,2⟩,.s 47 2,.s 47 2]⟩,
    ⟨3,-4,8,22,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 27 2,.s 27 2,.s 27 2,.s 27 2]⟩,
    ⟨3,-4,9,21,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 25 2,.s 25 2,.s 25 2,.s 25 2]⟩,
    ⟨3,-4,10,22,[[.f ⟨3,16,0,0,0,0,0,0,0⟩,.f ⟨3,16,1,0,1,0,0,0,0⟩,.s 40 0,.s 40 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.f ⟨3,16,0,0,0,0,0,0,2⟩,.f ⟨3,16,1,0,1,0,0,0,2⟩,.s 40 2,.s 40 2]⟩,
    ⟨3,-4,11,21,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.f ⟨4,6,0,0,1,0,0,0,0⟩,.s 18 0,.f ⟨4,6,0,1,2,0,0,0,0⟩,.s 18 0],[.f ⟨4,19,0,0,1,0,0,0,0⟩,.s 43 0,.f ⟨4,19,0,1,2,0,0,0,0⟩,.s 43 0]],[.f ⟨4,6,0,0,1,0,0,0,1⟩,.s 18 1,.f ⟨4,6,0,1,2,0,0,0,1⟩,.s 18 1]⟩,
    ⟨4,-6,0,32,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]⟩,
    ⟨4,-6,1,30,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 41 0,.s 41 0,.s 41 0,.s 41 0]⟩,
    ⟨4,-6,2,33,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 36 0,.s 36 0,.s 36 0,.s 36 0]⟩,
    ⟨4,-6,3,31,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 37 0,.s 37 0,.s 37 0,.s 37 0]⟩,
    ⟨4,-6,4,33,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 36 1,.s 36 1,.s 36 1,.s 36 1]⟩,
    ⟨4,-6,5,29,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 10 1,.s 10 1,.s 10 1,.s 10 1]⟩,
    ⟨4,-6,6,34,[[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.s 5 1,.s 5 1,.s 5 1,.s 5 1]⟩,
    ⟨4,-6,7,30,[[.f ⟨3,4,0,0,1,0,0,0,0⟩,.f ⟨3,4,1,0,2,0,0,0,0⟩,.s 28 0,.s 28 0],[.f ⟨3,11,0,0,1,0,0,0,0⟩,.f ⟨3,11,1,0,2,0,0,0,0⟩,.s 35 0,.s 35 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.f ⟨3,11,0,0,1,0,0,0,2⟩,.f ⟨3,11,1,0,2,0,0,0,2⟩,.s 35 2,.s 35 2]⟩,
    ⟨4,-6,8,32,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 39 2,.s 39 2,.s 39 2,.s 39 2]⟩,
    ⟨4,-6,9,31,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 37 2,.s 37 2,.s 37 2,.s 37 2]⟩,
    ⟨4,-6,10,32,[[.f ⟨3,4,0,0,1,0,0,0,0⟩,.f ⟨3,4,1,0,2,0,0,0,0⟩,.s 28 0,.s 28 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.f ⟨3,4,0,0,1,0,0,0,2⟩,.f ⟨3,4,1,0,2,0,0,0,2⟩,.s 28 2,.s 28 2]⟩,
    ⟨4,-6,11,31,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0]],[.s 6 1,.s 6 1,.s 6 1,.s 6 1]⟩],20,12⟩,
  ⟨2,2,-2,4,-2,[(-2,-4,1),(2,2,1)],-2,-4,1,4,2,2,1,4,
   [⟨3,-2,0,16,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]⟩,
    ⟨3,-2,1,14,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]⟩,
    ⟨3,-2,2,15,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]⟩,
    ⟨3,-2,3,13,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 7 2,.s 7 2,.s 7 2,.s 7 2]⟩,
    ⟨3,-2,4,17,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.f ⟨5,19,0,0,0,0,0,0,0⟩,.s 43 0,.f ⟨5,19,0,1,1,0,0,0,0⟩,.s 43 0],[.f ⟨5,22,0,0,0,0,0,0,0⟩,.s 46 0,.f ⟨5,22,0,1,1,0,0,0,0⟩,.s 46 0]],[.s 0 1,.s 0 1,.s 0 1,.s 0 1]⟩,
    ⟨3,-2,5,13,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.f ⟨17,6,0,0,0,0,0,0,0⟩,.s 30 0,.f ⟨17,6,0,1,1,0,0,0,0⟩,.s 30 0],[.f ⟨17,10,0,0,0,0,0,0,0⟩,.s 34 0,.f ⟨17,10,0,1,1,0,0,0,0⟩,.s 34 0]],[.f ⟨17,10,0,0,0,0,0,0,1⟩,.s 34 1,.f ⟨17,10,0,1,1,0,0,0,1⟩,.s 34 1]⟩,
    ⟨3,-2,6,16,[[.f ⟨4,5,0,0,1,0,0,0,0⟩,.f ⟨4,5,1,0,2,0,0,0,0⟩,.s 29 0,.s 29 0],[.f ⟨4,11,0,0,1,0,0,0,0⟩,.f ⟨4,11,1,0,2,0,0,0,0⟩,.s 35 0,.s 35 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.f ⟨4,5,0,0,1,0,0,0,1⟩,.f ⟨4,5,1,0,2,0,0,0,1⟩,.s 29 1,.s 29 1]⟩,
    ⟨3,-2,7,12,[[.f ⟨4,16,0,0,0,0,0,0,0⟩,.f ⟨4,16,1,0,1,0,0,0,0⟩,.s 40 0,.s 40 0],[.f ⟨4,23,0,0,0,0,0,0,0⟩,.f ⟨4,23,1,0,1,0,0,0,0⟩,.s 47 0,.s 47 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.f ⟨4,23,0,0,0,0,0,0,2⟩,.f ⟨4,23,1,0,1,0,0,0,2⟩,.s 47 2,.s 47 2]⟩,
    ⟨3,-2,8,14,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 3 2,.s 3 2,.s 3 2,.s 3 2]⟩,
    ⟨3,-2,9,15,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 1 2,.s 1 2,.s 1 2,.s 1 2]⟩,
    ⟨3,-2,10,14,[[.f ⟨4,16,0,0,0,0,0,0,0⟩,.f ⟨4,16,1,0,1,0,0,0,0⟩,.s 40 0,.s 40 0],[.f ⟨4,5,0,0,1,0,0,0,0⟩,.f ⟨4,5,1,0,2,0,0,0,0⟩,.s 29 0,.s 29 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.f ⟨4,16,0,0,0,0,0,0,2⟩,.f ⟨4,16,1,0,1,0,0,0,2⟩,.s 40 2,.s 40 2]⟩,
    ⟨3,-2,11,15,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.f ⟨17,6,0,0,0,0,0,0,0⟩,.s 30 0,.f ⟨17,6,0,1,1,0,0,0,0⟩,.s 30 0],[.f ⟨5,19,0,0,0,0,0,0,0⟩,.s 43 0,.f ⟨5,19,0,1,1,0,0,0,0⟩,.s 43 0]],[.f ⟨17,6,0,0,0,0,0,0,1⟩,.s 30 1,.f ⟨17,6,0,1,1,0,0,0,1⟩,.s 30 1]⟩,
    ⟨4,-3,0,22,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]⟩,
    ⟨4,-3,1,20,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]⟩,
    ⟨4,-3,2,21,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]⟩,
    ⟨4,-3,3,19,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 19 2,.s 19 2,.s 19 2,.s 19 2]⟩,
    ⟨4,-3,4,23,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 12 1,.s 12 1,.s 12 1,.s 12 1]⟩,
    ⟨4,-3,5,19,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.f ⟨5,18,0,0,0,0,0,0,0⟩,.s 42 0,.f ⟨5,18,0,1,1,0,0,0,0⟩,.s 42 0],[.f ⟨5,22,0,0,0,0,0,0,0⟩,.s 46 0,.f ⟨5,22,0,1,1,0,0,0,0⟩,.s 46 0]],[.f ⟨5,22,0,0,0,0,0,0,1⟩,.s 46 1,.f ⟨5,22,0,1,1,0,0,0,1⟩,.s 46 1]⟩,
    ⟨4,-3,6,22,[[.f ⟨4,17,0,0,1,0,0,0,0⟩,.f ⟨4,17,1,0,2,0,0,0,0⟩,.s 41 0,.s 41 0],[.f ⟨4,23,0,0,1,0,0,0,0⟩,.f ⟨4,23,1,0,2,0,0,0,0⟩,.s 47 0,.s 47 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.f ⟨4,17,0,0,1,0,0,0,1⟩,.f ⟨4,17,1,0,2,0,0,0,1⟩,.s 41 1,.s 41 1]⟩,
    ⟨4,-3,7,18,[[.f ⟨4,4,0,0,1,0,0,0,0⟩,.f ⟨4,4,1,0,2,0,0,0,0⟩,.s 28 0,.s 28 0],[.f ⟨4,11,0,0,1,0,0,0,0⟩,.f ⟨4,11,1,0,2,0,0,0,0⟩,.s 35 0,.s 35 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.f ⟨4,11,0,0,1,0,0,0,2⟩,.f ⟨4,11,1,0,2,0,0,0,2⟩,.s 35 2,.s 35 2]⟩,
    ⟨4,-3,8,20,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 15 2,.s 15 2,.s 15 2,.s 15 2]⟩,
    ⟨4,-3,9,21,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 13 2,.s 13 2,.s 13 2,.s 13 2]⟩,
    ⟨4,-3,10,20,[[.f ⟨4,4,0,0,1,0,0,0,0⟩,.f ⟨4,4,1,0,2,0,0,0,0⟩,.s 28 0,.s 28 0],[.f ⟨4,17,0,0,1,0,0,0,0⟩,.f ⟨4,17,1,0,2,0,0,0,0⟩,.s 41 0,.s 41 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.f ⟨4,4,0,0,1,0,0,0,2⟩,.f ⟨4,4,1,0,2,0,0,0,2⟩,.s 28 2,.s 28 2]⟩,
    ⟨4,-3,11,21,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.f ⟨5,18,0,0,0,0,0,0,0⟩,.s 42 0,.f ⟨5,18,0,1,1,0,0,0,0⟩,.s 42 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0]],[.f ⟨5,18,0,0,0,0,0,0,1⟩,.s 42 1,.f ⟨5,18,0,1,1,0,0,0,1⟩,.s 42 1]⟩,
    ⟨5,-3,0,26,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]⟩,
    ⟨5,-3,1,24,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]⟩,
    ⟨5,-3,2,25,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]⟩,
    ⟨5,-3,3,23,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 31 2,.s 31 2,.s 31 2,.s 31 2]⟩,
    ⟨5,-3,4,27,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.f ⟨5,7,0,0,1,0,0,0,0⟩,.s 19 0,.f ⟨5,7,0,1,2,0,0,0,0⟩,.s 19 0],[.f ⟨5,10,0,0,1,0,0,0,0⟩,.s 22 0,.f ⟨5,10,0,1,2,0,0,0,0⟩,.s 22 0]],[.s 24 1,.s 24 1,.s 24 1,.s 24 1]⟩,
    ⟨5,-3,5,23,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.f ⟨17,30,0,0,0,0,0,0,0⟩,.s 6 0,.f ⟨17,30,0,1,1,0,0,0,0⟩,.s 6 0],[.f ⟨17,34,0,0,0,0,0,0,0⟩,.s 10 0,.f ⟨17,34,0,1,1,0,0,0,0⟩,.s 10 0]],[.f ⟨17,34,0,0,0,0,0,0,1⟩,.s 10 1,.f ⟨17,34,0,1,1,0,0,0,1⟩,.s 10 1]⟩,
    ⟨5,-3,6,26,[[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.s 5 1,.s 5 1,.s 5 1,.s 5 1]⟩,
    ⟨5,-3,7,22,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.s 23 2,.s 23 2,.s 23 2,.s 23 2]⟩,
    ⟨5,-3,8,24,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 27 2,.s 27 2,.s 27 2,.s 27 2]⟩,
    ⟨5,-3,9,25,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 25 2,.s 25 2,.s 25 2,.s 25 2]⟩,
    ⟨5,-3,10,24,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 16 2,.s 16 2,.s 16 2,.s 16 2]⟩,
    ⟨5,-3,11,25,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.f ⟨17,30,0,0,0,0,0,0,0⟩,.s 6 0,.f ⟨17,30,0,1,1,0,0,0,0⟩,.s 6 0],[.f ⟨5,7,0,0,1,0,0,0,0⟩,.s 19 0,.f ⟨5,7,0,1,2,0,0,0,0⟩,.s 19 0]],[.f ⟨17,30,0,0,0,0,0,0,1⟩,.s 6 1,.f ⟨17,30,0,1,1,0,0,0,1⟩,.s 6 1]⟩,
    ⟨6,-4,0,32,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]⟩,
    ⟨6,-4,1,30,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]⟩,
    ⟨6,-4,2,31,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]⟩,
    ⟨6,-4,3,29,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 43 2,.s 43 2,.s 43 2,.s 43 2]⟩,
    ⟨6,-4,4,33,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 36 1,.s 36 1,.s 36 1,.s 36 1]⟩,
    ⟨6,-4,5,29,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.f ⟨5,6,0,0,1,0,0,0,0⟩,.s 18 0,.f ⟨5,6,0,1,2,0,0,0,0⟩,.s 18 0],[.f ⟨5,10,0,0,1,0,0,0,0⟩,.s 22 0,.f ⟨5,10,0,1,2,0,0,0,0⟩,.s 22 0]],[.f ⟨5,10,0,0,1,0,0,0,1⟩,.s 22 1,.f ⟨5,10,0,1,2,0,0,0,1⟩,.s 22 1]⟩,
    ⟨6,-4,6,32,[[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.s 17 1,.s 17 1,.s 17 1,.s 17 1]⟩,
    ⟨6,-4,7,28,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.s 11 2,.s 11 2,.s 11 2,.s 11 2]⟩,
    ⟨6,-4,8,30,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 39 2,.s 39 2,.s 39 2,.s 39 2]⟩,
    ⟨6,-4,9,31,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 37 2,.s 37 2,.s 37 2,.s 37 2]⟩,
    ⟨6,-4,10,30,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 4 2,.s 4 2,.s 4 2,.s 4 2]⟩,
    ⟨6,-4,11,31,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.f ⟨5,6,0,0,1,0,0,0,0⟩,.s 18 0,.f ⟨5,6,0,1,2,0,0,0,0⟩,.s 18 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0]],[.f ⟨5,6,0,0,1,0,0,0,1⟩,.s 18 1,.f ⟨5,6,0,1,2,0,0,0,1⟩,.s 18 1]⟩],12,20⟩,
  ⟨2,4,-2,2,0,[(0,-2,1),(2,4,1)],0,-2,1,4,2,4,1,4,
   [⟨3,-1,0,15,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]⟩,
    ⟨3,-1,1,13,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]⟩,
    ⟨3,-1,2,14,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]⟩,
    ⟨3,-1,3,12,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 7 2,.s 7 2,.s 7 2,.s 7 2]⟩,
    ⟨3,-1,4,16,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 0 1,.s 0 1,.s 0 1,.s 0 1]⟩,
    ⟨3,-1,5,13,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.f ⟨6,6,0,0,1,0,0,0,0⟩,.s 30 0,.f ⟨6,6,0,1,2,0,0,0,0⟩,.s 30 0],[.f ⟨6,10,0,0,1,0,0,0,0⟩,.s 34 0,.f ⟨6,10,0,1,2,0,0,0,0⟩,.s 34 0]],[.f ⟨6,10,0,0,1,0,0,0,1⟩,.s 34 1,.f ⟨6,10,0,1,2,0,0,0,1⟩,.s 34 1]⟩,
    ⟨3,-1,6,14,[[.f ⟨16,5,0,0,0,0,0,0,0⟩,.f ⟨16,5,0,0,0,1,0,1,0⟩,.s 29 0,.s 29 0],[.f ⟨16,11,0,0,0,0,0,0,0⟩,.f ⟨16,11,0,0,0,1,0,1,0⟩,.s 35 0,.s 35 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.f ⟨16,5,0,0,0,0,0,0,1⟩,.f ⟨16,5,0,0,0,1,0,1,1⟩,.s 29 1,.s 29 1]⟩,
    ⟨3,-1,7,11,[[.f ⟨5,4,0,0,0,0,0,0,0⟩,.f ⟨5,4,1,0,1,0,0,0,0⟩,.s 16 0,.s 16 0],[.f ⟨5,11,0,0,0,0,0,0,0⟩,.f ⟨5,11,1,0,1,0,0,0,0⟩,.s 23 0,.s 23 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.f ⟨5,11,0,0,0,0,0,0,2⟩,.f ⟨5,11,1,0,1,0,0,0,2⟩,.s 23 2,.s 23 2]⟩,
    ⟨3,-1,8,13,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 3 2,.s 3 2,.s 3 2,.s 3 2]⟩,
    ⟨3,-1,9,14,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 1 2,.s 1 2,.s 1 2,.s 1 2]⟩,
    ⟨3,-1,10,12,[[.f ⟨5,4,0,0,0,0,0,0,0⟩,.f ⟨5,4,1,0,1,0,0,0,0⟩,.s 16 0,.s 16 0],[.f ⟨16,5,0,0,0,0,0,0,0⟩,.f ⟨16,5,0,0,0,1,0,1,0⟩,.s 29 0,.s 29 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.f ⟨5,4,0,0,0,0,0,0,2⟩,.f ⟨5,4,1,0,1,0,0,0,2⟩,.s 16 2,.s 16 2]⟩,
    ⟨3,-1,11,15,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.f ⟨6,6,0,0,1,0,0,0,0⟩,.s 30 0,.f ⟨6,6,0,1,2,0,0,0,0⟩,.s 30 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0]],[.s 9 2,.s 9 2,.s 9 2,.s 9 2]⟩,
    ⟨4,-1,0,20,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]⟩,
    ⟨4,-1,1,18,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]⟩,
    ⟨4,-1,2,19,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]⟩,
    ⟨4,-1,3,17,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 19 2,.s 19 2,.s 19 2,.s 19 2]⟩,
    ⟨4,-1,4,21,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 12 1,.s 12 1,.s 12 1,.s 12 1]⟩,
    ⟨4,-1,5,18,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.f ⟨6,18,0,0,1,0,0,0,0⟩,.s 42 0,.f ⟨6,18,0,1,2,0,0,0,0⟩,.s 42 0],[.f ⟨6,22,0,0,1,0,0,0,0⟩,.s 46 0,.f ⟨6,22,0,1,2,0,0,0,0⟩,.s 46 0]],[.f ⟨6,22,0,0,1,0,0,0,1⟩,.s 46 1,.f ⟨6,22,0,1,2,0,0,0,1⟩,.s 46 1]⟩,
    ⟨4,-1,6,19,[[.f ⟨5,17,0,0,0,0,0,0,0⟩,.f ⟨5,17,1,0,1,0,0,0,0⟩,.s 41 0,.s 41 0],[.f ⟨5,23,0,0,0,0,0,0,0⟩,.f ⟨5,23,1,0,1,0,0,0,0⟩,.s 47 0,.s 47 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.f ⟨5,17,0,0,0,0,0,0,1⟩,.f ⟨5,17,1,0,1,0,0,0,1⟩,.s 41 1,.s 41 1]⟩,
    ⟨4,-1,7,16,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.s 11 2,.s 11 2,.s 11 2,.s 11 2]⟩,
    ⟨4,-1,8,18,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 15 2,.s 15 2,.s 15 2,.s 15 2]⟩,
    ⟨4,-1,9,19,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 13 2,.s 13 2,.s 13 2,.s 13 2]⟩,
    ⟨4,-1,10,17,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.f ⟨5,17,0,0,0,0,0,0,0⟩,.f ⟨5,17,1,0,1,0,0,0,0⟩,.s 41 0,.s 41 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 4 2,.s 4 2,.s 4 2,.s 4 2]⟩,
    ⟨4,-1,11,20,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.f ⟨6,18,0,0,1,0,0,0,0⟩,.s 42 0,.f ⟨6,18,0,1,2,0,0,0,0⟩,.s 42 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0]],[.s 21 2,.s 21 2,.s 21 2,.s 21 2]⟩,
    ⟨5,-2,0,25,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]⟩,
    ⟨5,-2,1,23,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]⟩,
    ⟨5,-2,2,24,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]⟩,
    ⟨5,-2,3,22,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 31 2,.s 31 2,.s 31 2,.s 31 2]⟩,
    ⟨5,-2,4,26,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 24 1,.s 24 1,.s 24 1,.s 24 1]⟩,
    ⟨5,-2,5,23,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 10 1,.s 10 1,.s 10 1,.s 10 1]⟩,
    ⟨5,-2,6,24,[[.f ⟨16,29,0,0,0,0,0,0,0⟩,.f ⟨16,29,0,0,0,1,0,1,0⟩,.s 5 0,.s 5 0],[.f ⟨16,35,0,0,0,0,0,0,0⟩,.f ⟨16,35,0,0,0,1,0,1,0⟩,.s 11 0,.s 11 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.f ⟨16,29,0,0,0,0,0,0,1⟩,.f ⟨16,29,0,0,0,1,0,1,1⟩,.s 5 1,.s 5 1]⟩,
    ⟨5,-2,7,21,[[.f ⟨5,16,0,0,0,0,0,0,0⟩,.f ⟨5,16,1,0,1,0,0,0,0⟩,.s 40 0,.s 40 0],[.f ⟨5,23,0,0,0,0,0,0,0⟩,.f ⟨5,23,1,0,1,0,0,0,0⟩,.s 47 0,.s 47 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.f ⟨5,23,0,0,0,0,0,0,2⟩,.f ⟨5,23,1,0,1,0,0,0,2⟩,.s 47 2,.s 47 2]⟩,
    ⟨5,-2,8,23,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 27 2,.s 27 2,.s 27 2,.s 27 2]⟩,
    ⟨5,-2,9,24,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 25 2,.s 25 2,.s 25 2,.s 25 2]⟩,
    ⟨5,-2,10,22,[[.f ⟨5,16,0,0,0,0,0,0,0⟩,.f ⟨5,16,1,0,1,0,0,0,0⟩,.s 40 0,.s 40 0],[.f ⟨16,29,0,0,0,0,0,0,0⟩,.f ⟨16,29,0,0,0,1,0,1,0⟩,.s 5 0,.s 5 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.f ⟨5,16,0,0,0,0,0,0,2⟩,.f ⟨5,16,1,0,1,0,0,0,2⟩,.s 40 2,.s 40 2]⟩,
    ⟨5,-2,11,25,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0]],[.s 33 2,.s 33 2,.s 33 2,.s 33 2]⟩,
    ⟨6,-2,0,30,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]⟩,
    ⟨6,-2,1,28,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]⟩,
    ⟨6,-2,2,29,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]⟩,
    ⟨6,-2,3,27,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 43 2,.s 43 2,.s 43 2,.s 43 2]⟩,
    ⟨6,-2,4,31,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 36 1,.s 36 1,.s 36 1,.s 36 1]⟩,
    ⟨6,-2,5,28,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 22 1,.s 22 1,.s 22 1,.s 22 1]⟩,
    ⟨6,-2,6,29,[[.f ⟨5,5,0,0,1,0,0,0,0⟩,.f ⟨5,5,1,0,2,0,0,0,0⟩,.s 17 0,.s 17 0],[.f ⟨5,11,0,0,1,0,0,0,0⟩,.f ⟨5,11,1,0,2,0,0,0,0⟩,.s 23 0,.s 23 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.f ⟨5,5,0,0,1,0,0,0,1⟩,.f ⟨5,5,1,0,2,0,0,0,1⟩,.s 17 1,.s 17 1]⟩,
    ⟨6,-2,7,26,[[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.s 35 2,.s 35 2,.s 35 2,.s 35 2]⟩,
    ⟨6,-2,8,28,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 39 2,.s 39 2,.s 39 2,.s 39 2]⟩,
    ⟨6,-2,9,29,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 37 2,.s 37 2,.s 37 2,.s 37 2]⟩,
    ⟨6,-2,10,27,[[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.f ⟨5,5,0,0,1,0,0,0,0⟩,.f ⟨5,5,1,0,2,0,0,0,0⟩,.s 17 0,.s 17 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 28 2,.s 28 2,.s 28 2,.s 28 2]⟩,
    ⟨6,-2,11,30,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0]],[.s 45 2,.s 45 2,.s 45 2,.s 45 2]⟩],20,10⟩,
  ⟨2,2,0,2,2,[(2,-2,1),(0,2,1)],2,-2,1,4,0,2,1,4,
   [⟨2,1,0,13,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]⟩,
    ⟨2,1,1,12,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]⟩,
    ⟨2,1,2,12,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 6 2,.s 6 2,.s 6 2,.s 6 2]⟩,
    ⟨2,1,3,11,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 7 2,.s 7 2,.s 7 2,.s 7 2]⟩,
    ⟨2,1,4,14,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 0 1,.s 0 1,.s 0 1,.s 0 1]⟩,
    ⟨2,1,5,13,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.f ⟨7,18,0,0,0,0,0,0,0⟩,.s 42 0,.f ⟨7,18,0,1,1,0,0,0,0⟩,.s 42 0],[.f ⟨7,22,0,0,0,0,0,0,0⟩,.s 46 0,.f ⟨7,22,0,1,1,0,0,0,0⟩,.s 46 0]],[.s 1 1,.s 1 1,.s 1 1,.s 1 1]⟩,
    ⟨2,1,6,11,[[.f ⟨6,17,0,0,0,0,0,0,0⟩,.f ⟨6,17,1,0,1,0,0,0,0⟩,.s 41 0,.s 41 0],[.f ⟨6,23,0,0,0,0,0,0,0⟩,.f ⟨6,23,1,0,1,0,0,0,0⟩,.s 47 0,.s 47 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.f ⟨6,17,0,0,0,0,0,0,1⟩,.f ⟨6,17,1,0,1,0,0,0,1⟩,.s 41 1,.s 41 1]⟩,
    ⟨2,1,7,10,[[.f ⟨7,4,0,0,0,0,0,0,0⟩,.s 16 0,.f ⟨7,4,0,1,1,0,0,0,0⟩,.s 16 0],[.f ⟨7,11,0,0,0,0,0,0,0⟩,.s 23 0,.f ⟨7,11,0,1,1,0,0,0,0⟩,.s 23 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.f ⟨7,4,0,0,0,0,0,0,1⟩,.s 16 1,.f ⟨7,4,0,1,1,0,0,0,1⟩,.s 16 1]⟩,
    ⟨2,1,8,11,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 10 2,.s 10 2,.s 10 2,.s 10 2]⟩,
    ⟨2,1,9,13,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 1 2,.s 1 2,.s 1 2,.s 1 2]⟩,
    ⟨2,1,10,10,[[.f ⟨7,4,0,0,0,0,0,0,0⟩,.s 16 0,.f ⟨7,4,0,1,1,0,0,0,0⟩,.s 16 0],[.f ⟨6,17,0,0,0,0,0,0,0⟩,.f ⟨6,17,1,0,1,0,0,0,0⟩,.s 41 0,.s 41 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.f ⟨7,4,0,0,0,0,0,0,2⟩,.s 16 2,.f ⟨7,4,0,1,1,0,0,0,2⟩,.s 16 2]⟩,
    ⟨2,1,11,14,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.f ⟨7,18,0,0,0,0,0,0,0⟩,.s 42 0,.f ⟨7,18,0,1,1,0,0,0,0⟩,.s 42 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0]],[.s 9 2,.s 9 2,.s 9 2,.s 9 2]⟩,
    ⟨3,1,0,18,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]⟩,
    ⟨3,1,1,17,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]⟩,
    ⟨3,1,2,17,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 18 2,.s 18 2,.s 18 2,.s 18 2]⟩,
    ⟨3,1,3,16,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 19 2,.s 19 2,.s 19 2,.s 19 2]⟩,
    ⟨3,1,4,19,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 12 1,.s 12 1,.s 12 1,.s 12 1]⟩,
    ⟨3,1,5,18,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 13 1,.s 13 1,.s 13 1,.s 13 1]⟩,
    ⟨3,1,6,16,[[.f ⟨6,5,0,0,1,0,0,0,0⟩,.f ⟨6,5,1,0,2,0,0,0,0⟩,.s 29 0,.s 29 0],[.f ⟨6,11,0,0,1,0,0,0,0⟩,.f ⟨6,11,1,0,2,0,0,0,0⟩,.s 35 0,.s 35 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.f ⟨6,5,0,0,1,0,0,0,1⟩,.f ⟨6,5,1,0,2,0,0,0,1⟩,.s 29 1,.s 29 1]⟩,
    ⟨3,1,7,15,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.s 4 1,.s 4 1,.s 4 1,.s 4 1]⟩,
    ⟨3,1,8,16,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 22 2,.s 22 2,.s 22 2,.s 22 2]⟩,
    ⟨3,1,9,18,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 13 2,.s 13 2,.s 13 2,.s 13 2]⟩,
    ⟨3,1,10,15,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.f ⟨6,5,0,0,1,0,0,0,0⟩,.f ⟨6,5,1,0,2,0,0,0,0⟩,.s 29 0,.s 29 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 4 2,.s 4 2,.s 4 2,.s 4 2]⟩,
    ⟨3,1,11,19,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0]],[.s 21 2,.s 21 2,.s 21 2,.s 21 2]⟩,
    ⟨3,2,0,21,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]⟩,
    ⟨3,2,1,20,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]⟩,
    ⟨3,2,2,20,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 30 2,.s 30 2,.s 30 2,.s 30 2]⟩,
    ⟨3,2,3,19,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 31 2,.s 31 2,.s 31 2,.s 31 2]⟩,
    ⟨3,2,4,22,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 24 1,.s 24 1,.s 24 1,.s 24 1]⟩,
    ⟨3,2,5,21,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.f ⟨7,6,0,0,1,0,0,0,0⟩,.s 18 0,.f ⟨7,6,0,1,2,0,0,0,0⟩,.s 18 0],[.f ⟨7,10,0,0,1,0,0,0,0⟩,.s 22 0,.f ⟨7,10,0,1,2,0,0,0,0⟩,.s 22 0]],[.s 25 1,.s 25 1,.s 25 1,.s 25 1]⟩,
    ⟨3,2,6,19,[[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.s 17 1,.s 17 1,.s 17 1,.s 17 1]⟩,
    ⟨3,2,7,18,[[.f ⟨7,16,0,0,0,0,0,0,0⟩,.s 40 0,.f ⟨7,16,0,1,1,0,0,0,0⟩,.s 40 0],[.f ⟨7,23,0,0,0,0,0,0,0⟩,.s 47 0,.f ⟨7,23,0,1,1,0,0,0,0⟩,.s 47 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.f ⟨7,16,0,0,0,0,0,0,1⟩,.s 40 1,.f ⟨7,16,0,1,1,0,0,0,1⟩,.s 40 1]⟩,
    ⟨3,2,8,19,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 34 2,.s 34 2,.s 34 2,.s 34 2]⟩,
    ⟨3,2,9,21,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 25 2,.s 25 2,.s 25 2,.s 25 2]⟩,
    ⟨3,2,10,18,[[.f ⟨7,16,0,0,0,0,0,0,0⟩,.s 40 0,.f ⟨7,16,0,1,1,0,0,0,0⟩,.s 40 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.f ⟨7,16,0,0,0,0,0,0,2⟩,.s 40 2,.f ⟨7,16,0,1,1,0,0,0,2⟩,.s 40 2]⟩,
    ⟨3,2,11,22,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.f ⟨7,6,0,0,1,0,0,0,0⟩,.s 18 0,.f ⟨7,6,0,1,2,0,0,0,0⟩,.s 18 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0]],[.s 33 2,.s 33 2,.s 33 2,.s 33 2]⟩,
    ⟨4,2,0,26,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]⟩,
    ⟨4,2,1,25,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]⟩,
    ⟨4,2,2,25,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 42 2,.s 42 2,.s 42 2,.s 42 2]⟩,
    ⟨4,2,3,24,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 43 2,.s 43 2,.s 43 2,.s 43 2]⟩,
    ⟨4,2,4,27,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 36 1,.s 36 1,.s 36 1,.s 36 1]⟩,
    ⟨4,2,5,26,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 37 1,.s 37 1,.s 37 1,.s 37 1]⟩,
    ⟨4,2,6,24,[[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.s 5 1,.s 5 1,.s 5 1,.s 5 1]⟩,
    ⟨4,2,7,23,[[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.s 28 1,.s 28 1,.s 28 1,.s 28 1]⟩,
    ⟨4,2,8,24,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 46 2,.s 46 2,.s 46 2,.s 46 2]⟩,
    ⟨4,2,9,26,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 37 2,.s 37 2,.s 37 2,.s 37 2]⟩,
    ⟨4,2,10,23,[[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 28 2,.s 28 2,.s 28 2,.s 28 2]⟩,
    ⟨4,2,11,27,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0]],[.s 45 2,.s 45 2,.s 45 2,.s 45 2]⟩],10,16⟩,
  ⟨2,2,2,0,2,[(2,0,1),(-2,2,1)],2,0,1,4,-2,2,1,4,
   [⟨1,2,0,13,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]⟩,
    ⟨1,2,1,14,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]⟩,
    ⟨1,2,2,12,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 6 2,.s 6 2,.s 6 2,.s 6 2]⟩,
    ⟨1,2,3,13,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 7 2,.s 7 2,.s 7 2,.s 7 2]⟩,
    ⟨1,2,4,14,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.f ⟨7,19,0,0,0,0,0,0,0⟩,.f ⟨7,19,1,0,1,0,0,0,0⟩,.s 43 0,.s 43 0],[.f ⟨7,22,0,0,0,0,0,0,0⟩,.f ⟨7,22,1,0,1,0,0,0,0⟩,.s 46 0,.s 46 0]],[.s 0 1,.s 0 1,.s 0 1,.s 0 1]⟩,
    ⟨1,2,5,15,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 1 1,.s 1 1,.s 1 1,.s 1 1]⟩,
    ⟨1,2,6,11,[[.f ⟨7,5,0,0,0,0,0,0,0⟩,.f ⟨7,5,1,0,1,0,0,0,0⟩,.s 17 0,.s 17 0],[.f ⟨7,11,0,0,0,0,0,0,0⟩,.f ⟨7,11,1,0,1,0,0,0,0⟩,.s 23 0,.s 23 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.f ⟨7,5,0,0,0,0,0,0,1⟩,.f ⟨7,5,1,0,1,0,0,0,1⟩,.s 17 1,.s 17 1]⟩,
    ⟨1,2,7,12,[[.f ⟨8,16,0,0,0,0,0,0,0⟩,.s 40 0,.f ⟨8,16,0,1,1,0,0,0,0⟩,.s 40 0],[.f ⟨8,23,0,0,0,0,0,0,0⟩,.s 47 0,.f ⟨8,23,0,1,1,0,0,0,0⟩,.s 47 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.f ⟨8,16,0,0,0,0,0,0,1⟩,.s 40 1,.f ⟨8,16,0,1,1,0,0,0,1⟩,.s 40 1]⟩,
    ⟨1,2,8,12,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 10 2,.s 10 2,.s 10 2,.s 10 2]⟩,
    ⟨1,2,9,14,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 0 2,.s 0 2,.s 0 2,.s 0 2]⟩,
    ⟨1,2,10,11,[[.f ⟨8,16,0,0,0,0,0,0,0⟩,.s 40 0,.f ⟨8,16,0,1,1,0,0,0,0⟩,.s 40 0],[.f ⟨7,5,0,0,0,0,0,0,0⟩,.f ⟨7,5,1,0,1,0,0,0,0⟩,.s 17 0,.s 17 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.f ⟨7,5,0,0,0,0,0,0,2⟩,.f ⟨7,5,1,0,1,0,0,0,2⟩,.s 17 2,.s 17 2]⟩,
    ⟨1,2,11,15,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.f ⟨7,19,0,0,0,0,0,0,0⟩,.f ⟨7,19,1,0,1,0,0,0,0⟩,.s 43 0,.s 43 0]],[.s 9 2,.s 9 2,.s 9 2,.s 9 2]⟩,
    ⟨1,3,0,18,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]⟩,
    ⟨1,3,1,19,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]⟩,
    ⟨1,3,2,17,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 18 2,.s 18 2,.s 18 2,.s 18 2]⟩,
    ⟨1,3,3,18,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 19 2,.s 19 2,.s 19 2,.s 19 2]⟩,
    ⟨1,3,4,19,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 12 1,.s 12 1,.s 12 1,.s 12 1]⟩,
    ⟨1,3,5,20,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 13 1,.s 13 1,.s 13 1,.s 13 1]⟩,
    ⟨1,3,6,16,[[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.s 5 1,.s 5 1,.s 5 1,.s 5 1]⟩,
    ⟨1,3,7,17,[[.f ⟨8,4,0,0,1,0,0,0,0⟩,.s 28 0,.f ⟨8,4,0,1,2,0,0,0,0⟩,.s 28 0],[.f ⟨8,11,0,0,1,0,0,0,0⟩,.s 35 0,.f ⟨8,11,0,1,2,0,0,0,0⟩,.s 35 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.f ⟨8,4,0,0,1,0,0,0,1⟩,.s 28 1,.f ⟨8,4,0,1,2,0,0,0,1⟩,.s 28 1]⟩,
    ⟨1,3,8,17,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 22 2,.s 22 2,.s 22 2,.s 22 2]⟩,
    ⟨1,3,9,19,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 12 2,.s 12 2,.s 12 2,.s 12 2]⟩,
    ⟨1,3,10,16,[[.f ⟨8,4,0,0,1,0,0,0,0⟩,.s 28 0,.f ⟨8,4,0,1,2,0,0,0,0⟩,.s 28 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 5 2,.s 5 2,.s 5 2,.s 5 2]⟩,
    ⟨1,3,11,20,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0]],[.s 21 2,.s 21 2,.s 21 2,.s 21 2]⟩,
    ⟨2,3,0,21,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]⟩,
    ⟨2,3,1,22,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]⟩,
    ⟨2,3,2,20,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 30 2,.s 30 2,.s 30 2,.s 30 2]⟩,
    ⟨2,3,3,21,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 31 2,.s 31 2,.s 31 2,.s 31 2]⟩,
    ⟨2,3,4,22,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.f ⟨7,7,0,0,1,0,0,0,0⟩,.f ⟨7,7,1,0,2,0,0,0,0⟩,.s 19 0,.s 19 0],[.f ⟨7,10,0,0,1,0,0,0,0⟩,.f ⟨7,10,1,0,2,0,0,0,0⟩,.s 22 0,.s 22 0]],[.s 24 1,.s 24 1,.s 24 1,.s 24 1]⟩,
    ⟨2,3,5,23,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 25 1,.s 25 1,.s 25 1,.s 25 1]⟩,
    ⟨2,3,6,19,[[.f ⟨7,17,0,0,0,0,0,0,0⟩,.f ⟨7,17,1,0,1,0,0,0,0⟩,.s 41 0,.s 41 0],[.f ⟨7,23,0,0,0,0,0,0,0⟩,.f ⟨7,23,1,0,1,0,0,0,0⟩,.s 47 0,.s 47 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.f ⟨7,17,0,0,0,0,0,0,1⟩,.f ⟨7,17,1,0,1,0,0,0,1⟩,.s 41 1,.s 41 1]⟩,
    ⟨2,3,7,20,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.s 16 1,.s 16 1,.s 16 1,.s 16 1]⟩,
    ⟨2,3,8,20,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 34 2,.s 34 2,.s 34 2,.s 34 2]⟩,
    ⟨2,3,9,22,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 24 2,.s 24 2,.s 24 2,.s 24 2]⟩,
    ⟨2,3,10,19,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.f ⟨7,17,0,0,0,0,0,0,0⟩,.f ⟨7,17,1,0,1,0,0,0,0⟩,.s 41 0,.s 41 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.f ⟨7,17,0,0,0,0,0,0,2⟩,.f ⟨7,17,1,0,1,0,0,0,2⟩,.s 41 2,.s 41 2]⟩,
    ⟨2,3,11,23,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.f ⟨7,7,0,0,1,0,0,0,0⟩,.f ⟨7,7,1,0,2,0,0,0,0⟩,.s 19 0,.s 19 0]],[.s 33 2,.s 33 2,.s 33 2,.s 33 2]⟩,
    ⟨2,4,0,26,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]⟩,
    ⟨2,4,1,27,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]⟩,
    ⟨2,4,2,25,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 42 2,.s 42 2,.s 42 2,.s 42 2]⟩,
    ⟨2,4,3,26,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 43 2,.s 43 2,.s 43 2,.s 43 2]⟩,
    ⟨2,4,4,27,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 36 1,.s 36 1,.s 36 1,.s 36 1]⟩,
    ⟨2,4,5,28,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 37 1,.s 37 1,.s 37 1,.s 37 1]⟩,
    ⟨2,4,6,24,[[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.s 29 1,.s 29 1,.s 29 1,.s 29 1]⟩,
    ⟨2,4,7,25,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.s 4 1,.s 4 1,.s 4 1,.s 4 1]⟩,
    ⟨2,4,8,25,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 46 2,.s 46 2,.s 46 2,.s 46 2]⟩,
    ⟨2,4,9,27,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 36 2,.s 36 2,.s 36 2,.s 36 2]⟩,
    ⟨2,4,10,24,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 29 2,.s 29 2,.s 29 2,.s 29 2]⟩,
    ⟨2,4,11,28,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0]],[.s 45 2,.s 45 2,.s 45 2,.s 45 2]⟩],16,10⟩,
  ⟨2,0,2,-2,4,[(4,2,1),(-2,0,1)],4,2,1,4,-2,0,1,4,
   [⟨-2,5,0,25,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]⟩,
    ⟨-2,5,1,27,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]⟩,
    ⟨-2,5,2,24,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 6 2,.s 6 2,.s 6 2,.s 6 2]⟩,
    ⟨-2,5,3,26,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 8 1,.s 8 1,.s 8 1,.s 8 1]⟩,
    ⟨-2,5,4,25,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]⟩,
    ⟨-2,5,5,28,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 1 1,.s 1 1,.s 1 1,.s 1 1]⟩,
    ⟨-2,5,6,23,[[.f ⟨9,17,0,0,0,0,0,0,0⟩,.s 17 0,.f ⟨9,17,0,1,1,0,0,0,0⟩,.s 17 0],[.f ⟨9,23,0,0,0,0,0,0,0⟩,.s 23 0,.f ⟨9,23,0,1,1,0,0,0,0⟩,.s 23 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.f ⟨9,23,0,0,0,0,0,0,1⟩,.s 23 1,.f ⟨9,23,0,1,1,0,0,0,1⟩,.s 23 1]⟩,
    ⟨-2,5,7,26,[[.f ⟨21,28,0,0,0,0,0,0,0⟩,.s 28 0,.f ⟨21,28,0,1,1,0,0,0,0⟩,.s 28 0],[.f ⟨21,35,0,0,0,0,0,0,0⟩,.s 35 0,.f ⟨21,35,0,1,1,0,0,0,0⟩,.s 35 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.f ⟨21,28,0,0,0,0,0,0,1⟩,.s 28 1,.f ⟨21,28,0,1,1,0,0,0,1⟩,.s 28 1]⟩,
    ⟨-2,5,8,25,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 2 2,.s 2 2,.s 2 2,.s 2 2]⟩,
    ⟨-2,5,9,26,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 0 2,.s 0 2,.s 0 2,.s 0 2]⟩,
    ⟨-2,5,10,24,[[.f ⟨21,28,0,0,0,0,0,0,0⟩,.s 28 0,.f ⟨21,28,0,1,1,0,0,0,0⟩,.s 28 0],[.f ⟨9,17,0,0,0,0,0,0,0⟩,.s 17 0,.f ⟨9,17,0,1,1,0,0,0,0⟩,.s 17 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.f ⟨9,17,0,0,0,0,0,0,2⟩,.s 17 2,.f ⟨9,17,0,1,1,0,0,0,2⟩,.s 17 2]⟩,
    ⟨-2,5,11,27,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0]],[.s 9 2,.s 9 2,.s 9 2,.s 9 2]⟩,
    ⟨-2,6,0,30,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]⟩,
    ⟨-2,6,1,32,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]⟩,
    ⟨-2,6,2,29,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 18 2,.s 18 2,.s 18 2,.s 18 2]⟩,
    ⟨-2,6,3,31,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 20 1,.s 20 1,.s 20 1,.s 20 1]⟩,
    ⟨-2,6,4,30,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]⟩,
    ⟨-2,6,5,33,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 13 1,.s 13 1,.s 13 1,.s 13 1]⟩,
    ⟨-2,6,6,28,[[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.s 11 1,.s 11 1,.s 11 1,.s 11 1]⟩,
    ⟨-2,6,7,31,[[.f ⟨9,4,0,0,1,0,0,0,0⟩,.s 40 0,.f ⟨9,4,0,1,2,0,0,0,0⟩,.s 40 0],[.f ⟨9,11,0,0,1,0,0,0,0⟩,.s 47 0,.f ⟨9,11,0,1,2,0,0,0,0⟩,.s 47 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.f ⟨9,4,0,0,1,0,0,0,1⟩,.s 40 1,.f ⟨9,4,0,1,2,0,0,0,1⟩,.s 40 1]⟩,
    ⟨-2,6,8,30,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 14 2,.s 14 2,.s 14 2,.s 14 2]⟩,
    ⟨-2,6,9,31,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 12 2,.s 12 2,.s 12 2,.s 12 2]⟩,
    ⟨-2,6,10,29,[[.f ⟨9,4,0,0,1,0,0,0,0⟩,.s 40 0,.f ⟨9,4,0,1,2,0,0,0,0⟩,.s 40 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 5 2,.s 5 2,.s 5 2,.s 5 2]⟩,
    ⟨-2,6,11,32,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0]],[.s 21 2,.s 21 2,.s 21 2,.s 21 2]⟩,
    ⟨-1,3,0,15,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]⟩,
    ⟨-1,3,1,17,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]⟩,
    ⟨-1,3,2,14,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 30 2,.s 30 2,.s 30 2,.s 30 2]⟩,
    ⟨-1,3,3,16,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 32 1,.s 32 1,.s 32 1,.s 32 1]⟩,
    ⟨-1,3,4,15,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.f ⟨8,7,0,0,1,0,0,0,0⟩,.f ⟨8,7,1,0,2,0,0,0,0⟩,.s 7 0,.s 7 0],[.f ⟨8,10,0,0,1,0,0,0,0⟩,.f ⟨8,10,1,0,2,0,0,0,0⟩,.s 10 0,.s 10 0]],[.f ⟨8,10,0,0,1,0,0,0,0⟩,.f ⟨8,10,1,0,2,0,0,0,0⟩,.s 10 0,.s 10 0]⟩,
    ⟨-1,3,5,18,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 25 1,.s 25 1,.s 25 1,.s 25 1]⟩,
    ⟨-1,3,6,13,[[.f ⟨9,5,0,0,0,0,0,0,0⟩,.s 41 0,.f ⟨9,5,0,1,1,0,0,0,0⟩,.s 41 0],[.f ⟨9,11,0,0,0,0,0,0,0⟩,.s 47 0,.f ⟨9,11,0,1,1,0,0,0,0⟩,.s 47 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.f ⟨9,11,0,0,0,0,0,0,1⟩,.s 47 1,.f ⟨9,11,0,1,1,0,0,0,1⟩,.s 47 1]⟩,
    ⟨-1,3,7,16,[[.f ⟨21,40,0,0,0,0,0,0,0⟩,.s 4 0,.f ⟨21,40,0,1,1,0,0,0,0⟩,.s 4 0],[.f ⟨21,47,0,0,0,0,0,0,0⟩,.s 11 0,.f ⟨21,47,0,1,1,0,0,0,0⟩,.s 11 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.f ⟨21,40,0,0,0,0,0,0,1⟩,.s 4 1,.f ⟨21,40,0,1,1,0,0,0,1⟩,.s 4 1]⟩,
    ⟨-1,3,8,15,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 26 2,.s 26 2,.s 26 2,.s 26 2]⟩,
    ⟨-1,3,9,16,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 24 2,.s 24 2,.s 24 2,.s 24 2]⟩,
    ⟨-1,3,10,14,[[.f ⟨21,40,0,0,0,0,0,0,0⟩,.s 4 0,.f ⟨21,40,0,1,1,0,0,0,0⟩,.s 4 0],[.f ⟨9,5,0,0,0,0,0,0,0⟩,.s 41 0,.f ⟨9,5,0,1,1,0,0,0,0⟩,.s 41 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.f ⟨9,5,0,0,0,0,0,0,2⟩,.s 41 2,.f ⟨9,5,0,1,1,0,0,0,2⟩,.s 41 2]⟩,
    ⟨-1,3,11,17,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.f ⟨8,7,0,0,1,0,0,0,0⟩,.f ⟨8,7,1,0,2,0,0,0,0⟩,.s 7 0,.s 7 0]],[.s 33 2,.s 33 2,.s 33 2,.s 33 2]⟩,
    ⟨-1,4,0,20,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]⟩,
    ⟨-1,4,1,22,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]⟩,
    ⟨-1,4,2,19,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 42 2,.s 42 2,.s 42 2,.s 42 2]⟩,
    ⟨-1,4,3,21,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 44 1,.s 44 1,.s 44 1,.s 44 1]⟩,
    ⟨-1,4,4,20,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.f ⟨8,19,0,0,1,0,0,0,0⟩,.f ⟨8,19,1,0,2,0,0,0,0⟩,.s 19 0,.s 19 0],[.f ⟨8,22,0,0,1,0,0,0,0⟩,.f ⟨8,22,1,0,2,0,0,0,0⟩,.s 22 0,.s 22 0]],[.f ⟨8,22,0,0,1,0,0,0,0⟩,.f ⟨8,22,1,0,2,0,0,0,0⟩,.s 22 0,.s 22 0]⟩,
    ⟨-1,4,5,23,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 37 1,.s 37 1,.s 37 1,.s 37 1]⟩,
    ⟨-1,4,6,18,[[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.s 35 1,.s 35 1,.s 35 1,.s 35 1]⟩,
    ⟨-1,4,7,21,[[.f ⟨9,16,0,0,0,0,0,0,0⟩,.s 16 0,.f ⟨9,16,0,1,1,0,0,0,0⟩,.s 16 0],[.f ⟨9,23,0,0,0,0,0,0,0⟩,.s 23 0,.f ⟨9,23,0,1,1,0,0,0,0⟩,.s 23 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.f ⟨9,16,0,0,0,0,0,0,1⟩,.s 16 1,.f ⟨9,16,0,1,1,0,0,0,1⟩,.s 16 1]⟩,
    ⟨-1,4,8,20,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 38 2,.s 38 2,.s 38 2,.s 38 2]⟩,
    ⟨-1,4,9,21,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 36 2,.s 36 2,.s 36 2,.s 36 2]⟩,
    ⟨-1,4,10,19,[[.f ⟨9,16,0,0,0,0,0,0,0⟩,.s 16 0,.f ⟨9,16,0,1,1,0,0,0,0⟩,.s 16 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 29 2,.s 29 2,.s 29 2,.s 29 2]⟩,
    ⟨-1,4,11,22,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.f ⟨8,19,0,0,1,0,0,0,0⟩,.f ⟨8,19,1,0,2,0,0,0,0⟩,.s 19 0,.s 19 0]],[.s 45 2,.s 45 2,.s 45 2,.s 45 2]⟩],10,20⟩,
  ⟨2,-2,4,-2,2,[(2,2,1),(-4,-2,1)],2,2,1,4,-4,-2,1,4,
   [⟨-4,6,0,32,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]⟩,
    ⟨-4,6,1,34,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]⟩,
    ⟨-4,6,2,31,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 6 2,.s 6 2,.s 6 2,.s 6 2]⟩,
    ⟨-4,6,3,33,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 8 1,.s 8 1,.s 8 1,.s 8 1]⟩,
    ⟨-4,6,4,31,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.f ⟨9,7,0,0,1,0,0,0,0⟩,.f ⟨9,7,1,0,2,0,0,0,0⟩,.s 19 0,.s 19 0],[.f ⟨9,10,0,0,1,0,0,0,0⟩,.f ⟨9,10,1,0,2,0,0,0,0⟩,.s 22 0,.s 22 0]],[.f ⟨9,10,0,0,1,0,0,0,0⟩,.f ⟨9,10,1,0,2,0,0,0,0⟩,.s 22 0,.s 22 0]⟩,
    ⟨-4,6,5,35,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 1 1,.s 1 1,.s 1 1,.s 1 1]⟩,
    ⟨-4,6,6,30,[[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.s 47 1,.s 47 1,.s 47 1,.s 47 1]⟩,
    ⟨-4,6,7,34,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.s 16 1,.s 16 1,.s 16 1,.s 16 1]⟩,
    ⟨-4,6,8,32,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 2 2,.s 2 2,.s 2 2,.s 2 2]⟩,
    ⟨-4,6,9,33,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 0 2,.s 0 2,.s 0 2,.s 0 2]⟩,
    ⟨-4,6,10,32,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 41 2,.s 41 2,.s 41 2,.s 41 2]⟩,
    ⟨-4,6,11,33,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.f ⟨9,7,0,0,1,0,0,0,0⟩,.f ⟨9,7,1,0,2,0,0,0,0⟩,.s 19 0,.s 19 0]],[.f ⟨9,7,0,0,1,0,0,0,1⟩,.f ⟨9,7,1,0,2,0,0,0,1⟩,.s 19 1,.s 19 1]⟩,
    ⟨-3,4,0,22,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]⟩,
    ⟨-3,4,1,24,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]⟩,
    ⟨-3,4,2,21,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 18 2,.s 18 2,.s 18 2,.s 18 2]⟩,
    ⟨-3,4,3,23,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 20 1,.s 20 1,.s 20 1,.s 20 1]⟩,
    ⟨-3,4,4,21,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.f ⟨9,19,0,0,0,0,0,0,0⟩,.f ⟨9,19,1,0,1,0,0,0,0⟩,.s 7 0,.s 7 0],[.f ⟨9,22,0,0,0,0,0,0,0⟩,.f ⟨9,22,1,0,1,0,0,0,0⟩,.s 10 0,.s 10 0]],[.f ⟨9,22,0,0,0,0,0,0,0⟩,.f ⟨9,22,1,0,1,0,0,0,0⟩,.s 10 0,.s 10 0]⟩,
    ⟨-3,4,5,25,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 13 1,.s 13 1,.s 13 1,.s 13 1]⟩,
    ⟨-3,4,6,20,[[.f ⟨10,5,0,0,1,0,0,0,0⟩,.s 29 0,.f ⟨10,5,0,1,2,0,0,0,0⟩,.s 29 0],[.f ⟨10,11,0,0,1,0,0,0,0⟩,.s 35 0,.f ⟨10,11,0,1,2,0,0,0,0⟩,.s 35 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.f ⟨10,11,0,0,1,0,0,0,1⟩,.s 35 1,.f ⟨10,11,0,1,2,0,0,0,1⟩,.s 35 1]⟩,
    ⟨-3,4,7,24,[[.f ⟨10,16,0,0,1,0,0,0,0⟩,.s 4 0,.f ⟨10,16,0,1,2,0,0,0,0⟩,.s 4 0],[.f ⟨10,23,0,0,1,0,0,0,0⟩,.s 11 0,.f ⟨10,23,0,1,2,0,0,0,0⟩,.s 11 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.f ⟨10,16,0,0,1,0,0,0,1⟩,.s 4 1,.f ⟨10,16,0,1,2,0,0,0,1⟩,.s 4 1]⟩,
    ⟨-3,4,8,22,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 14 2,.s 14 2,.s 14 2,.s 14 2]⟩,
    ⟨-3,4,9,23,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 12 2,.s 12 2,.s 12 2,.s 12 2]⟩,
    ⟨-3,4,10,22,[[.f ⟨10,16,0,0,1,0,0,0,0⟩,.s 4 0,.f ⟨10,16,0,1,2,0,0,0,0⟩,.s 4 0],[.f ⟨10,5,0,0,1,0,0,0,0⟩,.s 29 0,.f ⟨10,5,0,1,2,0,0,0,0⟩,.s 29 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.f ⟨10,5,0,0,1,0,0,0,2⟩,.s 29 2,.f ⟨10,5,0,1,2,0,0,0,2⟩,.s 29 2]⟩,
    ⟨-3,4,11,23,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.f ⟨9,19,0,0,0,0,0,0,0⟩,.f ⟨9,19,1,0,1,0,0,0,0⟩,.s 7 0,.s 7 0]],[.f ⟨9,19,0,0,0,0,0,0,1⟩,.f ⟨9,19,1,0,1,0,0,0,1⟩,.s 7 1,.s 7 1]⟩,
    ⟨-3,5,0,26,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]⟩,
    ⟨-3,5,1,28,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]⟩,
    ⟨-3,5,2,25,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 30 2,.s 30 2,.s 30 2,.s 30 2]⟩,
    ⟨-3,5,3,27,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 32 1,.s 32 1,.s 32 1,.s 32 1]⟩,
    ⟨-3,5,4,25,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.f ⟨20,7,0,0,0,0,0,0,0⟩,.f ⟨20,7,0,0,0,1,0,1,0⟩,.s 43 0,.s 43 0],[.f ⟨20,10,0,0,0,0,0,0,0⟩,.f ⟨20,10,0,0,0,1,0,1,0⟩,.s 46 0,.s 46 0]],[.f ⟨20,10,0,0,0,0,0,0,0⟩,.f ⟨20,10,0,0,0,1,0,1,0⟩,.s 46 0,.s 46 0]⟩,
    ⟨-3,5,5,29,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.f ⟨9,6,0,0,1,0,0,0,0⟩,.f ⟨9,6,1,0,2,0,0,0,0⟩,.s 18 0,.s 18 0],[.f ⟨9,10,0,0,1,0,0,0,0⟩,.f ⟨9,10,1,0,2,0,0,0,0⟩,.s 22 0,.s 22 0]],[.s 25 1,.s 25 1,.s 25 1,.s 25 1]⟩,
    ⟨-3,5,6,24,[[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.s 23 1,.s 23 1,.s 23 1,.s 23 1]⟩,
    ⟨-3,5,7,28,[[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.s 40 1,.s 40 1,.s 40 1,.s 40 1]⟩,
    ⟨-3,5,8,26,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 26 2,.s 26 2,.s 26 2,.s 26 2]⟩,
    ⟨-3,5,9,27,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 24 2,.s 24 2,.s 24 2,.s 24 2]⟩,
    ⟨-3,5,10,26,[[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 17 2,.s 17 2,.s 17 2,.s 17 2]⟩,
    ⟨-3,5,11,27,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.f ⟨9,6,0,0,1,0,0,0,0⟩,.f ⟨9,6,1,0,2,0,0,0,0⟩,.s 18 0,.s 18 0],[.f ⟨20,7,0,0,0,0,0,0,0⟩,.f ⟨20,7,0,0,0,1,0,1,0⟩,.s 43 0,.s 43 0]],[.f ⟨20,7,0,0,0,0,0,0,1⟩,.f ⟨20,7,0,0,0,1,0,1,1⟩,.s 43 1,.s 43 1]⟩,
    ⟨-2,3,0,16,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]⟩,
    ⟨-2,3,1,18,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]⟩,
    ⟨-2,3,2,15,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 42 2,.s 42 2,.s 42 2,.s 42 2]⟩,
    ⟨-2,3,3,17,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 44 1,.s 44 1,.s 44 1,.s 44 1]⟩,
    ⟨-2,3,4,15,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.f ⟨20,31,0,0,0,0,0,0,0⟩,.f ⟨20,31,0,0,0,1,0,1,0⟩,.s 31 0,.s 31 0],[.f ⟨20,34,0,0,0,0,0,0,0⟩,.f ⟨20,34,0,0,0,1,0,1,0⟩,.s 34 0,.s 34 0]],[.f ⟨20,34,0,0,0,0,0,0,0⟩,.f ⟨20,34,0,0,0,1,0,1,0⟩,.s 34 0,.s 34 0]⟩,
    ⟨-2,3,5,19,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.f ⟨9,18,0,0,0,0,0,0,0⟩,.f ⟨9,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0],[.f ⟨9,22,0,0,0,0,0,0,0⟩,.f ⟨9,22,1,0,1,0,0,0,0⟩,.s 10 0,.s 10 0]],[.s 37 1,.s 37 1,.s 37 1,.s 37 1]⟩,
    ⟨-2,3,6,14,[[.f ⟨10,17,0,0,0,0,0,0,0⟩,.s 5 0,.f ⟨10,17,0,1,1,0,0,0,0⟩,.s 5 0],[.f ⟨10,23,0,0,0,0,0,0,0⟩,.s 11 0,.f ⟨10,23,0,1,1,0,0,0,0⟩,.s 11 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.f ⟨10,23,0,0,0,0,0,0,1⟩,.s 11 1,.f ⟨10,23,0,1,1,0,0,0,1⟩,.s 11 1]⟩,
    ⟨-2,3,7,18,[[.f ⟨10,4,0,0,1,0,0,0,0⟩,.s 28 0,.f ⟨10,4,0,1,2,0,0,0,0⟩,.s 28 0],[.f ⟨10,11,0,0,1,0,0,0,0⟩,.s 35 0,.f ⟨10,11,0,1,2,0,0,0,0⟩,.s 35 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.f ⟨10,4,0,0,1,0,0,0,1⟩,.s 28 1,.f ⟨10,4,0,1,2,0,0,0,1⟩,.s 28 1]⟩,
    ⟨-2,3,8,16,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 38 2,.s 38 2,.s 38 2,.s 38 2]⟩,
    ⟨-2,3,9,17,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 36 2,.s 36 2,.s 36 2,.s 36 2]⟩,
    ⟨-2,3,10,16,[[.f ⟨10,4,0,0,1,0,0,0,0⟩,.s 28 0,.f ⟨10,4,0,1,2,0,0,0,0⟩,.s 28 0],[.f ⟨10,17,0,0,0,0,0,0,0⟩,.s 5 0,.f ⟨10,17,0,1,1,0,0,0,0⟩,.s 5 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.f ⟨10,17,0,0,0,0,0,0,2⟩,.s 5 2,.f ⟨10,17,0,1,1,0,0,0,2⟩,.s 5 2]⟩,
    ⟨-2,3,11,17,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.f ⟨9,18,0,0,0,0,0,0,0⟩,.f ⟨9,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0],[.f ⟨20,31,0,0,0,0,0,0,0⟩,.f ⟨20,31,0,0,0,1,0,1,0⟩,.s 31 0,.s 31 0]],[.f ⟨20,31,0,0,0,0,0,0,1⟩,.f ⟨20,31,0,0,0,1,0,1,1⟩,.s 31 1,.s 31 1]⟩],20,12⟩,
  ⟨2,-2,2,-4,2,[(2,4,1),(-2,-2,1)],2,4,1,4,-2,-2,1,4,
   [⟨-6,4,0,32,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 4 0,.s 4 0,.s 4 0,.s 4 0]⟩,
    ⟨-6,4,1,34,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 9 1,.s 9 1,.s 9 1,.s 9 1]⟩,
    ⟨-6,4,2,33,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 0 0,.s 0 0,.s 0 0,.s 0 0]⟩,
    ⟨-6,4,3,35,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 1 0,.s 1 0,.s 1 0,.s 1 0]⟩,
    ⟨-6,4,4,31,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]⟩,
    ⟨-6,4,5,35,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 1 1,.s 1 1,.s 1 1,.s 1 1]⟩,
    ⟨-6,4,6,32,[[.f ⟨11,5,0,0,1,0,0,0,0⟩,.s 29 0,.f ⟨11,5,0,1,2,0,0,0,0⟩,.s 29 0],[.f ⟨11,11,0,0,1,0,0,0,0⟩,.s 35 0,.f ⟨11,11,0,1,2,0,0,0,0⟩,.s 35 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.f ⟨11,11,0,0,1,0,0,0,1⟩,.s 35 1,.f ⟨11,11,0,1,2,0,0,0,1⟩,.s 35 1]⟩,
    ⟨-6,4,7,36,[[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.s 40 1,.s 40 1,.s 40 1,.s 40 1]⟩,
    ⟨-6,4,8,34,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 2 2,.s 2 2,.s 2 2,.s 2 2]⟩,
    ⟨-6,4,9,33,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 0 2,.s 0 2,.s 0 2,.s 0 2]⟩,
    ⟨-6,4,10,34,[[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.f ⟨11,5,0,0,1,0,0,0,0⟩,.s 29 0,.f ⟨11,5,0,1,2,0,0,0,0⟩,.s 29 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.f ⟨11,5,0,0,1,0,0,0,2⟩,.s 29 2,.f ⟨11,5,0,1,2,0,0,0,2⟩,.s 29 2]⟩,
    ⟨-6,4,11,33,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0]],[.s 43 1,.s 43 1,.s 43 1,.s 43 1]⟩,
    ⟨-5,3,0,26,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 16 0,.s 16 0,.s 16 0,.s 16 0]⟩,
    ⟨-5,3,1,28,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 21 1,.s 21 1,.s 21 1,.s 21 1]⟩,
    ⟨-5,3,2,27,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 12 0,.s 12 0,.s 12 0,.s 12 0]⟩,
    ⟨-5,3,3,29,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 13 0,.s 13 0,.s 13 0,.s 13 0]⟩,
    ⟨-5,3,4,25,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]⟩,
    ⟨-5,3,5,29,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 13 1,.s 13 1,.s 13 1,.s 13 1]⟩,
    ⟨-5,3,6,26,[[.f ⟨23,17,0,0,0,0,0,0,0⟩,.s 41 0,.f ⟨23,17,0,1,1,0,0,0,0⟩,.s 41 0],[.f ⟨23,23,0,0,0,0,0,0,0⟩,.s 47 0,.f ⟨23,23,0,1,1,0,0,0,0⟩,.s 47 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.f ⟨23,23,0,0,0,0,0,0,1⟩,.s 47 1,.f ⟨23,23,0,1,1,0,0,0,1⟩,.s 47 1]⟩,
    ⟨-5,3,7,30,[[.f ⟨11,4,0,0,1,0,0,0,0⟩,.s 28 0,.f ⟨11,4,0,1,2,0,0,0,0⟩,.s 28 0],[.f ⟨11,11,0,0,1,0,0,0,0⟩,.s 35 0,.f ⟨11,11,0,1,2,0,0,0,0⟩,.s 35 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.f ⟨11,4,0,0,1,0,0,0,1⟩,.s 28 1,.f ⟨11,4,0,1,2,0,0,0,1⟩,.s 28 1]⟩,
    ⟨-5,3,8,28,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 14 2,.s 14 2,.s 14 2,.s 14 2]⟩,
    ⟨-5,3,9,27,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 12 2,.s 12 2,.s 12 2,.s 12 2]⟩,
    ⟨-5,3,10,28,[[.f ⟨11,4,0,0,1,0,0,0,0⟩,.s 28 0,.f ⟨11,4,0,1,2,0,0,0,0⟩,.s 28 0],[.f ⟨23,17,0,0,0,0,0,0,0⟩,.s 41 0,.f ⟨23,17,0,1,1,0,0,0,0⟩,.s 41 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.f ⟨23,17,0,0,0,0,0,0,2⟩,.s 41 2,.f ⟨23,17,0,1,1,0,0,0,2⟩,.s 41 2]⟩,
    ⟨-5,3,11,27,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0]],[.s 31 1,.s 31 1,.s 31 1,.s 31 1]⟩,
    ⟨-4,3,0,22,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 28 0,.s 28 0,.s 28 0,.s 28 0]⟩,
    ⟨-4,3,1,24,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 33 1,.s 33 1,.s 33 1,.s 33 1]⟩,
    ⟨-4,3,2,23,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 24 0,.s 24 0,.s 24 0,.s 24 0]⟩,
    ⟨-4,3,3,25,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 25 0,.s 25 0,.s 25 0,.s 25 0]⟩,
    ⟨-4,3,4,21,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.f ⟨10,7,0,0,1,0,0,0,0⟩,.f ⟨10,7,1,0,2,0,0,0,0⟩,.s 19 0,.s 19 0],[.f ⟨10,10,0,0,1,0,0,0,0⟩,.f ⟨10,10,1,0,2,0,0,0,0⟩,.s 22 0,.s 22 0]],[.f ⟨10,10,0,0,1,0,0,0,0⟩,.f ⟨10,10,1,0,2,0,0,0,0⟩,.s 22 0,.s 22 0]⟩,
    ⟨-4,3,5,25,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.f ⟨10,18,0,0,1,0,0,0,0⟩,.f ⟨10,18,1,0,2,0,0,0,0⟩,.s 6 0,.s 6 0],[.f ⟨10,22,0,0,1,0,0,0,0⟩,.f ⟨10,22,1,0,2,0,0,0,0⟩,.s 10 0,.s 10 0]],[.s 25 1,.s 25 1,.s 25 1,.s 25 1]⟩,
    ⟨-4,3,6,22,[[.f ⟨11,17,0,0,0,0,0,0,0⟩,.s 5 0,.f ⟨11,17,0,1,1,0,0,0,0⟩,.s 5 0],[.f ⟨11,23,0,0,0,0,0,0,0⟩,.s 11 0,.f ⟨11,23,0,1,1,0,0,0,0⟩,.s 11 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.f ⟨11,23,0,0,0,0,0,0,1⟩,.s 11 1,.f ⟨11,23,0,1,1,0,0,0,1⟩,.s 11 1]⟩,
    ⟨-4,3,7,26,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.s 16 1,.s 16 1,.s 16 1,.s 16 1]⟩,
    ⟨-4,3,8,24,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 26 2,.s 26 2,.s 26 2,.s 26 2]⟩,
    ⟨-4,3,9,23,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 24 2,.s 24 2,.s 24 2,.s 24 2]⟩,
    ⟨-4,3,10,24,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.f ⟨11,17,0,0,0,0,0,0,0⟩,.s 5 0,.f ⟨11,17,0,1,1,0,0,0,0⟩,.s 5 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.f ⟨11,17,0,0,0,0,0,0,2⟩,.s 5 2,.f ⟨11,17,0,1,1,0,0,0,2⟩,.s 5 2]⟩,
    ⟨-4,3,11,23,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.f ⟨10,18,0,0,1,0,0,0,0⟩,.f ⟨10,18,1,0,2,0,0,0,0⟩,.s 6 0,.s 6 0],[.f ⟨10,7,0,0,1,0,0,0,0⟩,.f ⟨10,7,1,0,2,0,0,0,0⟩,.s 19 0,.s 19 0]],[.f ⟨10,7,0,0,1,0,0,0,1⟩,.f ⟨10,7,1,0,2,0,0,0,1⟩,.s 19 1,.s 19 1]⟩,
    ⟨-3,2,0,16,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 40 0,.s 40 0,.s 40 0,.s 40 0]⟩,
    ⟨-3,2,1,18,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 45 1,.s 45 1,.s 45 1,.s 45 1]⟩,
    ⟨-3,2,2,17,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 36 0,.s 36 0,.s 36 0,.s 36 0]⟩,
    ⟨-3,2,3,19,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 37 0,.s 37 0,.s 37 0,.s 37 0]⟩,
    ⟨-3,2,4,15,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.f ⟨10,19,0,0,0,0,0,0,0⟩,.f ⟨10,19,1,0,1,0,0,0,0⟩,.s 7 0,.s 7 0],[.f ⟨10,22,0,0,0,0,0,0,0⟩,.f ⟨10,22,1,0,1,0,0,0,0⟩,.s 10 0,.s 10 0]],[.f ⟨10,22,0,0,0,0,0,0,0⟩,.f ⟨10,22,1,0,1,0,0,0,0⟩,.s 10 0,.s 10 0]⟩,
    ⟨-3,2,5,19,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.f ⟨10,6,0,0,1,0,0,0,0⟩,.f ⟨10,6,1,0,2,0,0,0,0⟩,.s 18 0,.s 18 0],[.f ⟨10,10,0,0,1,0,0,0,0⟩,.f ⟨10,10,1,0,2,0,0,0,0⟩,.s 22 0,.s 22 0]],[.s 37 1,.s 37 1,.s 37 1,.s 37 1]⟩,
    ⟨-3,2,6,16,[[.f ⟨23,41,0,0,0,0,0,0,0⟩,.s 17 0,.f ⟨23,41,0,1,1,0,0,0,0⟩,.s 17 0],[.f ⟨23,47,0,0,0,0,0,0,0⟩,.s 23 0,.f ⟨23,47,0,1,1,0,0,0,0⟩,.s 23 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.f ⟨23,47,0,0,0,0,0,0,1⟩,.s 23 1,.f ⟨23,47,0,1,1,0,0,0,1⟩,.s 23 1]⟩,
    ⟨-3,2,7,20,[[.f ⟨11,16,0,0,0,0,0,0,0⟩,.s 4 0,.f ⟨11,16,0,1,1,0,0,0,0⟩,.s 4 0],[.f ⟨11,23,0,0,0,0,0,0,0⟩,.s 11 0,.f ⟨11,23,0,1,1,0,0,0,0⟩,.s 11 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.f ⟨11,16,0,0,0,0,0,0,1⟩,.s 4 1,.f ⟨11,16,0,1,1,0,0,0,1⟩,.s 4 1]⟩,
    ⟨-3,2,8,18,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 38 2,.s 38 2,.s 38 2,.s 38 2]⟩,
    ⟨-3,2,9,17,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 36 2,.s 36 2,.s 36 2,.s 36 2]⟩,
    ⟨-3,2,10,18,[[.f ⟨11,16,0,0,0,0,0,0,0⟩,.s 4 0,.f ⟨11,16,0,1,1,0,0,0,0⟩,.s 4 0],[.f ⟨23,41,0,0,0,0,0,0,0⟩,.s 17 0,.f ⟨23,41,0,1,1,0,0,0,0⟩,.s 17 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.f ⟨23,41,0,0,0,0,0,0,2⟩,.s 17 2,.f ⟨23,41,0,1,1,0,0,0,2⟩,.s 17 2]⟩,
    ⟨-3,2,11,17,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.f ⟨10,6,0,0,1,0,0,0,0⟩,.f ⟨10,6,1,0,2,0,0,0,0⟩,.s 18 0,.s 18 0],[.f ⟨10,19,0,0,0,0,0,0,0⟩,.f ⟨10,19,1,0,1,0,0,0,0⟩,.s 7 0,.s 7 0]],[.f ⟨10,19,0,0,0,0,0,0,1⟩,.f ⟨10,19,1,0,1,0,0,0,1⟩,.s 7 1,.s 7 1]⟩],12,20⟩,
  ⟨2,-4,2,-2,0,[(0,2,1),(-2,-4,1)],0,2,1,4,-2,-4,1,4,
   [⟨-6,2,0,30,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 4 0,.s 4 0,.s 4 0,.s 4 0]⟩,
    ⟨-6,2,1,32,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 9 1,.s 9 1,.s 9 1,.s 9 1]⟩,
    ⟨-6,2,2,31,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 0 0,.s 0 0,.s 0 0,.s 0 0]⟩,
    ⟨-6,2,3,33,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 1 0,.s 1 0,.s 1 0,.s 1 0]⟩,
    ⟨-6,2,4,29,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]⟩,
    ⟨-6,2,5,32,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.f ⟨11,6,0,0,1,0,0,0,0⟩,.f ⟨11,6,1,0,2,0,0,0,0⟩,.s 30 0,.s 30 0],[.f ⟨11,10,0,0,1,0,0,0,0⟩,.f ⟨11,10,1,0,2,0,0,0,0⟩,.s 34 0,.s 34 0]],[.f ⟨11,6,0,0,1,0,0,0,0⟩,.f ⟨11,6,1,0,2,0,0,0,0⟩,.s 30 0,.s 30 0]⟩,
    ⟨-6,2,6,31,[[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.s 35 1,.s 35 1,.s 35 1,.s 35 1]⟩,
    ⟨-6,2,7,34,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.s 3 1,.s 3 1,.s 3 1,.s 3 1]⟩,
    ⟨-6,2,8,32,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 2 2,.s 2 2,.s 2 2,.s 2 2]⟩,
    ⟨-6,2,9,31,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 0 2,.s 0 2,.s 0 2,.s 0 2]⟩,
    ⟨-6,2,10,33,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 29 2,.s 29 2,.s 29 2,.s 29 2]⟩,
    ⟨-6,2,11,30,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.f ⟨11,6,0,0,1,0,0,0,0⟩,.f ⟨11,6,1,0,2,0,0,0,0⟩,.s 30 0,.s 30 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0]],[.s 19 1,.s 19 1,.s 19 1,.s 19 1]⟩,
    ⟨-5,2,0,25,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 16 0,.s 16 0,.s 16 0,.s 16 0]⟩,
    ⟨-5,2,1,27,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 21 1,.s 21 1,.s 21 1,.s 21 1]⟩,
    ⟨-5,2,2,26,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 12 0,.s 12 0,.s 12 0,.s 12 0]⟩,
    ⟨-5,2,3,28,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 13 0,.s 13 0,.s 13 0,.s 13 0]⟩,
    ⟨-5,2,4,24,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.f ⟨11,19,0,0,0,0,0,0,0⟩,.f ⟨11,19,1,0,1,0,0,0,0⟩,.s 7 0,.s 7 0],[.f ⟨11,22,0,0,0,0,0,0,0⟩,.f ⟨11,22,1,0,1,0,0,0,0⟩,.s 10 0,.s 10 0]],[.f ⟨11,22,0,0,0,0,0,0,0⟩,.f ⟨11,22,1,0,1,0,0,0,0⟩,.s 10 0,.s 10 0]⟩,
    ⟨-5,2,5,27,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.f ⟨22,18,0,0,0,0,0,0,0⟩,.f ⟨22,18,0,0,0,1,0,1,0⟩,.s 42 0,.s 42 0],[.f ⟨22,22,0,0,0,0,0,0,0⟩,.f ⟨22,22,0,0,0,1,0,1,0⟩,.s 46 0,.s 46 0]],[.f ⟨22,18,0,0,0,0,0,0,0⟩,.f ⟨22,18,0,0,0,1,0,1,0⟩,.s 42 0,.s 42 0]⟩,
    ⟨-5,2,6,26,[[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.s 47 1,.s 47 1,.s 47 1,.s 47 1]⟩,
    ⟨-5,2,7,29,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.s 15 1,.s 15 1,.s 15 1,.s 15 1]⟩,
    ⟨-5,2,8,27,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 14 2,.s 14 2,.s 14 2,.s 14 2]⟩,
    ⟨-5,2,9,26,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 12 2,.s 12 2,.s 12 2,.s 12 2]⟩,
    ⟨-5,2,10,28,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 41 2,.s 41 2,.s 41 2,.s 41 2]⟩,
    ⟨-5,2,11,25,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.f ⟨22,18,0,0,0,0,0,0,0⟩,.f ⟨22,18,0,0,0,1,0,1,0⟩,.s 42 0,.s 42 0],[.f ⟨11,19,0,0,0,0,0,0,0⟩,.f ⟨11,19,1,0,1,0,0,0,0⟩,.s 7 0,.s 7 0]],[.f ⟨11,19,0,0,0,0,0,0,1⟩,.f ⟨11,19,1,0,1,0,0,0,1⟩,.s 7 1,.s 7 1]⟩,
    ⟨-4,1,0,20,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 28 0,.s 28 0,.s 28 0,.s 28 0]⟩,
    ⟨-4,1,1,22,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 33 1,.s 33 1,.s 33 1,.s 33 1]⟩,
    ⟨-4,1,2,21,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 24 0,.s 24 0,.s 24 0,.s 24 0]⟩,
    ⟨-4,1,3,23,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 25 0,.s 25 0,.s 25 0,.s 25 0]⟩,
    ⟨-4,1,4,19,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]⟩,
    ⟨-4,1,5,22,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.f ⟨11,18,0,0,0,0,0,0,0⟩,.f ⟨11,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0],[.f ⟨11,22,0,0,0,0,0,0,0⟩,.f ⟨11,22,1,0,1,0,0,0,0⟩,.s 10 0,.s 10 0]],[.f ⟨11,18,0,0,0,0,0,0,0⟩,.f ⟨11,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0]⟩,
    ⟨-4,1,6,21,[[.f ⟨12,17,0,0,1,0,0,0,0⟩,.s 5 0,.f ⟨12,17,0,1,2,0,0,0,0⟩,.s 5 0],[.f ⟨12,23,0,0,1,0,0,0,0⟩,.s 11 0,.f ⟨12,23,0,1,2,0,0,0,0⟩,.s 11 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.f ⟨12,23,0,0,1,0,0,0,1⟩,.s 11 1,.f ⟨12,23,0,1,2,0,0,0,1⟩,.s 11 1]⟩,
    ⟨-4,1,7,24,[[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.s 27 1,.s 27 1,.s 27 1,.s 27 1]⟩,
    ⟨-4,1,8,22,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 26 2,.s 26 2,.s 26 2,.s 26 2]⟩,
    ⟨-4,1,9,21,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 24 2,.s 24 2,.s 24 2,.s 24 2]⟩,
    ⟨-4,1,10,23,[[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.f ⟨12,17,0,0,1,0,0,0,0⟩,.s 5 0,.f ⟨12,17,0,1,2,0,0,0,0⟩,.s 5 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.f ⟨12,17,0,0,1,0,0,0,2⟩,.s 5 2,.f ⟨12,17,0,1,2,0,0,0,2⟩,.s 5 2]⟩,
    ⟨-4,1,11,20,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.f ⟨11,18,0,0,0,0,0,0,0⟩,.f ⟨11,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0]],[.s 43 1,.s 43 1,.s 43 1,.s 43 1]⟩,
    ⟨-3,1,0,15,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 40 0,.s 40 0,.s 40 0,.s 40 0]⟩,
    ⟨-3,1,1,17,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 45 1,.s 45 1,.s 45 1,.s 45 1]⟩,
    ⟨-3,1,2,16,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 36 0,.s 36 0,.s 36 0,.s 36 0]⟩,
    ⟨-3,1,3,18,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 37 0,.s 37 0,.s 37 0,.s 37 0]⟩,
    ⟨-3,1,4,14,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.f ⟨11,7,0,0,0,0,0,0,0⟩,.f ⟨11,7,1,0,1,0,0,0,0⟩,.s 31 0,.s 31 0],[.f ⟨11,10,0,0,0,0,0,0,0⟩,.f ⟨11,10,1,0,1,0,0,0,0⟩,.s 34 0,.s 34 0]],[.f ⟨11,10,0,0,0,0,0,0,0⟩,.f ⟨11,10,1,0,1,0,0,0,0⟩,.s 34 0,.s 34 0]⟩,
    ⟨-3,1,5,17,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.f ⟨22,42,0,0,0,0,0,0,0⟩,.f ⟨22,42,0,0,0,1,0,1,0⟩,.s 18 0,.s 18 0],[.f ⟨22,46,0,0,0,0,0,0,0⟩,.f ⟨22,46,0,0,0,1,0,1,0⟩,.s 22 0,.s 22 0]],[.f ⟨22,42,0,0,0,0,0,0,0⟩,.f ⟨22,42,0,0,0,1,0,1,0⟩,.s 18 0,.s 18 0]⟩,
    ⟨-3,1,6,16,[[.f ⟨12,5,0,0,1,0,0,0,0⟩,.s 17 0,.f ⟨12,5,0,1,2,0,0,0,0⟩,.s 17 0],[.f ⟨12,11,0,0,1,0,0,0,0⟩,.s 23 0,.f ⟨12,11,0,1,2,0,0,0,0⟩,.s 23 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.f ⟨12,11,0,0,1,0,0,0,1⟩,.s 23 1,.f ⟨12,11,0,1,2,0,0,0,1⟩,.s 23 1]⟩,
    ⟨-3,1,7,19,[[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.s 39 1,.s 39 1,.s 39 1,.s 39 1]⟩,
    ⟨-3,1,8,17,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 38 2,.s 38 2,.s 38 2,.s 38 2]⟩,
    ⟨-3,1,9,16,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 36 2,.s 36 2,.s 36 2,.s 36 2]⟩,
    ⟨-3,1,10,18,[[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.f ⟨12,5,0,0,1,0,0,0,0⟩,.s 17 0,.f ⟨12,5,0,1,2,0,0,0,0⟩,.s 17 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.f ⟨12,5,0,0,1,0,0,0,2⟩,.s 17 2,.f ⟨12,5,0,1,2,0,0,0,2⟩,.s 17 2]⟩,
    ⟨-3,1,11,15,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.f ⟨22,42,0,0,0,0,0,0,0⟩,.f ⟨22,42,0,0,0,1,0,1,0⟩,.s 18 0,.s 18 0],[.f ⟨11,7,0,0,0,0,0,0,0⟩,.f ⟨11,7,1,0,1,0,0,0,0⟩,.s 31 0,.s 31 0]],[.f ⟨11,7,0,0,0,0,0,0,1⟩,.f ⟨11,7,1,0,1,0,0,0,1⟩,.s 31 1,.s 31 1]⟩],20,10⟩,
  ⟨2,-2,0,-2,-2,[(-2,2,1),(0,-2,1)],-2,2,1,4,0,-2,1,4,
   [⟨-4,-2,0,26,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 4 0,.s 4 0,.s 4 0,.s 4 0]⟩,
    ⟨-4,-2,1,27,[[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 5 0,.s 5 0,.s 5 0,.s 5 0],[.s 9 0,.s 9 0,.s 9 0,.s 9 0]],[.s 5 0,.s 5 0,.s 5 0,.s 5 0]⟩,
    ⟨-4,-2,2,27,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 6 0,.s 6 0,.s 6 0,.s 6 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 0 0,.s 0 0,.s 0 0,.s 0 0]⟩,
    ⟨-4,-2,3,28,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 7 0,.s 7 0,.s 7 0,.s 7 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 1 0,.s 1 0,.s 1 0,.s 1 0]⟩,
    ⟨-4,-2,4,25,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 19 0,.s 19 0,.s 19 0,.s 19 0]⟩,
    ⟨-4,-2,5,26,[[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 42 0,.s 42 0,.s 42 0,.s 42 0]⟩,
    ⟨-4,-2,6,28,[[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0],[.s 2 0,.s 2 0,.s 2 0,.s 2 0]],[.s 2 1,.s 2 1,.s 2 1,.s 2 1]⟩,
    ⟨-4,-2,7,29,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0]],[.s 3 1,.s 3 1,.s 3 1,.s 3 1]⟩,
    ⟨-4,-2,8,28,[[.s 2 0,.s 2 0,.s 2 0,.s 2 0],[.s 3 0,.s 3 0,.s 3 0,.s 3 0],[.s 10 0,.s 10 0,.s 10 0,.s 10 0]],[.s 2 2,.s 2 2,.s 2 2,.s 2 2]⟩,
    ⟨-4,-2,9,26,[[.s 0 0,.s 0 0,.s 0 0,.s 0 0],[.s 1 0,.s 1 0,.s 1 0,.s 1 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]],[.s 11 0,.s 11 0,.s 11 0,.s 11 0]⟩,
    ⟨-4,-2,10,29,[[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 8 0,.s 8 0,.s 8 0,.s 8 0]],[.s 8 2,.s 8 2,.s 8 2,.s 8 2]⟩,
    ⟨-4,-2,11,25,[[.s 9 0,.s 9 0,.s 9 0,.s 9 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0]],[.s 19 1,.s 19 1,.s 19 1,.s 19 1]⟩,
    ⟨-3,-2,0,21,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 16 0,.s 16 0,.s 16 0,.s 16 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 16 0,.s 16 0,.s 16 0,.s 16 0]⟩,
    ⟨-3,-2,1,22,[[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 21 0,.s 21 0,.s 21 0,.s 21 0]],[.s 17 0,.s 17 0,.s 17 0,.s 17 0]⟩,
    ⟨-3,-2,2,22,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 18 0,.s 18 0,.s 18 0,.s 18 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 12 0,.s 12 0,.s 12 0,.s 12 0]⟩,
    ⟨-3,-2,3,23,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 19 0,.s 19 0,.s 19 0,.s 19 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 13 0,.s 13 0,.s 13 0,.s 13 0]⟩,
    ⟨-3,-2,4,20,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.f ⟨1,19,0,0,0,0,0,0,0⟩,.s 7 0,.f ⟨1,19,0,1,1,0,0,0,0⟩,.s 7 0],[.f ⟨1,22,0,0,0,0,0,0,0⟩,.s 10 0,.f ⟨1,22,0,1,1,0,0,0,0⟩,.s 10 0]],[.f ⟨1,19,0,0,0,0,0,0,0⟩,.s 7 0,.f ⟨1,19,0,1,1,0,0,0,0⟩,.s 7 0]⟩,
    ⟨-3,-2,5,21,[[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 30 0,.s 30 0,.s 30 0,.s 30 0]⟩,
    ⟨-3,-2,6,23,[[.f ⟨1,5,0,0,1,0,0,0,0⟩,.s 29 0,.f ⟨1,5,0,1,2,0,0,0,0⟩,.s 29 0],[.f ⟨1,11,0,0,1,0,0,0,0⟩,.s 35 0,.f ⟨1,11,0,1,2,0,0,0,0⟩,.s 35 0],[.s 14 0,.s 14 0,.s 14 0,.s 14 0]],[.s 14 1,.s 14 1,.s 14 1,.s 14 1]⟩,
    ⟨-3,-2,7,24,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.s 11 0,.s 11 0,.s 11 0,.s 11 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0]],[.s 15 1,.s 15 1,.s 15 1,.s 15 1]⟩,
    ⟨-3,-2,8,23,[[.s 14 0,.s 14 0,.s 14 0,.s 14 0],[.s 15 0,.s 15 0,.s 15 0,.s 15 0],[.s 22 0,.s 22 0,.s 22 0,.s 22 0]],[.s 14 2,.s 14 2,.s 14 2,.s 14 2]⟩,
    ⟨-3,-2,9,21,[[.s 12 0,.s 12 0,.s 12 0,.s 12 0],[.s 13 0,.s 13 0,.s 13 0,.s 13 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]],[.s 23 0,.s 23 0,.s 23 0,.s 23 0]⟩,
    ⟨-3,-2,10,24,[[.s 4 0,.s 4 0,.s 4 0,.s 4 0],[.f ⟨1,5,0,0,1,0,0,0,0⟩,.s 29 0,.f ⟨1,5,0,1,2,0,0,0,0⟩,.s 29 0],[.s 20 0,.s 20 0,.s 20 0,.s 20 0]],[.s 20 2,.s 20 2,.s 20 2,.s 20 2]⟩,
    ⟨-3,-2,11,20,[[.s 21 0,.s 21 0,.s 21 0,.s 21 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.f ⟨1,19,0,0,0,0,0,0,0⟩,.s 7 0,.f ⟨1,19,0,1,1,0,0,0,0⟩,.s 7 0]],[.f ⟨1,19,0,0,0,0,0,0,1⟩,.s 7 1,.f ⟨1,19,0,1,1,0,0,0,1⟩,.s 7 1]⟩,
    ⟨-3,-1,0,18,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 28 0,.s 28 0,.s 28 0,.s 28 0]⟩,
    ⟨-3,-1,1,19,[[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 29 0,.s 29 0,.s 29 0,.s 29 0],[.s 33 0,.s 33 0,.s 33 0,.s 33 0]],[.s 29 0,.s 29 0,.s 29 0,.s 29 0]⟩,
    ⟨-3,-1,2,19,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 30 0,.s 30 0,.s 30 0,.s 30 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 24 0,.s 24 0,.s 24 0,.s 24 0]⟩,
    ⟨-3,-1,3,20,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 31 0,.s 31 0,.s 31 0,.s 31 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 25 0,.s 25 0,.s 25 0,.s 25 0]⟩,
    ⟨-3,-1,4,17,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 43 0,.s 43 0,.s 43 0,.s 43 0]⟩,
    ⟨-3,-1,5,18,[[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.f ⟨12,6,0,0,1,0,0,0,0⟩,.f ⟨12,6,1,0,2,0,0,0,0⟩,.s 18 0,.s 18 0],[.f ⟨12,10,0,0,1,0,0,0,0⟩,.f ⟨12,10,1,0,2,0,0,0,0⟩,.s 22 0,.s 22 0]],[.f ⟨12,6,0,0,1,0,0,0,0⟩,.f ⟨12,6,1,0,2,0,0,0,0⟩,.s 18 0,.s 18 0]⟩,
    ⟨-3,-1,6,20,[[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 23 0,.s 23 0,.s 23 0,.s 23 0],[.s 26 0,.s 26 0,.s 26 0,.s 26 0]],[.s 26 1,.s 26 1,.s 26 1,.s 26 1]⟩,
    ⟨-3,-1,7,21,[[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0]],[.s 27 1,.s 27 1,.s 27 1,.s 27 1]⟩,
    ⟨-3,-1,8,20,[[.s 26 0,.s 26 0,.s 26 0,.s 26 0],[.s 27 0,.s 27 0,.s 27 0,.s 27 0],[.s 34 0,.s 34 0,.s 34 0,.s 34 0]],[.s 26 2,.s 26 2,.s 26 2,.s 26 2]⟩,
    ⟨-3,-1,9,18,[[.s 24 0,.s 24 0,.s 24 0,.s 24 0],[.s 25 0,.s 25 0,.s 25 0,.s 25 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]],[.s 35 0,.s 35 0,.s 35 0,.s 35 0]⟩,
    ⟨-3,-1,10,21,[[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 17 0,.s 17 0,.s 17 0,.s 17 0],[.s 32 0,.s 32 0,.s 32 0,.s 32 0]],[.s 32 2,.s 32 2,.s 32 2,.s 32 2]⟩,
    ⟨-3,-1,11,17,[[.s 33 0,.s 33 0,.s 33 0,.s 33 0],[.f ⟨12,6,0,0,1,0,0,0,0⟩,.f ⟨12,6,1,0,2,0,0,0,0⟩,.s 18 0,.s 18 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0]],[.s 43 1,.s 43 1,.s 43 1,.s 43 1]⟩,
    ⟨-2,-1,0,13,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 40 0,.s 40 0,.s 40 0,.s 40 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 40 0,.s 40 0,.s 40 0,.s 40 0]⟩,
    ⟨-2,-1,1,14,[[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 41 0,.s 41 0,.s 41 0,.s 41 0],[.s 45 0,.s 45 0,.s 45 0,.s 45 0]],[.s 41 0,.s 41 0,.s 41 0,.s 41 0]⟩,
    ⟨-2,-1,2,14,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 42 0,.s 42 0,.s 42 0,.s 42 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 36 0,.s 36 0,.s 36 0,.s 36 0]⟩,
    ⟨-2,-1,3,15,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 43 0,.s 43 0,.s 43 0,.s 43 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 37 0,.s 37 0,.s 37 0,.s 37 0]⟩,
    ⟨-2,-1,4,12,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.f ⟨1,7,0,0,0,0,0,0,0⟩,.s 31 0,.f ⟨1,7,0,1,1,0,0,0,0⟩,.s 31 0],[.f ⟨1,10,0,0,0,0,0,0,0⟩,.s 34 0,.f ⟨1,10,0,1,1,0,0,0,0⟩,.s 34 0]],[.f ⟨1,7,0,0,0,0,0,0,0⟩,.s 31 0,.f ⟨1,7,0,1,1,0,0,0,0⟩,.s 31 0]⟩,
    ⟨-2,-1,5,13,[[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.f ⟨12,18,0,0,0,0,0,0,0⟩,.f ⟨12,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0],[.f ⟨12,22,0,0,0,0,0,0,0⟩,.f ⟨12,22,1,0,1,0,0,0,0⟩,.s 10 0,.s 10 0]],[.f ⟨12,18,0,0,0,0,0,0,0⟩,.f ⟨12,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0]⟩,
    ⟨-2,-1,6,15,[[.f ⟨1,17,0,0,0,0,0,0,0⟩,.s 5 0,.f ⟨1,17,0,1,1,0,0,0,0⟩,.s 5 0],[.f ⟨1,23,0,0,0,0,0,0,0⟩,.s 11 0,.f ⟨1,23,0,1,1,0,0,0,0⟩,.s 11 0],[.s 38 0,.s 38 0,.s 38 0,.s 38 0]],[.s 38 1,.s 38 1,.s 38 1,.s 38 1]⟩,
    ⟨-2,-1,7,16,[[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.s 35 0,.s 35 0,.s 35 0,.s 35 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0]],[.s 39 1,.s 39 1,.s 39 1,.s 39 1]⟩,
    ⟨-2,-1,8,15,[[.s 38 0,.s 38 0,.s 38 0,.s 38 0],[.s 39 0,.s 39 0,.s 39 0,.s 39 0],[.s 46 0,.s 46 0,.s 46 0,.s 46 0]],[.s 38 2,.s 38 2,.s 38 2,.s 38 2]⟩,
    ⟨-2,-1,9,13,[[.s 36 0,.s 36 0,.s 36 0,.s 36 0],[.s 37 0,.s 37 0,.s 37 0,.s 37 0],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]],[.s 47 0,.s 47 0,.s 47 0,.s 47 0]⟩,
    ⟨-2,-1,10,16,[[.s 28 0,.s 28 0,.s 28 0,.s 28 0],[.f ⟨1,17,0,0,0,0,0,0,0⟩,.s 5 0,.f ⟨1,17,0,1,1,0,0,0,0⟩,.s 5 0],[.s 44 0,.s 44 0,.s 44 0,.s 44 0]],[.s 44 2,.s 44 2,.s 44 2,.s 44 2]⟩,
    ⟨-2,-1,11,12,[[.s 45 0,.s 45 0,.s 45 0,.s 45 0],[.f ⟨12,18,0,0,0,0,0,0,0⟩,.f ⟨12,18,1,0,1,0,0,0,0⟩,.s 6 0,.s 6 0],[.f ⟨1,7,0,0,0,0,0,0,0⟩,.s 31 0,.f ⟨1,7,0,1,1,0,0,0,0⟩,.s 31 0]],[.f ⟨1,7,0,0,0,0,0,0,1⟩,.s 31 1,.f ⟨1,7,0,1,1,0,0,0,1⟩,.s 31 1]⟩],10,16⟩]

set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[],[(false,0,1),(false,2,1),(true,2,1)],[(false,2,1),(true,2,1)],[(false,1,1),(false,2,2),(true,2,1)],[(false,1,1),(false,2,1),(true,2,1)],[(false,1,2),(false,2,1),(true,2,1)],[(false,1,1),(true,2,1)],[(false,1,1),(false,3,1),(true,2,1)],[(false,3,1),(true,2,1)],[(false,0,1),(false,3,2),(true,2,1)],[(false,0,1),(false,3,1),(true,2,1)],[(false,0,2),(false,3,1),(true,2,1)],[(false,0,1),(true,2,1)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,0,2),(false,2,2),(true,0,1)],[(false,0,2),(false,2,4),(true,0,1)],[(false,2,2),(true,0,1)],[(false,3,2),(true,1,1)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,0,4),(false,2,2),(true,1,1)],[(false,0,2),(false,2,2),(true,1,1)],[(false,3,2),(true,0,1)],[(false,2,2),(true,1,1)]],
  [[(false,0,1),(false,2,1),(true,2,2)],[],[(false,1,1),(false,2,1),(true,0,2)],[(false,1,1),(false,2,3),(true,0,2)],[(false,1,1),(true,2,1)],[(false,0,1),(false,2,3),(true,0,2)],[(false,0,1),(false,2,1),(true,0,2)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,1),(true,2,2)],[(false,0,3),(false,2,1),(true,2,2)],[(false,0,1),(true,2,1)],[(false,0,1),(false,2,3),(true,1,2)],[(false,0,1),(false,2,1),(true,1,2)],[(false,1,2),(true,1,1)],[(false,1,1),(false,2,1),(true,1,1)],[(false,1,1),(false,2,3),(true,1,1)],[(false,2,2),(true,1,1)],[(false,0,1),(false,2,3),(true,1,1)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,0,2),(true,0,1),(true,1,3)],[(false,2,2),(true,0,1)],[(false,0,1),(false,2,3),(true,0,1)],[(false,0,1),(false,2,1),(true,0,1)],[(false,0,2),(true,0,1)]],
  [[(false,2,1),(true,2,1)],[(false,0,1),(false,2,1),(true,1,1)],[],[(false,1,2),(false,2,1),(true,0,1)],[(false,1,1),(false,2,1),(true,0,1)],[(false,1,1),(false,2,2),(true,0,1)],[(false,1,1),(true,2,1)],[(false,0,1),(false,2,1),(true,0,1)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,2),(true,2,1)],[(false,0,1),(false,2,1),(true,2,1)],[(false,0,2),(false,2,1),(true,2,1)],[(false,0,1),(true,2,1)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,1,4),(false,2,2),(true,1,1)],[(false,1,2),(false,2,2),(true,1,1)],[(false,1,2),(false,2,4),(true,1,1)],[(false,2,2),(true,1,1)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,0,2),(true,0,1),(true,1,1)],[(false,0,2),(true,0,1),(true,1,2)],[(false,2,2),(true,0,1)],[(false,0,2),(false,2,2),(true,0,1)]],
  [[(false,0,2),(false,2,1),(true,1,5)],[(false,0,1),(false,2,3),(true,1,5)],[(false,0,2),(false,2,1),(true,1,5)],[],[(false,1,3),(false,2,1),(true,0,5)],[(false,1,4),(false,2,3),(true,0,5)],[(false,1,1),(false,2,2),(true,0,5)],[(false,0,1),(false,2,3),(true,0,5)],[(false,0,2),(false,2,1),(true,0,5)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,3),(true,2,5)],[(false,0,3),(false,2,4),(true,2,5)],[(false,0,2),(false,2,1),(true,2,5)],[(false,0,4),(false,2,2),(true,0,5)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,1,6),(false,2,2),(true,1,5)],[(false,1,8),(false,2,6),(true,1,5)],[(false,1,2),(false,2,4),(true,1,5)],[(false,0,2),(false,2,6),(true,1,5)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,0,2),(true,0,1),(true,1,3)],[(false,0,2),(true,0,3),(true,1,2)],[(false,0,2),(false,2,6),(true,0,5)]],
  [[(false,0,1),(false,2,1),(true,1,2)],[(false,0,1),(true,2,1)],[(false,0,1),(false,2,1),(true,1,2)],[(false,0,3),(false,2,1),(true,1,2)],[],[(false,1,3),(false,2,1),(true,0,2)],[(false,1,1),(false,2,1),(true,0,2)],[(false,1,1),(true,2,1)],[(false,0,1),(false,2,1),(true,0,2)],[(false,0,3),(false,2,1),(true,0,2)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,3),(true,2,2)],[(false,0,1),(false,2,1),(true,2,2)],[(false,0,1),(false,2,1),(true,0,1)],[(false,0,3),(false,2,1),(true,0,1)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,1,3),(false,2,1),(true,1,1)],[(false,1,1),(false,2,1),(true,1,1)],[(false,2,2),(true,1,1)],[(false,0,1),(false,2,1),(true,1,1)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,0,2),(true,0,1),(true,1,1)],[(false,2,2),(true,0,1)]],
  [[(false,0,1),(false,2,2),(true,1,5)],[(false,0,3),(false,2,1),(true,2,5)],[(false,0,1),(false,2,2),(true,1,5)],[(false,0,4),(false,2,3),(true,1,5)],[(false,0,3),(false,2,1),(true,1,5)],[],[(false,1,2),(false,2,1),(true,0,5)],[(false,1,1),(false,2,3),(true,0,5)],[(false,0,1),(false,2,2),(true,0,5)],[(false,0,4),(false,2,3),(true,0,5)],[(false,0,3),(false,2,1),(true,0,5)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,2),(true,2,5)],[(false,0,2),(false,2,4),(true,0,5)],[(false,0,8),(false,2,6),(true,0,5)],[(false,0,6),(false,2,2),(true,0,5)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,1,4),(false,2,2),(true,1,5)],[(false,1,2),(false,2,6),(true,1,5)],[(false,0,2),(false,2,4),(true,1,5)],[(false,0,8),(false,2,6),(true,1,5)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,0,2),(true,0,1),(true,1,3)]],
  [[(false,2,1),(true,1,1)],[(false,0,1),(false,2,1),(true,2,1)],[(false,0,1),(true,2,1)],[(false,0,1),(false,2,2),(true,1,1)],[(false,0,1),(false,2,1),(true,1,1)],[(false,0,2),(false,2,1),(true,1,1)],[],[(false,1,1),(false,2,1),(true,0,1)],[(false,1,1),(true,2,1)],[(false,0,1),(false,2,2),(true,0,1)],[(false,0,1),(false,2,1),(true,0,1)],[(false,0,2),(false,2,1),(true,0,1)],[(false,2,1),(true,2,1)],[(false,2,2),(true,0,1)],[(false,0,2),(false,2,4),(true,0,1)],[(false,0,2),(false,2,2),(true,0,1)],[(false,0,4),(false,2,2),(true,0,1)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,1,2),(false,2,2),(true,1,1)],[(false,2,2),(true,1,1)],[(false,0,2),(false,2,4),(true,1,1)],[(false,0,2),(false,2,2),(true,1,1)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)]],
  [[(false,0,1),(false,2,1),(true,3,2)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,1),(true,2,2)],[(false,0,3),(false,2,1),(true,2,2)],[(false,0,1),(true,2,1)],[(false,0,1),(false,2,3),(true,1,2)],[(false,0,1),(false,2,1),(true,1,2)],[],[(false,1,1),(false,2,1),(true,0,2)],[(false,1,1),(false,2,3),(true,0,2)],[(false,1,1),(true,2,1)],[(false,0,1),(false,2,3),(true,0,2)],[(false,0,1),(false,2,1),(true,0,2)],[(false,0,2),(true,1,1)],[(false,0,2),(true,0,1),(true,1,3)],[(false,2,2),(true,0,1)],[(false,0,1),(false,2,3),(true,0,1)],[(false,0,1),(false,2,1),(true,0,1)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,1,1),(false,2,1),(true,1,1)],[(false,1,1),(false,2,3),(true,1,1)],[(false,2,2),(true,1,1)],[(false,0,1),(false,2,3),(true,1,1)],[(false,1,2),(true,0,1)]],
  [[(false,2,1),(true,3,1)],[(false,0,1),(false,2,1),(true,0,1)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,2),(true,2,1)],[(false,0,1),(false,2,1),(true,2,1)],[(false,0,2),(false,2,1),(true,2,1)],[(false,0,1),(true,2,1)],[(false,0,1),(false,2,1),(true,1,1)],[],[(false,1,2),(false,2,1),(true,0,1)],[(false,1,1),(false,2,1),(true,0,1)],[(false,1,1),(false,2,2),(true,0,1)],[(false,1,1),(true,2,1)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,0,2),(true,0,1),(true,1,1)],[(false,0,2),(true,0,1),(true,1,2)],[(false,2,2),(true,0,1)],[(false,0,2),(false,2,2),(true,0,1)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,1,4),(false,2,2),(true,1,1)],[(false,1,2),(false,2,2),(true,1,1)],[(false,1,2),(false,2,4),(true,1,1)],[(false,2,2),(true,1,1)]],
  [[(false,0,2),(false,2,1),(true,0,5)],[(false,0,1),(false,2,3),(true,0,5)],[(false,0,2),(false,2,1),(true,0,5)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,3),(true,2,5)],[(false,0,3),(false,2,4),(true,2,5)],[(false,0,2),(false,2,1),(true,2,5)],[(false,0,1),(false,2,3),(true,1,5)],[(false,0,2),(false,2,1),(true,1,5)],[],[(false,1,3),(false,2,1),(true,0,5)],[(false,1,4),(false,2,3),(true,0,5)],[(false,1,1),(false,2,2),(true,0,5)],[(false,0,2),(false,2,6),(true,1,5)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,0,2),(true,0,1),(true,1,3)],[(false,0,2),(true,0,3),(true,1,2)],[(false,0,2),(false,2,6),(true,0,5)],[(false,0,4),(false,2,2),(true,0,5)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,1,6),(false,2,2),(true,1,5)],[(false,1,8),(false,2,6),(true,1,5)],[(false,1,2),(false,2,4),(true,1,5)]],
  [[(false,0,1),(false,2,1),(true,0,2)],[(false,1,1),(true,2,1)],[(false,0,1),(false,2,1),(true,0,2)],[(false,0,3),(false,2,1),(true,0,2)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,3),(true,2,2)],[(false,0,1),(false,2,1),(true,2,2)],[(false,0,1),(true,2,1)],[(false,0,1),(false,2,1),(true,1,2)],[(false,0,3),(false,2,1),(true,1,2)],[],[(false,1,3),(false,2,1),(true,0,2)],[(false,1,1),(false,2,1),(true,0,2)],[(false,2,2),(true,1,1)],[(false,0,1),(false,2,1),(true,1,1)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,0,2),(true,0,1),(true,1,1)],[(false,2,2),(true,0,1)],[(false,0,1),(false,2,1),(true,0,1)],[(false,0,3),(false,2,1),(true,0,1)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,1,3),(false,2,1),(true,1,1)],[(false,1,1),(false,2,1),(true,1,1)]],
  [[(false,0,1),(false,2,2),(true,0,5)],[(false,1,1),(false,2,3),(true,0,5)],[(false,0,1),(false,2,2),(true,0,5)],[(false,0,4),(false,2,3),(true,0,5)],[(false,0,3),(false,2,1),(true,0,5)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,2),(true,2,5)],[(false,0,3),(false,2,1),(true,2,5)],[(false,0,1),(false,2,2),(true,1,5)],[(false,0,4),(false,2,3),(true,1,5)],[(false,0,3),(false,2,1),(true,1,5)],[],[(false,1,2),(false,2,1),(true,0,5)],[(false,1,2),(false,2,6),(true,1,5)],[(false,0,2),(false,2,4),(true,1,5)],[(false,0,8),(false,2,6),(true,1,5)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,0,2),(true,0,1),(true,1,3)],[(false,0,2),(false,2,4),(true,0,5)],[(false,0,8),(false,2,6),(true,0,5)],[(false,0,6),(false,2,2),(true,0,5)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)],[(false,1,4),(false,2,2),(true,1,5)]],
  [[(false,2,1),(true,0,1)],[(false,1,1),(false,2,1),(true,0,1)],[(false,1,1),(true,2,1)],[(false,0,1),(false,2,2),(true,0,1)],[(false,0,1),(false,2,1),(true,0,1)],[(false,0,2),(false,2,1),(true,0,1)],[(false,2,1),(true,2,1)],[(false,0,1),(false,2,1),(true,2,1)],[(false,0,1),(true,2,1)],[(false,0,1),(false,2,2),(true,1,1)],[(false,0,1),(false,2,1),(true,1,1)],[(false,0,2),(false,2,1),(true,1,1)],[],[(false,1,2),(false,2,2),(true,1,1)],[(false,2,2),(true,1,1)],[(false,0,2),(false,2,4),(true,1,1)],[(false,0,2),(false,2,2),(true,1,1)],[(false,1,2),(true,0,1)],[(false,0,2),(true,1,1)],[(false,2,2),(true,0,1)],[(false,0,2),(false,2,4),(true,0,1)],[(false,0,2),(false,2,2),(true,0,1)],[(false,0,4),(false,2,2),(true,0,1)],[(false,0,2),(true,0,1)],[(false,1,2),(true,1,1)]],
  [[(false,0,1),(true,0,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,3),(false,1,1),(true,0,2)],[(false,0,2),(false,1,1),(true,0,2)],[(false,0,3),(false,1,2),(true,0,2)],[(false,0,1),(true,2,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,0,3),(false,1,1),(true,1,2)],[(false,1,1),(true,2,2)],[(false,0,3),(false,1,2),(true,1,2)],[(false,0,1),(false,1,1),(true,1,2)],[],[(false,0,1),(true,1,1)],[(false,0,3),(false,1,1),(true,1,1)],[(false,0,2),(false,1,1),(true,1,1)],[(false,0,3),(false,1,2),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)],[(false,0,1),(true,0,1)],[(false,0,3),(false,1,1),(true,0,1)],[(false,0,2),(false,1,1),(true,0,1)],[(false,0,3),(false,1,2),(true,0,1)],[(false,0,1),(false,1,1),(true,0,1)],[(false,1,1),(true,0,1)]],
  [[(false,1,1),(true,1,2)],[(false,0,1),(false,1,3),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,1),(false,1,1),(true,0,2)],[(false,0,2),(false,1,3),(true,0,2)],[(false,0,1),(false,1,2),(true,0,2)],[(false,0,1),(false,1,3),(true,0,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,0,1),(false,1,1),(true,1,2)],[(false,0,2),(false,1,3),(true,1,2)],[(false,1,1),(true,2,2)],[(false,1,1),(true,0,1)],[],[(false,0,1),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)],[(false,0,2),(false,1,3),(true,1,1)],[(false,0,1),(false,1,2),(true,1,1)],[(false,0,1),(false,1,3),(true,1,1)],[(false,0,1),(true,0,1)],[(false,0,1),(false,1,1),(true,0,1)],[(false,0,2),(false,1,3),(true,0,1)],[(false,0,1),(false,1,2),(true,0,1)],[(false,0,1),(false,1,3),(true,0,1)]],
  [[(false,0,1),(false,1,1),(true,1,2)],[(false,0,3),(false,1,2),(true,1,2)],[(false,0,1),(false,1,1),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,3),(false,1,1),(true,0,2)],[(false,0,2),(false,1,1),(true,0,2)],[(false,0,1),(true,2,2)],[(false,0,1),(false,1,1),(true,0,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,0,3),(false,1,1),(true,1,2)],[(false,0,2),(false,1,1),(true,1,2)],[(false,0,1),(false,1,1),(true,0,1)],[(false,1,1),(true,0,1)],[],[(false,0,1),(true,1,1)],[(false,0,3),(false,1,1),(true,1,1)],[(false,0,2),(false,1,1),(true,1,1)],[(false,0,3),(false,1,2),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)],[(false,0,1),(true,0,1)],[(false,0,3),(false,1,1),(true,0,1)],[(false,0,2),(false,1,1),(true,0,1)],[(false,0,3),(false,1,2),(true,0,1)]],
  [[(false,0,1),(false,1,2),(true,1,2)],[(false,1,1),(true,2,2)],[(false,0,1),(false,1,2),(true,1,2)],[(false,0,1),(false,1,3),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,1),(false,1,1),(true,0,2)],[(false,0,2),(false,1,3),(true,0,2)],[(false,0,1),(false,1,2),(true,0,2)],[(false,0,1),(false,1,3),(true,0,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,0,1),(false,1,1),(true,1,2)],[(false,0,1),(false,1,2),(true,0,1)],[(false,0,1),(false,1,3),(true,0,1)],[(false,1,1),(true,0,1)],[],[(false,0,1),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)],[(false,0,2),(false,1,3),(true,1,1)],[(false,0,1),(false,1,2),(true,1,1)],[(false,0,1),(false,1,3),(true,1,1)],[(false,0,1),(true,0,1)],[(false,0,1),(false,1,1),(true,0,1)],[(false,0,2),(false,1,3),(true,0,1)]],
  [[(false,0,1),(true,2,2)],[(false,0,3),(false,1,1),(true,1,2)],[(false,0,2),(false,1,1),(true,1,2)],[(false,0,3),(false,1,2),(true,1,2)],[(false,0,1),(false,1,1),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,3),(false,1,1),(true,0,2)],[(false,0,1),(true,2,2)],[(false,0,3),(false,1,2),(true,0,2)],[(false,0,1),(false,1,1),(true,0,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,0,2),(false,1,1),(true,0,1)],[(false,0,3),(false,1,2),(true,0,1)],[(false,0,1),(false,1,1),(true,0,1)],[(false,1,1),(true,0,1)],[],[(false,0,1),(true,1,1)],[(false,0,3),(false,1,1),(true,1,1)],[(false,0,2),(false,1,1),(true,1,1)],[(false,0,3),(false,1,2),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)],[(false,0,1),(true,0,1)],[(false,0,3),(false,1,1),(true,0,1)]],
  [[(false,1,1),(true,3,2)],[(false,0,1),(true,1,2)],[(false,1,1),(true,2,2)],[(false,0,2),(false,1,3),(true,1,2)],[(false,0,1),(false,1,2),(true,1,2)],[(false,0,1),(false,1,3),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,1),(false,1,1),(true,0,2)],[(false,0,2),(false,1,3),(true,0,2)],[(false,0,1),(true,2,2)],[(false,0,1),(false,1,3),(true,0,2)],[(false,1,1),(true,0,2)],[(false,0,1),(false,1,1),(true,0,1)],[(false,0,2),(false,1,3),(true,0,1)],[(false,0,1),(false,1,2),(true,0,1)],[(false,0,1),(false,1,3),(true,0,1)],[(false,1,1),(true,0,1)],[],[(false,0,1),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)],[(false,0,2),(false,1,3),(true,1,1)],[(false,0,1),(false,1,2),(true,1,1)],[(false,0,1),(false,1,3),(true,1,1)],[(false,0,1),(true,0,1)]],
  [[(false,0,1),(true,1,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,0,3),(false,1,1),(true,1,2)],[(false,1,1),(true,2,2)],[(false,0,3),(false,1,2),(true,1,2)],[(false,0,1),(false,1,1),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,3),(false,1,1),(true,0,2)],[(false,0,2),(false,1,1),(true,0,2)],[(false,0,3),(false,1,2),(true,0,2)],[(false,0,1),(true,2,2)],[(false,0,1),(true,0,1)],[(false,0,3),(false,1,1),(true,0,1)],[(false,0,2),(false,1,1),(true,0,1)],[(false,0,3),(false,1,2),(true,0,1)],[(false,0,1),(false,1,1),(true,0,1)],[(false,1,1),(true,0,1)],[],[(false,0,1),(true,1,1)],[(false,0,3),(false,1,1),(true,1,1)],[(false,0,2),(false,1,1),(true,1,1)],[(false,0,3),(false,1,2),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)]],
  [[(false,1,1),(true,0,2)],[(false,0,1),(false,1,3),(true,0,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,0,1),(false,1,1),(true,1,2)],[(false,0,2),(false,1,3),(true,1,2)],[(false,1,1),(true,2,2)],[(false,0,1),(false,1,3),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,1),(false,1,1),(true,0,2)],[(false,0,2),(false,1,3),(true,0,2)],[(false,0,1),(false,1,2),(true,0,2)],[(false,0,1),(false,1,3),(true,1,1)],[(false,0,1),(true,0,1)],[(false,0,1),(false,1,1),(true,0,1)],[(false,0,2),(false,1,3),(true,0,1)],[(false,0,1),(false,1,2),(true,0,1)],[(false,0,1),(false,1,3),(true,0,1)],[(false,1,1),(true,0,1)],[],[(false,0,1),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)],[(false,0,2),(false,1,3),(true,1,1)],[(false,0,1),(false,1,2),(true,1,1)]],
  [[(false,0,1),(false,1,1),(true,0,2)],[(false,0,1),(true,2,2)],[(false,0,1),(false,1,1),(true,0,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,0,3),(false,1,1),(true,1,2)],[(false,0,2),(false,1,1),(true,1,2)],[(false,0,3),(false,1,2),(true,1,2)],[(false,0,1),(false,1,1),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,3),(false,1,1),(true,0,2)],[(false,0,2),(false,1,1),(true,0,2)],[(false,0,3),(false,1,2),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)],[(false,0,1),(true,0,1)],[(false,0,3),(false,1,1),(true,0,1)],[(false,0,2),(false,1,1),(true,0,1)],[(false,0,3),(false,1,2),(true,0,1)],[(false,0,1),(false,1,1),(true,0,1)],[(false,1,1),(true,0,1)],[],[(false,0,1),(true,1,1)],[(false,0,3),(false,1,1),(true,1,1)],[(false,0,2),(false,1,1),(true,1,1)]],
  [[(false,0,1),(false,1,2),(true,0,2)],[(false,0,2),(false,1,3),(true,0,2)],[(false,0,1),(false,1,2),(true,0,2)],[(false,0,1),(false,1,3),(true,0,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,0,1),(false,1,1),(true,1,2)],[(false,1,1),(true,2,2)],[(false,0,1),(false,1,2),(true,1,2)],[(false,0,1),(false,1,3),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,1),(false,1,1),(true,0,2)],[(false,0,2),(false,1,3),(true,1,1)],[(false,0,1),(false,1,2),(true,1,1)],[(false,0,1),(false,1,3),(true,1,1)],[(false,0,1),(true,0,1)],[(false,0,1),(false,1,1),(true,0,1)],[(false,0,2),(false,1,3),(true,0,1)],[(false,0,1),(false,1,2),(true,0,1)],[(false,0,1),(false,1,3),(true,0,1)],[(false,1,1),(true,0,1)],[],[(false,0,1),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)]],
  [[(false,0,1),(true,3,2)],[(false,0,3),(false,1,1),(true,0,2)],[(false,0,1),(true,2,2)],[(false,0,3),(false,1,2),(true,0,2)],[(false,0,1),(false,1,1),(true,0,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,0,3),(false,1,1),(true,1,2)],[(false,0,2),(false,1,1),(true,1,2)],[(false,0,3),(false,1,2),(true,1,2)],[(false,0,1),(false,1,1),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,0,2)],[(false,0,3),(false,1,1),(true,1,1)],[(false,0,2),(false,1,1),(true,1,1)],[(false,0,3),(false,1,2),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)],[(false,0,1),(true,0,1)],[(false,0,3),(false,1,1),(true,0,1)],[(false,0,2),(false,1,1),(true,0,1)],[(false,0,3),(false,1,2),(true,0,1)],[(false,0,1),(false,1,1),(true,0,1)],[(false,1,1),(true,0,1)],[],[(false,0,1),(true,1,1)]],
  [[(false,1,1),(true,2,2)],[(false,0,1),(true,0,2)],[(false,0,1),(false,1,1),(true,0,2)],[(false,0,2),(false,1,3),(true,0,2)],[(false,0,1),(true,2,2)],[(false,0,1),(false,1,3),(true,0,2)],[(false,1,1),(true,0,2)],[(false,0,1),(true,1,2)],[(false,1,1),(true,2,2)],[(false,0,2),(false,1,3),(true,1,2)],[(false,0,1),(false,1,2),(true,1,2)],[(false,0,1),(false,1,3),(true,1,2)],[(false,1,1),(true,1,2)],[(false,0,1),(true,1,1)],[(false,0,1),(false,1,1),(true,1,1)],[(false,0,2),(false,1,3),(true,1,1)],[(false,0,1),(false,1,2),(true,1,1)],[(false,0,1),(false,1,3),(true,1,1)],[(false,0,1),(true,0,1)],[(false,0,1),(false,1,1),(true,0,1)],[(false,0,2),(false,1,3),(true,0,1)],[(false,0,1),(false,1,2),(true,0,1)],[(false,0,1),(false,1,3),(true,0,1)],[(false,1,1),(true,0,1)],[]]]

def cfg : GalCert.Cfg 12 := ⟨adj, (0, 0, 0), 240, regsData, certsData, 0, 0⟩

set_option maxRecDepth 100000 in
theorem hc : cfg.check = true := by decide +kernel

def tbl : List ℕ := [1, 3, 6, 9, 11, 14, 19, 22, 23, 25, 30, 35, 35, 36, 41, 46, 49, 49, 52, 57, 60, 63, 64, 67, 71, 74, 79, 80, 81, 85, 90, 95, 93, 94, 101, 106, 109, 107, 110, 117, 120, 123, 122, 125, 131, 134, 139, 138, 139, 145, 150, 155, 151, 152, 161, 166, 169, 165, 168, 177, 180, 183, 180, 183, 191, 194, 199, 196, 197, 205, 210, 215, 209, 210, 221, 226, 229, 223, 226, 237, 240, 243, 238, 241, 251, 254, 259, 254, 255, 265, 270, 275, 267, 268, 281, 286, 289, 281, 284, 297, 300, 303, 296, 299, 311, 314, 319, 312, 313, 325, 330, 335, 325, 326, 341, 346, 349, 339, 342, 357, 360, 363, 354, 357, 371, 374, 379, 370, 371, 385, 390, 395, 383, 384, 401, 406, 409, 397, 400, 417, 420, 423, 412, 415, 431, 434, 439, 428, 429, 445, 450, 455, 441, 442, 461, 466, 469, 455, 458, 477, 480, 483, 470, 473, 491, 494, 499, 486, 487, 505, 510, 515, 499, 500, 521, 526, 529, 513, 516, 537, 540, 543, 528, 531, 551, 554, 559, 544, 545, 565, 570, 575, 557, 558, 581, 586, 589, 571, 574, 597, 600, 603, 586, 589, 611, 614, 619, 602, 603, 625, 630, 635, 615, 616, 641, 646, 649, 629, 632, 657, 660, 663, 644, 647, 671, 674, 679, 660, 661, 685, 690, 695, 673, 674, 701, 706, 709, 687, 690, 717, 720, 723, 702, 705, 731, 734, 739, 718, 719, 745, 750, 755, 731, 732, 761, 766, 769, 745, 748, 777, 780, 783, 760, 763, 791, 794, 799, 776, 777, 805, 810, 815, 789, 790, 821, 826, 829, 803, 806, 837, 840, 843, 818, 821, 851, 854, 859, 834, 835, 865, 870, 875, 847, 848, 881, 886, 889, 861, 864, 897, 900, 903, 876, 879, 911, 914, 919, 892, 893, 925, 930, 935, 905, 906, 941, 946, 949, 919, 922, 957, 960, 963, 934, 937, 971, 974, 979, 950, 951, 985, 990, 995, 963, 964, 1001, 1006, 1009, 977, 980, 1017, 1020, 1023, 992, 995, 1031, 1034, 1039, 1008, 1009, 1045, 1050, 1055, 1021, 1022, 1061, 1066, 1069, 1035, 1038, 1077, 1080, 1083, 1050, 1053, 1091, 1094, 1099, 1066, 1067, 1105, 1110, 1115, 1079, 1080, 1121, 1126, 1129, 1093, 1096, 1137, 1140, 1143, 1108, 1111, 1151, 1154, 1159, 1124, 1125, 1165, 1170, 1175, 1137, 1138, 1181, 1186, 1189, 1151, 1154, 1197, 1200, 1203, 1166, 1169, 1211, 1214, 1219, 1182, 1183, 1225, 1230, 1235, 1195, 1196, 1241, 1246, 1249, 1209, 1212, 1257, 1260, 1263, 1224, 1227, 1271, 1274, 1279, 1240, 1241, 1285, 1290, 1295, 1253, 1254, 1301, 1306, 1309, 1267, 1270, 1317, 1320, 1323, 1282, 1285, 1331, 1334, 1339, 1298, 1299, 1345, 1350, 1355, 1311, 1312, 1361, 1366, 1369, 1325, 1328, 1377, 1380, 1383, 1340, 1343, 1391, 1394, 1399, 1356, 1357, 1405, 1410, 1415, 1369, 1370, 1421, 1426, 1429, 1383, 1386, 1437, 1440, 1443, 1398, 1401, 1451, 1454, 1459, 1414, 1415, 1465, 1470, 1475, 1427, 1428, 1481, 1486, 1489, 1441, 1444, 1497, 1500, 1503, 1456, 1459, 1511, 1514, 1519, 1472, 1473, 1525, 1530, 1535, 1485, 1486, 1541, 1546, 1549, 1499, 1502, 1557, 1560, 1563, 1514, 1517, 1571, 1574, 1579, 1530, 1531, 1585, 1590, 1595, 1543, 1544]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA0 : ∀ n < 32, cfg.A (n + 0) = tbl.getD (n + 0) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA1 : ∀ n < 32, cfg.A (n + 32) = tbl.getD (n + 32) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA2 : ∀ n < 32, cfg.A (n + 64) = tbl.getD (n + 64) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA3 : ∀ n < 32, cfg.A (n + 96) = tbl.getD (n + 96) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA4 : ∀ n < 32, cfg.A (n + 128) = tbl.getD (n + 128) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA5 : ∀ n < 32, cfg.A (n + 160) = tbl.getD (n + 160) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA6 : ∀ n < 32, cfg.A (n + 192) = tbl.getD (n + 192) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA7 : ∀ n < 32, cfg.A (n + 224) = tbl.getD (n + 224) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA8 : ∀ n < 32, cfg.A (n + 256) = tbl.getD (n + 256) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA9 : ∀ n < 32, cfg.A (n + 288) = tbl.getD (n + 288) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA10 : ∀ n < 32, cfg.A (n + 320) = tbl.getD (n + 320) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA11 : ∀ n < 32, cfg.A (n + 352) = tbl.getD (n + 352) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA12 : ∀ n < 32, cfg.A (n + 384) = tbl.getD (n + 384) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA13 : ∀ n < 32, cfg.A (n + 416) = tbl.getD (n + 416) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA14 : ∀ n < 32, cfg.A (n + 448) = tbl.getD (n + 448) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA15 : ∀ n < 32, cfg.A (n + 480) = tbl.getD (n + 480) 0 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hA16 : ∀ n < 22, cfg.A (n + 512) = tbl.getD (n + 512) 0 := by decide +kernel

theorem hA : ∀ n < 534, cfg.A n = tbl.getD n 0 := by
  intro n hn
  by_cases h0 : n < 32
  · have e := hA0 (n - 0) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h1 : n < 64
  · have e := hA1 (n - 32) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h2 : n < 96
  · have e := hA2 (n - 64) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h3 : n < 128
  · have e := hA3 (n - 96) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h4 : n < 160
  · have e := hA4 (n - 128) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h5 : n < 192
  · have e := hA5 (n - 160) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h6 : n < 224
  · have e := hA6 (n - 192) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h7 : n < 256
  · have e := hA7 (n - 224) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h8 : n < 288
  · have e := hA8 (n - 256) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h9 : n < 320
  · have e := hA9 (n - 288) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h10 : n < 352
  · have e := hA10 (n - 320) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h11 : n < 384
  · have e := hA11 (n - 352) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h12 : n < 416
  · have e := hA12 (n - 384) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h13 : n < 448
  · have e := hA13 (n - 416) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h14 : n < 480
  · have e := hA14 (n - 448) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  by_cases h15 : n < 512
  · have e := hA15 (n - 480) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at e
  have e := hA16 (n - 512) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at e

theorem hV : cfg.vbound 36 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

theorem ae : a = fun n => if n = 0 then 1 else (cfg.A n : ℤ) := by
  funext n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rfl
  · rw [if_neg (by omega)]; exact ha n h

theorem hgfw1 : ∀ n < 36 + 2 * cfg.L, ((GalCert.csOf [1, -1, 2, -2, 2, -3, 3, -4, 4, -4, 3, -3, 2, -2, 2, -1, 1] 17).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  (GalCert.window_of_table hA (GalCert.csOf [1, -1, 2, -2, 2, -3, 3, -4, 4, -4, 3, -3, 2, -2, 2, -1, 1] 17) _ (0) (by decide +kernel) (by decide +kernel))

theorem hsmall1 : ∀ n < 17, GalCert.conv a [1, -1, 2, -2, 2, -3, 3, -4, 4, -4, 3, -3, 2, -2, 2, -1, 1] n = ([1, 2, 5, 7, 10, 12, 15, 14, 16, 14, 15, 12, 10, 7, 5, 2, 1] : List ℤ).getD n 0 := by
  rw [ae]
  decide +kernel

theorem hrec2 : ∀ k, (([(1, 17), (-1, 16), (2, 15), (-2, 14), (2, 13), (-3, 12), (3, 11), (-4, 10), (4, 9), (-4, 8), (3, 7), (-3, 6), (2, 5), (-2, 4), (2, 3), (-1, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide) (GalCert.window_of_table hA ([(1, 17), (-1, 16), (2, 15), (-2, 14), (2, 13), (-3, 12), (3, 11), (-4, 10), (4, 9), (-4, 8), (3, 7), (-3, 6), (2, 5), (-2, 4), (2, 3), (-1, 2), (1, 1)]) _ (0) (by decide +kernel) (by decide +kernel))

end P298792

open PowerSeries OMA.S_oeis_a298792 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298792.main := by
  refine ⟨?_, ?_⟩
  · have hD : ((1 - X)^2*(1 + X^2)*(1 - X + X^2 - X^3 + X^4)*(1 + X + X^2 + X^3 + X^4)^2 : PowerSeries ℤ) = GalCert.polyOf [1, -1, 2, -2, 2, -3, 3, -4, 4, -4, 3, -3, 2, -2, 2, -1, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (1 + 2*X + 5*X^2 + 7*X^3 + 10*X^4 + 12*X^5 + 15*X^6 + 14*X^7 + 16*X^8 + 14*X^9 + 15*X^10 + 12*X^11 + 10*X^12 + 7*X^13 + 5*X^14 + 2*X^15 + X^16 : PowerSeries ℤ) = GalCert.polyOf [1, 2, 5, 7, 10, 12, 15, 14, 16, 14, 15, 12, 10, 7, 5, 2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P298792.hc P298792.hV a P298792.ha _ _ 17 (by decide) (by decide) P298792.hgfw1 P298792.hsmall1
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 17 := ⟨n - 17, by omega⟩
    have h := P298792.hrec2 k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 17 - 1 = k + 16 by omega,
    show k + 17 - 2 = k + 15 by omega,
    show k + 17 - 3 = k + 14 by omega,
    show k + 17 - 4 = k + 13 by omega,
    show k + 17 - 5 = k + 12 by omega,
    show k + 17 - 6 = k + 11 by omega,
    show k + 17 - 7 = k + 10 by omega,
    show k + 17 - 8 = k + 9 by omega,
    show k + 17 - 9 = k + 8 by omega,
    show k + 17 - 10 = k + 7 by omega,
    show k + 17 - 11 = k + 6 by omega,
    show k + 17 - 12 = k + 5 by omega,
    show k + 17 - 13 = k + 4 by omega,
    show k + 17 - 14 = k + 3 by omega,
    show k + 17 - 15 = k + 2 by omega,
    show k + 17 - 16 = k + 1 by omega,
    P298792.ha (k + 17) (by omega),
    P298792.ha (k + 16) (by omega),
    P298792.ha (k + 15) (by omega),
    P298792.ha (k + 14) (by omega),
    P298792.ha (k + 13) (by omega),
    P298792.ha (k + 12) (by omega),
    P298792.ha (k + 11) (by omega),
    P298792.ha (k + 10) (by omega),
    P298792.ha (k + 9) (by omega),
    P298792.ha (k + 8) (by omega),
    P298792.ha (k + 7) (by omega),
    P298792.ha (k + 6) (by omega),
    P298792.ha (k + 5) (by omega),
    P298792.ha (k + 4) (by omega),
    P298792.ha (k + 3) (by omega),
    P298792.ha (k + 2) (by omega),
    P298792.ha (k + 1) (by omega)]
    linarith
