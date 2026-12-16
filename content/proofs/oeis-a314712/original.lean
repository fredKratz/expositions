import OMAStatements.S_oeis_a314712
import Mathlib

/-!
Proof of the conjectured recurrence and generating function for A314712.

Method: an explicit distance certificate. Every vertex outside the origin cell lies on one of the
rays through the vertices of the growth polygon or in one of the cones between them (split into a
finite corner, two boundary strips and an interior), and is written as base + k T + j U with a base
from a finite list. The certificate gives the distance of each code as v + L (k + j). A Boolean
checker, evaluated by the kernel, verifies that every neighbour of a coded vertex has a code of
value at most one more, that every coded vertex other than the base vertex has a neighbour of value
exactly one less, and that codes are injective. So the ball of radius n is the image of the codes
of value at most n, and the coordination sequence is a sum of explicit quasi-linear counts, which
satisfies both conjectures. The certificate data was produced by a script written with the help of
an AI agent (Claude Code).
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
def Region.dflt : Region m := ⟨0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0, []⟩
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

def val (r b k j : ℕ) : ℕ := (C.bas r b).v + C.L * (k + j)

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
  decide (C.L * (t.ka + t.ja) ≤ C.L * kk) && decide (C.L * (t.kb + t.jb) ≤ C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) ≤ B.v + C.L * (kk + jj) + 1)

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
  decide (C.L * (t.ka + t.ja) = C.L * kk) && decide (C.L * (t.kb + t.jb) = C.L * jj) &&
  decide (B'.v + C.L * (t.kc + t.jc) + 1 = B.v + C.L * (kk + jj))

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

def regPart (r : ℕ) : Bool :=
  okRegCoord (C.reg r) && (List.range (C.reg r).bases.length).all (fun b => C.okBase r b)

def certRow (r1 : ℕ) : Bool :=
  (List.range C.regs.length).all (fun r2 => decide (r1 = r2) || C.hasCert r1 r2)

def header : Bool :=
  decide (0 < C.L) &&
  decide (C.r0 < C.regs.length) && decide (C.b0 < (C.reg C.r0).bases.length) &&
  decide ((C.bas C.r0 C.b0).v = 0) && decide (C.dec C.r0 C.b0 0 0 = C.x0)

def check : Bool :=
  C.header && (List.range C.regs.length).all C.regPart && (List.range C.regs.length).all C.certRow

theorem check_of (h0 : C.header = true) (h1 : ∀ r < C.regs.length, C.regPart r = true)
    (h2 : ∀ r < C.regs.length, C.certRow r = true) : C.check = true := by
  unfold check
  simp only [h0, Bool.true_and, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  exact ⟨h1, h2⟩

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

theorem aff_le {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) ≤ L * kk)
    (h2 : L * (kb + jb) ≤ L * jj) (h3 : vB' + L * (kc + jc) ≤ vB + L * (kk + jj) + 1) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) ≤
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) =
      (vB' + L * (kc + jc)) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) + 1 =
      (vB + L * (kk + jj) + 1) + K1 * (L * kk) + J1 * (L * jj) := by ring
  rw [e1, e2]
  exact Nat.add_le_add (Nat.add_le_add h3 (Nat.mul_le_mul_left _ h1)) (Nat.mul_le_mul_left _ h2)

theorem aff_eq {vB vB' L ka kb kc ja jb jc kk jj K1 J1 : ℕ} (h1 : L * (ka + ja) = L * kk)
    (h2 : L * (kb + jb) = L * jj) (h3 : vB' + L * (kc + jc) + 1 = vB + L * (kk + jj)) :
    vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) := by
  have e1 : vB' + L * ((ka * K1 + kb * J1 + kc) + (ja * K1 + jb * J1 + jc)) + 1 =
      (vB' + L * (kc + jc) + 1) + K1 * (L * (ka + ja)) + J1 * (L * (kb + jb)) := by ring
  have e2 : vB + L * ((kk * K1 + kk) + (jj * J1 + jj)) =
      (vB + L * (kk + jj)) + K1 * (L * kk) + J1 * (L * jj) := by ring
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

theorem facts (hc : C.check = true) : Facts C := by
  unfold check header at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · intro r hr
    have := all_range h6 hr
    unfold regPart at this
    simp only [Bool.and_eq_true] at this
    exact this.1
  · intro r hr b hb
    have := all_range h6 hr
    unfold regPart at this
    simp only [Bool.and_eq_true] at this
    exact all_range this.2 hb
  · intro r1 h1' r2 h2' hne
    have := all_range (all_range h7 h1') h2'
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hne

section
variable {C}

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
  obtain ⟨hr, hb, -, -⟩ := hv
  obtain ⟨-, -, -, hz, -, -, -⟩ := okBase_parts (F.base r hr b hb)
  unfold val at h0
  have hv0 : (C.bas r b).v = 0 := by omega
  have hkj : C.L * (k + j) = 0 := by omega
  rcases Nat.mul_eq_zero.mp hkj with h | h
  · exact absurd h (Nat.pos_iff_ne_zero.mp F.Lpos)
  · have hk : k = 0 := by omega
    have hj : j = 0 := by omega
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

def pcard (C : Cfg m) (r b n : ℕ) : ℕ :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then 1 else 0)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then 1 else (n - (C.bas r b).v) / C.L + 1) else 0

def Aslow (C : Cfg m) (n : ℕ) : ℕ :=
  ((List.range C.regs.length).map (fun r =>
    ((List.range (C.reg r).bases.length).map (fun b => C.pcard r b n)).sum)).sum

def pcK (L K v n : ℕ) : ℕ :=
  if K = 0 then (if v = n then 1 else 0)
  else if v ≤ n ∧ L ∣ (n - v) then (if K = 1 then 1 else (n - v) / L + 1) else 0

/-- The coordination count, computed directly over the data lists. -/
def A (C : Cfg m) (n : ℕ) : ℕ :=
  (C.regs.map (fun R => (R.bases.map (fun B => pcK C.L R.kind B.v n)).sum)).sum

theorem map_range_getD {α β : Type} (l : List α) (d : α) (f : α → β) :
    (List.range l.length).map (fun i => f (l.getD i d)) = l.map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getElem?_eq_getElem h1]

theorem A_eq (C : Cfg m) (n : ℕ) : C.A n = C.Aslow n := by
  unfold A Aslow
  rw [← map_range_getD C.regs Region.dflt]
  congr 1
  apply List.map_congr_left
  intro r _
  beta_reduce
  rw [← map_range_getD (C.regs.getD r Region.dflt).bases Base.dflt]
  rfl

theorem emb_inj (r b : ℕ) : Function.Injective (fun p : ℕ × ℕ => (r, b, p.1, p.2)) := by
  intro p q h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.2.2.1 h.2.2.2

def piece (C : Cfg m) (r b n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  if (C.reg r).kind = 0 then (if (C.bas r b).v = n then {(r, b, 0, 0)} else ∅)
  else if (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v) then
    (if (C.reg r).kind = 1 then {(r, b, (n - (C.bas r b).v) / C.L, 0)}
     else (Finset.HasAntidiagonal.antidiagonal ((n - (C.bas r b).v) / C.L) : Finset (ℕ × ℕ)).map ⟨_, emb_inj r b⟩)
  else ∅

def Sph (C : Cfg m) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.range C.regs.length).biUnion fun r =>
    (Finset.range (C.reg r).bases.length).biUnion fun b => C.piece r b n

variable {C : Cfg m}

theorem val_iff {v L s n : ℕ} (hL : 0 < L) :
    v + L * s = n ↔ v ≤ n ∧ L ∣ (n - v) ∧ s = (n - v) / L := by
  constructor
  · rintro rfl
    refine ⟨by omega, ⟨s, by omega⟩, ?_⟩
    rw [show v + L * s - v = L * s by omega, Nat.mul_div_cancel_left _ hL]
  · rintro ⟨h1, h2, rfl⟩
    rw [Nat.mul_div_cancel' h2]; omega

theorem mem_piece (hL : 0 < C.L) {r b n r' b' k j : ℕ} :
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
    by_cases h1 : (C.bas r b).v ≤ n ∧ C.L ∣ (n - (C.bas r b).v)
    · simp only [h1, and_self, if_true]
      by_cases h2 : (C.reg r).kind = 1
      · simp only [h2, if_true, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inr rfl, ?_⟩
          rw [add_zero]
          exact (val_iff hL).mpr ⟨h1.1, h1.2, rfl⟩
        · rintro ⟨rfl, rfl, hk, hj, hv⟩
          have hj' : j = 0 := by omega
          subst hj'
          rw [add_zero] at hv
          exact ⟨rfl, rfl, ((val_iff hL).mp hv).2.2, rfl⟩
      · simp only [h2, if_false]
        rw [Finset.mem_map]
        constructor
        · rintro ⟨⟨p1, p2⟩, hp, he⟩
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          simp only [Function.Embedding.coeFn_mk, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl, rfl⟩ := he
          refine ⟨rfl, rfl, Or.inl (by omega), Or.inl (by omega), ?_⟩
          exact (val_iff hL).mpr ⟨h1.1, h1.2, hp⟩
        · rintro ⟨rfl, rfl, -, -, hv⟩
          exact ⟨(k, j), Finset.HasAntidiagonal.mem_antidiagonal.mpr ((val_iff hL).mp hv).2.2, rfl⟩
    · simp only [h1, if_false, Finset.notMem_empty, false_iff]
      rintro ⟨rfl, rfl, -, -, hv⟩
      have := (val_iff hL).mp hv
      exact h1 ⟨this.1, this.2.1⟩

theorem mem_Sph (hL : 0 < C.L) {n r b k j : ℕ} :
    (r, b, k, j) ∈ C.Sph n ↔ C.Valid r b k j ∧ C.val r b k j = n := by
  unfold Sph Valid
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨r', hr', b', hb', h⟩
    obtain ⟨rfl, rfl, hk, hj, hv⟩ := (mem_piece hL).mp h
    exact ⟨⟨hr', hb', hk, hj⟩, hv⟩
  · rintro ⟨⟨hr, hb, hk, hj⟩, hv⟩
    exact ⟨r, hr, b, hb, (mem_piece hL).mpr ⟨rfl, rfl, hk, hj, hv⟩⟩

theorem piece_fst (hL : 0 < C.L) {r b n : ℕ} {c : ℕ × ℕ × ℕ × ℕ} (h : c ∈ C.piece r b n) :
    c.1 = r ∧ c.2.1 = b := by
  obtain ⟨r', b', k, j⟩ := c
  have := (mem_piece hL).mp h
  exact ⟨this.1, this.2.1⟩

theorem card_piece (r b n : ℕ) : (C.piece r b n).card = C.pcard r b n := by
  unfold piece pcard
  split_ifs <;> simp

theorem lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

theorem card_Sph (hL : 0 < C.L) (n : ℕ) : (C.Sph n).card = C.Aslow n := by
  unfold Sph Aslow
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
      exact hne ((piece_fst hL h1).2.symm.trans (piece_fst hL h2).2)
  · intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_biUnion] at h1 h2
    obtain ⟨b1, -, h1⟩ := h1
    obtain ⟨b2, -, h2⟩ := h2
    exact hne ((piece_fst hL h1).1.symm.trans (piece_fst hL h2).1)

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
    refine ⟨(r, b, k, j), (mem_Sph F.Lpos).mpr ⟨hv, ?_⟩, rfl⟩
    by_contra hne
    exact hn ⟨r, b, k, j, hv, by omega, rfl⟩
  · rintro ⟨⟨r, b, k, j⟩, hc', rfl⟩
    obtain ⟨hv, hval⟩ := (mem_Sph F.Lpos).mp hc'
    refine ⟨⟨r, b, k, j, hv, hval.le, rfl⟩, ?_⟩
    rintro ⟨r', b', k', j', hv', hle, hd⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv' hv hd
    omega

theorem card_step (hc : C.check = true) (n : ℕ) :
    ((ball C.adj C.x0 (n + 1)).card : ℤ) - (ball C.adj C.x0 n).card = C.A (n + 1) := by
  have F := facts C hc
  have h1 := Finset.card_sdiff_add_card_eq_card (ball_mono (C := C) n)
  have h2 : (ball C.adj C.x0 (n + 1) \ ball C.adj C.x0 n).card = C.A (n + 1) := by
    rw [A_eq, sphere_eq hc, Finset.card_image_of_injOn, card_Sph F.Lpos]
    rintro ⟨r, b, k, j⟩ h1 ⟨r', b', k', j'⟩ h2 hd
    obtain ⟨hv, -⟩ := (mem_Sph F.Lpos).mp h1
    obtain ⟨hv', -⟩ := (mem_Sph F.Lpos).mp h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := dec_inj hc hv hv' hd
    rfl
  omega

theorem pcard_rec (hL : 0 < C.L) {r b n : ℕ} (hv : (C.bas r b).v < n) :
    C.pcard r b (n + 2 * C.L) + C.pcard r b n = 2 * C.pcard r b (n + C.L) := by
  unfold pcard
  set v := (C.bas r b).v
  have e2 : n + 2 * C.L - v = (n - v) + C.L * 2 := by omega
  have e1 : n + C.L - v = (n - v) + C.L * 1 := by omega
  rw [e2, e1]
  have d2 : C.L ∣ (n - v) + C.L * 2 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 2 rfl))
  have d1 : C.L ∣ (n - v) + C.L * 1 ↔ C.L ∣ (n - v) :=
    (Nat.dvd_add_left (Dvd.intro 1 rfl))
  have q2 : ((n - v) + C.L * 2) / C.L = (n - v) / C.L + 2 := by
    rw [Nat.add_mul_div_left _ _ hL]
  have q1 : ((n - v) + C.L * 1) / C.L = (n - v) / C.L + 1 := by
    rw [Nat.add_mul_div_left _ _ hL]
  simp only [d2, d1, q2, q1]
  split_ifs <;> omega

theorem A_rec (hc : C.check = true) {V : ℕ}
    (hV : ∀ r < C.regs.length, ∀ b < (C.reg r).bases.length, (C.bas r b).v ≤ V) {n : ℕ}
    (hn : V < n) : C.A (n + 2 * C.L) + C.A n = 2 * C.A (n + C.L) := by
  have F := facts C hc
  rw [A_eq, A_eq, A_eq]
  unfold Aslow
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
  exact pcard_rec F.Lpos (lt_of_le_of_lt (hV r hr b hb) hn)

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

theorem conv_congr {a b : ℕ → ℤ} (l : List ℤ) (n : ℕ) (h : ∀ i ≤ n, a i = b i) :
    conv a l n = conv b l n := by
  induction l generalizing n with
  | nil => simp [conv]
  | cons c l ih =>
    cases n with
    | zero => simp [conv, h 0 le_rfl]
    | succ n =>
      simp only [conv]
      rw [h (n + 1) le_rfl, ih n (fun i hi => h i (by omega))]

namespace Cfg
variable {m : ℕ} [NeZero m] {C : Cfg m}

theorem win_tab (tab : List ℕ) (htab : ∀ n < tab.length, C.A n = tab.getD n 0)
    (cs : List (ℤ × ℕ)) (W : ℕ) (hcs : ∀ n < W, ∀ p ∈ cs, n + p.2 < tab.length)
    (hw : ∀ n < W, (cs.map fun p => p.1 * ((tab.getD (n + p.2) 0 : ℕ) : ℤ)).sum = 0) :
    ∀ n < W, (cs.map fun p => p.1 * (C.A (n + p.2) : ℤ)).sum = 0 := by
  intro n hn
  rw [← hw n hn]
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [htab _ (hcs n hn p hp)]

theorem small_tab (tab : List ℕ) (htab : ∀ n < tab.length, C.A n = tab.getD n 0)
    (a : ℕ → ℤ) (ha : ∀ n, 1 ≤ n → a n = C.A n) (h0 : a 0 = 1) (dl pl : List ℤ) (M : ℕ)
    (hM : M ≤ tab.length)
    (hw : ∀ n < M, conv (fun i => if i = 0 then 1 else ((tab.getD i 0 : ℕ) : ℤ)) dl n = pl.getD n 0) :
    ∀ n < M, conv a dl n = pl.getD n 0 := by
  intro n hn
  rw [← hw n hn]
  apply conv_congr
  intro i hi
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h; simp [h0]
  · rw [if_neg (by omega), ha i h, htab i (by omega)]

end Cfg
end GalCert


namespace P314712
open OMA.S_oeis_a314712

set_option maxRecDepth 100000 in
def regsData : List (GalCert.Region 12) := [
  ⟨0, 0, 0, 0, 0, [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, 0, 0, 10, [[.f ⟨11, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨11, 1, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨5, 0, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨11, 1, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, 0, 1, 9, [[.f ⟨11, 1, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.f ⟨5, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨5, 1, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 3 1]⟩,
    ⟨0, 0, 2, 1, [[.f ⟨11, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.f ⟨21, 12, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨5, 2, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 4 2]⟩,
    ⟨0, 0, 3, 8, [[.f ⟨11, 3, 0, 0, 0, 0, 0, 0, 0⟩], [.s 1 0], [.s 5 0], [.f ⟨5, 3, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 5 1]⟩,
    ⟨0, 0, 4, 0, [[.f ⟨11, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨11, 7, 0, 0, 0, 0, 0, 0, 0⟩], [.s 2 0], [.s 7 0], [.f ⟨5, 4, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩]⟩,
    ⟨0, 0, 5, 7, [[.f ⟨11, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 6 0], [.f ⟨5, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨5, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 6 2]⟩,
    ⟨0, 0, 6, 6, [[.f ⟨11, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨11, 6, 0, 0, 0, 0, 0, 0, 0⟩], [.s 5 0], [.s 8 0], [.f ⟨5, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 8 1]⟩,
    ⟨0, 0, 7, 1, [[.f ⟨11, 7, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.s 9 0], [.f ⟨5, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨5, 7, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 4 3]⟩,
    ⟨0, 0, 8, 5, [[.f ⟨11, 8, 0, 0, 0, 0, 0, 0, 0⟩], [.s 6 0], [.s 10 0], [.f ⟨5, 8, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 10 2]⟩,
    ⟨0, 0, 9, 2, [[.f ⟨11, 9, 0, 0, 0, 0, 0, 0, 0⟩], [.s 7 0], [.s 11 0], [.f ⟨5, 9, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 7 2]⟩,
    ⟨0, 0, 10, 4, [[.f ⟨11, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨11, 11, 0, 0, 0, 0, 0, 0, 0⟩], [.s 8 0], [.s 11 0], [.f ⟨5, 10, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨11, 11, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨0, 0, 11, 3, [[.f ⟨11, 11, 0, 0, 0, 0, 0, 0, 0⟩], [.s 9 0], [.s 10 0], [.f ⟨5, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨5, 11, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 9 2]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 1), (1, 1, -2)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, -1, 0, 22, [[.f ⟨27, 12, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨27, 13, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨14, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 0, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨27, 13, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, -1, 1, 21, [[.f ⟨27, 13, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.f ⟨13, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 1, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 3 1]⟩,
    ⟨-1, -1, 2, 11, [[.f ⟨27, 14, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.f ⟨11, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 2, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨11, 0, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, -1, 3, 20, [[.f ⟨27, 15, 0, 0, 0, 0, 0, 0, 0⟩], [.s 1 0], [.s 5 0], [.f ⟨13, 3, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 5 1]⟩,
    ⟨-1, -1, 4, 12, [[.f ⟨27, 16, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨27, 19, 0, 0, 0, 0, 0, 0, 0⟩], [.s 2 0], [.s 7 0], [.f ⟨13, 4, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 2 1]⟩,
    ⟨-1, -1, 5, 19, [[.f ⟨27, 17, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 6 0], [.f ⟨13, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 6 2]⟩,
    ⟨-1, -1, 6, 18, [[.f ⟨27, 17, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨27, 18, 0, 0, 0, 0, 0, 0, 0⟩], [.s 5 0], [.s 8 0], [.f ⟨13, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 8 1]⟩,
    ⟨-1, -1, 7, 13, [[.f ⟨27, 19, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.s 9 0], [.f ⟨13, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 7, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 4 3]⟩,
    ⟨-1, -1, 8, 17, [[.f ⟨27, 20, 0, 0, 0, 0, 0, 0, 0⟩], [.s 6 0], [.s 10 0], [.f ⟨13, 8, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 10 2]⟩,
    ⟨-1, -1, 9, 14, [[.f ⟨27, 21, 0, 0, 0, 0, 0, 0, 0⟩], [.s 7 0], [.s 11 0], [.f ⟨13, 9, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 7 2]⟩,
    ⟨-1, -1, 10, 16, [[.f ⟨27, 22, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨27, 23, 0, 0, 0, 0, 0, 0, 0⟩], [.s 8 0], [.s 11 0], [.f ⟨13, 10, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨27, 23, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-1, -1, 11, 15, [[.f ⟨27, 23, 0, 0, 0, 0, 0, 0, 0⟩], [.s 9 0], [.s 10 0], [.f ⟨13, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 11, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 9 2]⟩]⟩,
  ⟨1, -1, -1, 0, 0, [(1, -1, 0), (-1, 1, 0), (-1, -1, 4)], -1, -1, 4, 2, 0, 0, 0, 0,
   [⟨-2, -2, 0, 34, [[.f ⟨27, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨27, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 13, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨14, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨14, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨14, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨27, 13, 0, 0, 1, 0, 0, 0, 2⟩, .f ⟨27, 13, 1, 0, 2, 0, 0, 0, 2⟩]⟩,
    ⟨-2, -2, 1, 33, [[.f ⟨27, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 13, 1, 0, 2, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.f ⟨14, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨14, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨-2, -2, 2, 23, [[.f ⟨27, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 14, 1, 0, 2, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.f ⟨27, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨27, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨14, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨27, 12, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨27, 12, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-2, -2, 3, 32, [[.f ⟨27, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 15, 1, 0, 2, 0, 0, 0, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.f ⟨14, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨-2, -2, 4, 24, [[.f ⟨27, 16, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 16, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨27, 19, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 19, 1, 0, 2, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.f ⟨14, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 2 1, .s 2 1]⟩,
    ⟨-2, -2, 5, 31, [[.f ⟨27, 17, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 17, 1, 0, 2, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.f ⟨14, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨14, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 2, .s 6 2]⟩,
    ⟨-2, -2, 6, 30, [[.f ⟨27, 17, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 17, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨27, 18, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 18, 1, 0, 2, 0, 0, 0, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.f ⟨14, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 1, .s 8 1]⟩,
    ⟨-2, -2, 7, 25, [[.f ⟨27, 19, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 19, 1, 0, 2, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.f ⟨14, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨14, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 7, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 3, .s 4 3]⟩,
    ⟨-2, -2, 8, 29, [[.f ⟨27, 20, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 20, 1, 0, 2, 0, 0, 0, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.f ⟨14, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 10 2, .s 10 2]⟩,
    ⟨-2, -2, 9, 26, [[.f ⟨27, 21, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 21, 1, 0, 2, 0, 0, 0, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.f ⟨14, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 2, .s 7 2]⟩,
    ⟨-2, -2, 10, 28, [[.f ⟨27, 22, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 22, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨27, 23, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 23, 1, 0, 2, 0, 0, 0, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.f ⟨14, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨27, 23, 0, 0, 1, 0, 0, 0, 3⟩, .f ⟨27, 23, 1, 0, 2, 0, 0, 0, 3⟩]⟩,
    ⟨-2, -2, 11, 27, [[.f ⟨27, 23, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨27, 23, 1, 0, 2, 0, 0, 0, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.f ⟨14, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨14, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 9 2, .s 9 2]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 1), (-2, 1, -5)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨2, -1, 0, 22, [[.f ⟨13, 12, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 13, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨15, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨17, 0, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨13, 13, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨2, -1, 1, 21, [[.f ⟨13, 13, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.f ⟨17, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨17, 1, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 3 1]⟩,
    ⟨2, -1, 2, 11, [[.f ⟨13, 14, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.f ⟨6, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨17, 2, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨6, 0, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨2, -1, 3, 20, [[.f ⟨13, 15, 0, 0, 0, 0, 0, 0, 0⟩], [.s 1 0], [.s 5 0], [.f ⟨17, 3, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 5 1]⟩,
    ⟨2, -1, 4, 12, [[.f ⟨13, 16, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 19, 0, 0, 0, 0, 0, 0, 0⟩], [.s 2 0], [.s 7 0], [.f ⟨17, 4, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 2 1]⟩,
    ⟨2, -1, 5, 19, [[.f ⟨13, 17, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 6 0], [.f ⟨17, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨17, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 6 2]⟩,
    ⟨2, -1, 6, 18, [[.f ⟨13, 17, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 18, 0, 0, 0, 0, 0, 0, 0⟩], [.s 5 0], [.s 8 0], [.f ⟨17, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 8 1]⟩,
    ⟨2, -1, 7, 13, [[.f ⟨13, 19, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.s 9 0], [.f ⟨17, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨17, 7, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 4 3]⟩,
    ⟨2, -1, 8, 17, [[.f ⟨13, 20, 0, 0, 0, 0, 0, 0, 0⟩], [.s 6 0], [.s 10 0], [.f ⟨17, 8, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 10 2]⟩,
    ⟨2, -1, 9, 14, [[.f ⟨13, 21, 0, 0, 0, 0, 0, 0, 0⟩], [.s 7 0], [.s 11 0], [.f ⟨17, 9, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 7 2]⟩,
    ⟨2, -1, 10, 16, [[.f ⟨13, 22, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 23, 0, 0, 0, 0, 0, 0, 0⟩], [.s 8 0], [.s 11 0], [.f ⟨17, 10, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨13, 23, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, -1, 11, 15, [[.f ⟨13, 23, 0, 0, 0, 0, 0, 0, 0⟩], [.s 9 0], [.s 10 0], [.f ⟨17, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨17, 11, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 9 2]⟩]⟩,
  ⟨1, 2, -1, 0, 0, [(1, 2, 0), (-1, -2, 0), (2, -1, 10)], 2, -1, 10, 5, 0, 0, 0, 0,
   [⟨4, -2, 0, 34, [[.f ⟨15, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨15, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨15, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨15, 2, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨17, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 0, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨15, 13, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨15, 13, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨4, -2, 1, 33, [[.f ⟨15, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.f ⟨17, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨17, 1, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 1, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 3 1, .s 3 1]⟩,
    ⟨4, -2, 2, 23, [[.f ⟨15, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.f ⟨17, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨17, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 2, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨17, 12, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨17, 12, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨4, -2, 3, 32, [[.f ⟨15, 15, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 15, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.f ⟨17, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 3, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 5 1, .s 5 1]⟩,
    ⟨4, -2, 4, 24, [[.f ⟨15, 16, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 16, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨15, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.f ⟨17, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 4, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 2 1, .s 2 1]⟩,
    ⟨4, -2, 5, 31, [[.f ⟨15, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.f ⟨17, 5, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 5, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨17, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 6, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 6 2, .s 6 2]⟩,
    ⟨4, -2, 6, 30, [[.f ⟨15, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨15, 18, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 18, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.f ⟨17, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 6, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 8 1, .s 8 1]⟩,
    ⟨4, -2, 7, 25, [[.f ⟨15, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.f ⟨17, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 4, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨17, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 7, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 4 3, .s 4 3]⟩,
    ⟨4, -2, 8, 29, [[.f ⟨15, 20, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 20, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.f ⟨17, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 8, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 10 2, .s 10 2]⟩,
    ⟨4, -2, 9, 26, [[.f ⟨15, 21, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.f ⟨17, 9, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 9, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 7 2, .s 7 2]⟩,
    ⟨4, -2, 10, 28, [[.f ⟨15, 22, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 22, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨15, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.f ⟨17, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 10, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨15, 23, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨15, 23, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨4, -2, 11, 27, [[.f ⟨15, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.f ⟨17, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 10, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨17, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 11, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 9 2, .s 9 2]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 1), (-1, 0, -1)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨1, 0, 0, 10, [[.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨13, 14, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨6, 0, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 1, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨1, 0, 1, 9, [[.f ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.f ⟨6, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨6, 1, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 3 1]⟩,
    ⟨1, 0, 2, 2, [[.f ⟨0, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.f ⟨7, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨6, 2, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 2, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 0, 3, 8, [[.f ⟨0, 3, 0, 0, 0, 0, 0, 0, 0⟩], [.s 1 0], [.s 5 0], [.f ⟨6, 3, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 5 1]⟩,
    ⟨1, 0, 4, 1, [[.f ⟨0, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨0, 7, 0, 0, 0, 0, 0, 0, 0⟩], [.s 2 0], [.s 7 0], [.f ⟨6, 4, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 4, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨1, 0, 5, 7, [[.f ⟨0, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 6 0], [.f ⟨6, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨6, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 6 2]⟩,
    ⟨1, 0, 6, 6, [[.f ⟨0, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨0, 6, 0, 0, 0, 0, 0, 0, 0⟩], [.s 5 0], [.s 8 0], [.f ⟨6, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 8 1]⟩,
    ⟨1, 0, 7, 2, [[.f ⟨0, 7, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.s 9 0], [.f ⟨6, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨6, 7, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 7, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨1, 0, 8, 5, [[.f ⟨0, 8, 0, 0, 0, 0, 0, 0, 0⟩], [.s 6 0], [.s 10 0], [.f ⟨6, 8, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 10 2]⟩,
    ⟨1, 0, 9, 3, [[.f ⟨0, 9, 0, 0, 0, 0, 0, 0, 0⟩], [.s 7 0], [.s 11 0], [.f ⟨6, 9, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 9, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 0, 10, 4, [[.f ⟨0, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨0, 11, 0, 0, 0, 0, 0, 0, 0⟩], [.s 8 0], [.s 11 0], [.f ⟨6, 10, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 11, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 0, 11, 4, [[.f ⟨0, 11, 0, 0, 0, 0, 0, 0, 0⟩], [.s 9 0], [.s 10 0], [.f ⟨6, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨6, 11, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 11, 0, 0, 0, 0, 0, 0, 4⟩]⟩]⟩,
  ⟨1, 12, 0, 0, 0, [(0, 1, 0), (0, -1, 0), (1, 0, 2)], 1, 0, 2, 12, 0, 0, 0, 0,
   [⟨2, 0, 0, 10, [[.f ⟨5, 0, 0, 0, 0, 0, 0, 0, 0⟩, .s 132 0], [.f ⟨5, 1, 0, 0, 0, 0, 0, 0, 0⟩, .s 133 0], [.f ⟨3, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 110, 0, 0, 0, 1, 0, 0, 0⟩], [.s 12 0, .s 12 0]], [.f ⟨5, 1, 0, 0, 0, 0, 0, 0, 2⟩, .s 132 3]⟩,
    ⟨2, 0, 1, 10, [[.f ⟨5, 1, 0, 0, 0, 0, 0, 0, 0⟩, .s 133 0], [.s 3 0, .s 3 0], [.s 12 0, .s 12 0], [.s 13 0, .s 13 0]], [.f ⟨5, 1, 0, 0, 0, 0, 0, 0, 3⟩, .s 133 3]⟩,
    ⟨2, 0, 2, 3, [[.f ⟨5, 2, 0, 0, 0, 0, 0, 0, 0⟩, .s 134 0], [.s 4 0, .s 4 0], [.f ⟨19, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 120, 1, 0, 0, 0, 0, 0, 0⟩], [.s 14 0, .s 14 0]], [.f ⟨5, 2, 0, 0, 0, 0, 0, 0, 3⟩, .s 134 3]⟩,
    ⟨2, 0, 3, 9, [[.f ⟨5, 3, 0, 0, 0, 0, 0, 0, 0⟩, .s 135 0], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.s 15 0, .s 15 0]], [.f ⟨5, 3, 0, 0, 0, 0, 0, 0, 3⟩, .s 135 3]⟩,
    ⟨2, 0, 4, 2, [[.f ⟨5, 4, 0, 0, 0, 0, 0, 0, 0⟩, .s 136 0], [.f ⟨5, 7, 0, 0, 0, 0, 0, 0, 0⟩, .s 139 0], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.s 16 0, .s 16 0]], [.f ⟨5, 4, 0, 0, 0, 0, 0, 0, 4⟩, .s 136 4]⟩,
    ⟨2, 0, 5, 8, [[.f ⟨5, 5, 0, 0, 0, 0, 0, 0, 0⟩, .s 137 0], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 18 0, .s 18 0]], [.f ⟨5, 5, 0, 0, 0, 0, 0, 0, 3⟩, .s 137 3]⟩,
    ⟨2, 0, 6, 7, [[.f ⟨5, 5, 0, 0, 0, 0, 0, 0, 0⟩, .s 137 0], [.f ⟨5, 6, 0, 0, 0, 0, 0, 0, 0⟩, .s 138 0], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.s 18 0, .s 18 0]], [.f ⟨5, 6, 0, 0, 0, 0, 0, 0, 4⟩, .s 138 4]⟩,
    ⟨2, 0, 7, 3, [[.f ⟨5, 7, 0, 0, 0, 0, 0, 0, 0⟩, .s 139 0], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.s 16 0, .s 16 0], [.s 19 0, .s 19 0]], [.f ⟨5, 7, 0, 0, 0, 0, 0, 0, 4⟩, .s 139 4]⟩,
    ⟨2, 0, 8, 6, [[.f ⟨5, 8, 0, 0, 0, 0, 0, 0, 0⟩, .s 140 0], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.s 20 0, .s 20 0]], [.f ⟨5, 8, 0, 0, 0, 0, 0, 0, 3⟩, .s 140 3]⟩,
    ⟨2, 0, 9, 4, [[.f ⟨5, 9, 0, 0, 0, 0, 0, 0, 0⟩, .s 141 0], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.s 21 0, .s 21 0]], [.f ⟨5, 9, 0, 0, 0, 0, 0, 0, 3⟩, .s 141 3]⟩,
    ⟨2, 0, 10, 5, [[.f ⟨5, 10, 0, 0, 0, 0, 0, 0, 0⟩, .s 142 0], [.f ⟨5, 11, 0, 0, 0, 0, 0, 0, 0⟩, .s 143 0], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.s 22 0, .s 22 0]], [.f ⟨5, 10, 0, 0, 0, 0, 0, 0, 4⟩, .s 142 4]⟩,
    ⟨2, 0, 11, 5, [[.f ⟨5, 11, 0, 0, 0, 0, 0, 0, 0⟩, .s 143 0], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.s 22 0, .s 22 0], [.s 23 0, .s 23 0]], [.f ⟨5, 11, 0, 0, 0, 0, 0, 0, 4⟩, .s 143 4]⟩,
    ⟨3, 0, 0, 11, [[.s 0 0, .s 0 0], [.s 1 0, .s 1 0], [.f ⟨17, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 122, 0, 0, 0, 1, 0, 0, 0⟩], [.s 24 0, .s 24 0]], [.s 0 3, .s 0 3]⟩,
    ⟨3, 0, 1, 11, [[.s 1 0, .s 1 0], [.s 15 0, .s 15 0], [.s 24 0, .s 24 0], [.s 25 0, .s 25 0]], [.s 1 3, .s 1 3]⟩,
    ⟨3, 0, 2, 4, [[.s 2 0, .s 2 0], [.s 16 0, .s 16 0], [.f ⟨19, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 132, 1, 0, 0, 0, 0, 0, 0⟩], [.s 26 0, .s 26 0]], [.s 2 3, .s 2 3]⟩,
    ⟨3, 0, 3, 10, [[.s 3 0, .s 3 0], [.s 13 0, .s 13 0], [.s 17 0, .s 17 0], [.s 27 0, .s 27 0]], [.s 3 3, .s 3 3]⟩,
    ⟨3, 0, 4, 3, [[.s 4 0, .s 4 0], [.s 7 0, .s 7 0], [.s 14 0, .s 14 0], [.s 19 0, .s 19 0], [.s 28 0, .s 28 0]], [.s 4 4, .s 4 4]⟩,
    ⟨3, 0, 5, 9, [[.s 5 0, .s 5 0], [.s 15 0, .s 15 0], [.s 18 0, .s 18 0], [.s 29 0, .s 29 0], [.s 30 0, .s 30 0]], [.s 5 3, .s 5 3]⟩,
    ⟨3, 0, 6, 8, [[.s 5 0, .s 5 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 20 0, .s 20 0], [.s 30 0, .s 30 0]], [.s 6 4, .s 6 4]⟩,
    ⟨3, 0, 7, 4, [[.s 7 0, .s 7 0], [.s 16 0, .s 16 0], [.s 21 0, .s 21 0], [.s 28 0, .s 28 0], [.s 31 0, .s 31 0]], [.s 7 4, .s 7 4]⟩,
    ⟨3, 0, 8, 7, [[.s 8 0, .s 8 0], [.s 18 0, .s 18 0], [.s 22 0, .s 22 0], [.s 32 0, .s 32 0]], [.s 8 3, .s 8 3]⟩,
    ⟨3, 0, 9, 5, [[.s 9 0, .s 9 0], [.s 19 0, .s 19 0], [.s 23 0, .s 23 0], [.s 33 0, .s 33 0]], [.s 9 3, .s 9 3]⟩,
    ⟨3, 0, 10, 6, [[.s 10 0, .s 10 0], [.s 11 0, .s 11 0], [.s 20 0, .s 20 0], [.s 23 0, .s 23 0], [.s 34 0, .s 34 0]], [.s 10 4, .s 10 4]⟩,
    ⟨3, 0, 11, 6, [[.s 11 0, .s 11 0], [.s 21 0, .s 21 0], [.s 22 0, .s 22 0], [.s 34 0, .s 34 0], [.s 35 0, .s 35 0]], [.s 11 4, .s 11 4]⟩,
    ⟨4, 0, 0, 12, [[.s 12 0, .s 12 0], [.s 13 0, .s 13 0], [.f ⟨17, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 134, 0, 0, 0, 1, 0, 0, 0⟩], [.s 36 0, .s 36 0]], [.s 12 3, .s 12 3]⟩,
    ⟨4, 0, 1, 12, [[.s 13 0, .s 13 0], [.s 27 0, .s 27 0], [.s 36 0, .s 36 0], [.s 37 0, .s 37 0]], [.s 13 3, .s 13 3]⟩,
    ⟨4, 0, 2, 5, [[.s 14 0, .s 14 0], [.s 28 0, .s 28 0], [.f ⟨20, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.s 38 0, .s 38 0]], [.s 14 3, .s 14 3]⟩,
    ⟨4, 0, 3, 11, [[.s 15 0, .s 15 0], [.s 25 0, .s 25 0], [.s 29 0, .s 29 0], [.s 39 0, .s 39 0]], [.s 15 3, .s 15 3]⟩,
    ⟨4, 0, 4, 4, [[.s 16 0, .s 16 0], [.s 19 0, .s 19 0], [.s 26 0, .s 26 0], [.s 31 0, .s 31 0], [.s 40 0, .s 40 0]], [.s 16 4, .s 16 4]⟩,
    ⟨4, 0, 5, 10, [[.s 17 0, .s 17 0], [.s 27 0, .s 27 0], [.s 30 0, .s 30 0], [.s 41 0, .s 41 0], [.s 42 0, .s 42 0]], [.s 17 3, .s 17 3]⟩,
    ⟨4, 0, 6, 9, [[.s 17 0, .s 17 0], [.s 18 0, .s 18 0], [.s 29 0, .s 29 0], [.s 32 0, .s 32 0], [.s 42 0, .s 42 0]], [.s 18 4, .s 18 4]⟩,
    ⟨4, 0, 7, 5, [[.s 19 0, .s 19 0], [.s 28 0, .s 28 0], [.s 33 0, .s 33 0], [.s 40 0, .s 40 0], [.s 43 0, .s 43 0]], [.s 19 4, .s 19 4]⟩,
    ⟨4, 0, 8, 8, [[.s 20 0, .s 20 0], [.s 30 0, .s 30 0], [.s 34 0, .s 34 0], [.s 44 0, .s 44 0]], [.s 20 3, .s 20 3]⟩,
    ⟨4, 0, 9, 6, [[.s 21 0, .s 21 0], [.s 31 0, .s 31 0], [.s 35 0, .s 35 0], [.s 45 0, .s 45 0]], [.s 21 3, .s 21 3]⟩,
    ⟨4, 0, 10, 7, [[.s 22 0, .s 22 0], [.s 23 0, .s 23 0], [.s 32 0, .s 32 0], [.s 35 0, .s 35 0], [.s 46 0, .s 46 0]], [.s 22 4, .s 22 4]⟩,
    ⟨4, 0, 11, 7, [[.s 23 0, .s 23 0], [.s 33 0, .s 33 0], [.s 34 0, .s 34 0], [.s 46 0, .s 46 0], [.s 47 0, .s 47 0]], [.s 23 4, .s 23 4]⟩,
    ⟨5, 0, 0, 13, [[.s 24 0, .s 24 0], [.s 25 0, .s 25 0], [.f ⟨18, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 2, 0, 0, 0, 1, 0, 1, 0⟩], [.s 48 0, .s 48 0]], [.s 24 3, .s 24 3]⟩,
    ⟨5, 0, 1, 13, [[.s 25 0, .s 25 0], [.s 39 0, .s 39 0], [.s 48 0, .s 48 0], [.s 49 0, .s 49 0]], [.s 25 3, .s 25 3]⟩,
    ⟨5, 0, 2, 6, [[.s 26 0, .s 26 0], [.s 40 0, .s 40 0], [.f ⟨20, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.s 50 0, .s 50 0]], [.s 26 3, .s 26 3]⟩,
    ⟨5, 0, 3, 12, [[.s 27 0, .s 27 0], [.s 37 0, .s 37 0], [.s 41 0, .s 41 0], [.s 51 0, .s 51 0]], [.s 27 3, .s 27 3]⟩,
    ⟨5, 0, 4, 5, [[.s 28 0, .s 28 0], [.s 31 0, .s 31 0], [.s 38 0, .s 38 0], [.s 43 0, .s 43 0], [.s 52 0, .s 52 0]], [.s 28 4, .s 28 4]⟩,
    ⟨5, 0, 5, 11, [[.s 29 0, .s 29 0], [.s 39 0, .s 39 0], [.s 42 0, .s 42 0], [.s 53 0, .s 53 0], [.s 54 0, .s 54 0]], [.s 29 3, .s 29 3]⟩,
    ⟨5, 0, 6, 10, [[.s 29 0, .s 29 0], [.s 30 0, .s 30 0], [.s 41 0, .s 41 0], [.s 44 0, .s 44 0], [.s 54 0, .s 54 0]], [.s 30 4, .s 30 4]⟩,
    ⟨5, 0, 7, 6, [[.s 31 0, .s 31 0], [.s 40 0, .s 40 0], [.s 45 0, .s 45 0], [.s 52 0, .s 52 0], [.s 55 0, .s 55 0]], [.s 31 4, .s 31 4]⟩,
    ⟨5, 0, 8, 9, [[.s 32 0, .s 32 0], [.s 42 0, .s 42 0], [.s 46 0, .s 46 0], [.s 56 0, .s 56 0]], [.s 32 3, .s 32 3]⟩,
    ⟨5, 0, 9, 7, [[.s 33 0, .s 33 0], [.s 43 0, .s 43 0], [.s 47 0, .s 47 0], [.s 57 0, .s 57 0]], [.s 33 3, .s 33 3]⟩,
    ⟨5, 0, 10, 8, [[.s 34 0, .s 34 0], [.s 35 0, .s 35 0], [.s 44 0, .s 44 0], [.s 47 0, .s 47 0], [.s 58 0, .s 58 0]], [.s 34 4, .s 34 4]⟩,
    ⟨5, 0, 11, 8, [[.s 35 0, .s 35 0], [.s 45 0, .s 45 0], [.s 46 0, .s 46 0], [.s 58 0, .s 58 0], [.s 59 0, .s 59 0]], [.s 35 4, .s 35 4]⟩,
    ⟨6, 0, 0, 14, [[.s 36 0, .s 36 0], [.s 37 0, .s 37 0], [.f ⟨18, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 14, 0, 0, 0, 1, 0, 1, 0⟩], [.s 60 0, .s 60 0]], [.s 36 3, .s 36 3]⟩,
    ⟨6, 0, 1, 14, [[.s 37 0, .s 37 0], [.s 51 0, .s 51 0], [.s 60 0, .s 60 0], [.s 61 0, .s 61 0]], [.s 37 3, .s 37 3]⟩,
    ⟨6, 0, 2, 7, [[.s 38 0, .s 38 0], [.s 52 0, .s 52 0], [.f ⟨20, 24, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 24, 1, 0, 1, 0, 0, 0, 0⟩], [.s 62 0, .s 62 0]], [.s 38 3, .s 38 3]⟩,
    ⟨6, 0, 3, 13, [[.s 39 0, .s 39 0], [.s 49 0, .s 49 0], [.s 53 0, .s 53 0], [.s 63 0, .s 63 0]], [.s 39 3, .s 39 3]⟩,
    ⟨6, 0, 4, 6, [[.s 40 0, .s 40 0], [.s 43 0, .s 43 0], [.s 50 0, .s 50 0], [.s 55 0, .s 55 0], [.s 64 0, .s 64 0]], [.s 40 4, .s 40 4]⟩,
    ⟨6, 0, 5, 12, [[.s 41 0, .s 41 0], [.s 51 0, .s 51 0], [.s 54 0, .s 54 0], [.s 65 0, .s 65 0], [.s 66 0, .s 66 0]], [.s 41 3, .s 41 3]⟩,
    ⟨6, 0, 6, 11, [[.s 41 0, .s 41 0], [.s 42 0, .s 42 0], [.s 53 0, .s 53 0], [.s 56 0, .s 56 0], [.s 66 0, .s 66 0]], [.s 42 4, .s 42 4]⟩,
    ⟨6, 0, 7, 7, [[.s 43 0, .s 43 0], [.s 52 0, .s 52 0], [.s 57 0, .s 57 0], [.s 64 0, .s 64 0], [.s 67 0, .s 67 0]], [.s 43 4, .s 43 4]⟩,
    ⟨6, 0, 8, 10, [[.s 44 0, .s 44 0], [.s 54 0, .s 54 0], [.s 58 0, .s 58 0], [.s 68 0, .s 68 0]], [.s 44 3, .s 44 3]⟩,
    ⟨6, 0, 9, 8, [[.s 45 0, .s 45 0], [.s 55 0, .s 55 0], [.s 59 0, .s 59 0], [.s 69 0, .s 69 0]], [.s 45 3, .s 45 3]⟩,
    ⟨6, 0, 10, 9, [[.s 46 0, .s 46 0], [.s 47 0, .s 47 0], [.s 56 0, .s 56 0], [.s 59 0, .s 59 0], [.s 70 0, .s 70 0]], [.s 46 4, .s 46 4]⟩,
    ⟨6, 0, 11, 9, [[.s 47 0, .s 47 0], [.s 57 0, .s 57 0], [.s 58 0, .s 58 0], [.s 70 0, .s 70 0], [.s 71 0, .s 71 0]], [.s 47 4, .s 47 4]⟩,
    ⟨7, 0, 0, 15, [[.s 48 0, .s 48 0], [.s 49 0, .s 49 0], [.f ⟨18, 26, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 26, 0, 0, 0, 1, 0, 1, 0⟩], [.s 72 0, .s 72 0]], [.s 48 3, .s 48 3]⟩,
    ⟨7, 0, 1, 15, [[.s 49 0, .s 49 0], [.s 63 0, .s 63 0], [.s 72 0, .s 72 0], [.s 73 0, .s 73 0]], [.s 49 3, .s 49 3]⟩,
    ⟨7, 0, 2, 8, [[.s 50 0, .s 50 0], [.s 64 0, .s 64 0], [.f ⟨20, 36, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 36, 1, 0, 1, 0, 0, 0, 0⟩], [.s 74 0, .s 74 0]], [.s 50 3, .s 50 3]⟩,
    ⟨7, 0, 3, 14, [[.s 51 0, .s 51 0], [.s 61 0, .s 61 0], [.s 65 0, .s 65 0], [.s 75 0, .s 75 0]], [.s 51 3, .s 51 3]⟩,
    ⟨7, 0, 4, 7, [[.s 52 0, .s 52 0], [.s 55 0, .s 55 0], [.s 62 0, .s 62 0], [.s 67 0, .s 67 0], [.s 76 0, .s 76 0]], [.s 52 4, .s 52 4]⟩,
    ⟨7, 0, 5, 13, [[.s 53 0, .s 53 0], [.s 63 0, .s 63 0], [.s 66 0, .s 66 0], [.s 77 0, .s 77 0], [.s 78 0, .s 78 0]], [.s 53 3, .s 53 3]⟩,
    ⟨7, 0, 6, 12, [[.s 53 0, .s 53 0], [.s 54 0, .s 54 0], [.s 65 0, .s 65 0], [.s 68 0, .s 68 0], [.s 78 0, .s 78 0]], [.s 54 4, .s 54 4]⟩,
    ⟨7, 0, 7, 8, [[.s 55 0, .s 55 0], [.s 64 0, .s 64 0], [.s 69 0, .s 69 0], [.s 76 0, .s 76 0], [.s 79 0, .s 79 0]], [.s 55 4, .s 55 4]⟩,
    ⟨7, 0, 8, 11, [[.s 56 0, .s 56 0], [.s 66 0, .s 66 0], [.s 70 0, .s 70 0], [.s 80 0, .s 80 0]], [.s 56 3, .s 56 3]⟩,
    ⟨7, 0, 9, 9, [[.s 57 0, .s 57 0], [.s 67 0, .s 67 0], [.s 71 0, .s 71 0], [.s 81 0, .s 81 0]], [.s 57 3, .s 57 3]⟩,
    ⟨7, 0, 10, 10, [[.s 58 0, .s 58 0], [.s 59 0, .s 59 0], [.s 68 0, .s 68 0], [.s 71 0, .s 71 0], [.s 82 0, .s 82 0]], [.s 58 4, .s 58 4]⟩,
    ⟨7, 0, 11, 10, [[.s 59 0, .s 59 0], [.s 69 0, .s 69 0], [.s 70 0, .s 70 0], [.s 82 0, .s 82 0], [.s 83 0, .s 83 0]], [.s 59 4, .s 59 4]⟩,
    ⟨8, 0, 0, 16, [[.s 60 0, .s 60 0], [.s 61 0, .s 61 0], [.f ⟨18, 38, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 38, 0, 0, 0, 1, 0, 1, 0⟩], [.s 84 0, .s 84 0]], [.s 60 3, .s 60 3]⟩,
    ⟨8, 0, 1, 16, [[.s 61 0, .s 61 0], [.s 75 0, .s 75 0], [.s 84 0, .s 84 0], [.s 85 0, .s 85 0]], [.s 61 3, .s 61 3]⟩,
    ⟨8, 0, 2, 9, [[.s 62 0, .s 62 0], [.s 76 0, .s 76 0], [.f ⟨20, 48, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 48, 1, 0, 1, 0, 0, 0, 0⟩], [.s 86 0, .s 86 0]], [.s 62 3, .s 62 3]⟩,
    ⟨8, 0, 3, 15, [[.s 63 0, .s 63 0], [.s 73 0, .s 73 0], [.s 77 0, .s 77 0], [.s 87 0, .s 87 0]], [.s 63 3, .s 63 3]⟩,
    ⟨8, 0, 4, 8, [[.s 64 0, .s 64 0], [.s 67 0, .s 67 0], [.s 74 0, .s 74 0], [.s 79 0, .s 79 0], [.s 88 0, .s 88 0]], [.s 64 4, .s 64 4]⟩,
    ⟨8, 0, 5, 14, [[.s 65 0, .s 65 0], [.s 75 0, .s 75 0], [.s 78 0, .s 78 0], [.s 89 0, .s 89 0], [.s 90 0, .s 90 0]], [.s 65 3, .s 65 3]⟩,
    ⟨8, 0, 6, 13, [[.s 65 0, .s 65 0], [.s 66 0, .s 66 0], [.s 77 0, .s 77 0], [.s 80 0, .s 80 0], [.s 90 0, .s 90 0]], [.s 66 4, .s 66 4]⟩,
    ⟨8, 0, 7, 9, [[.s 67 0, .s 67 0], [.s 76 0, .s 76 0], [.s 81 0, .s 81 0], [.s 88 0, .s 88 0], [.s 91 0, .s 91 0]], [.s 67 4, .s 67 4]⟩,
    ⟨8, 0, 8, 12, [[.s 68 0, .s 68 0], [.s 78 0, .s 78 0], [.s 82 0, .s 82 0], [.s 92 0, .s 92 0]], [.s 68 3, .s 68 3]⟩,
    ⟨8, 0, 9, 10, [[.s 69 0, .s 69 0], [.s 79 0, .s 79 0], [.s 83 0, .s 83 0], [.s 93 0, .s 93 0]], [.s 69 3, .s 69 3]⟩,
    ⟨8, 0, 10, 11, [[.s 70 0, .s 70 0], [.s 71 0, .s 71 0], [.s 80 0, .s 80 0], [.s 83 0, .s 83 0], [.s 94 0, .s 94 0]], [.s 70 4, .s 70 4]⟩,
    ⟨8, 0, 11, 11, [[.s 71 0, .s 71 0], [.s 81 0, .s 81 0], [.s 82 0, .s 82 0], [.s 94 0, .s 94 0], [.s 95 0, .s 95 0]], [.s 71 4, .s 71 4]⟩,
    ⟨9, 0, 0, 17, [[.s 72 0, .s 72 0], [.s 73 0, .s 73 0], [.f ⟨18, 50, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 50, 0, 0, 0, 1, 0, 1, 0⟩], [.s 96 0, .s 96 0]], [.s 72 3, .s 72 3]⟩,
    ⟨9, 0, 1, 17, [[.s 73 0, .s 73 0], [.s 87 0, .s 87 0], [.s 96 0, .s 96 0], [.s 97 0, .s 97 0]], [.s 73 3, .s 73 3]⟩,
    ⟨9, 0, 2, 10, [[.s 74 0, .s 74 0], [.s 88 0, .s 88 0], [.f ⟨20, 60, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 60, 1, 0, 1, 0, 0, 0, 0⟩], [.s 98 0, .s 98 0]], [.s 74 3, .s 74 3]⟩,
    ⟨9, 0, 3, 16, [[.s 75 0, .s 75 0], [.s 85 0, .s 85 0], [.s 89 0, .s 89 0], [.s 99 0, .s 99 0]], [.s 75 3, .s 75 3]⟩,
    ⟨9, 0, 4, 9, [[.s 76 0, .s 76 0], [.s 79 0, .s 79 0], [.s 86 0, .s 86 0], [.s 91 0, .s 91 0], [.s 100 0, .s 100 0]], [.s 76 4, .s 76 4]⟩,
    ⟨9, 0, 5, 15, [[.s 77 0, .s 77 0], [.s 87 0, .s 87 0], [.s 90 0, .s 90 0], [.s 101 0, .s 101 0], [.s 102 0, .s 102 0]], [.s 77 3, .s 77 3]⟩,
    ⟨9, 0, 6, 14, [[.s 77 0, .s 77 0], [.s 78 0, .s 78 0], [.s 89 0, .s 89 0], [.s 92 0, .s 92 0], [.s 102 0, .s 102 0]], [.s 78 4, .s 78 4]⟩,
    ⟨9, 0, 7, 10, [[.s 79 0, .s 79 0], [.s 88 0, .s 88 0], [.s 93 0, .s 93 0], [.s 100 0, .s 100 0], [.s 103 0, .s 103 0]], [.s 79 4, .s 79 4]⟩,
    ⟨9, 0, 8, 13, [[.s 80 0, .s 80 0], [.s 90 0, .s 90 0], [.s 94 0, .s 94 0], [.s 104 0, .s 104 0]], [.s 80 3, .s 80 3]⟩,
    ⟨9, 0, 9, 11, [[.s 81 0, .s 81 0], [.s 91 0, .s 91 0], [.s 95 0, .s 95 0], [.s 105 0, .s 105 0]], [.s 81 3, .s 81 3]⟩,
    ⟨9, 0, 10, 12, [[.s 82 0, .s 82 0], [.s 83 0, .s 83 0], [.s 92 0, .s 92 0], [.s 95 0, .s 95 0], [.s 106 0, .s 106 0]], [.s 82 4, .s 82 4]⟩,
    ⟨9, 0, 11, 12, [[.s 83 0, .s 83 0], [.s 93 0, .s 93 0], [.s 94 0, .s 94 0], [.s 106 0, .s 106 0], [.s 107 0, .s 107 0]], [.s 83 4, .s 83 4]⟩,
    ⟨10, 0, 0, 18, [[.s 84 0, .s 84 0], [.s 85 0, .s 85 0], [.f ⟨18, 62, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 62, 0, 0, 0, 1, 0, 1, 0⟩], [.s 108 0, .s 108 0]], [.s 84 3, .s 84 3]⟩,
    ⟨10, 0, 1, 18, [[.s 85 0, .s 85 0], [.s 99 0, .s 99 0], [.s 108 0, .s 108 0], [.s 109 0, .s 109 0]], [.s 85 3, .s 85 3]⟩,
    ⟨10, 0, 2, 11, [[.s 86 0, .s 86 0], [.s 100 0, .s 100 0], [.f ⟨20, 72, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 72, 1, 0, 1, 0, 0, 0, 0⟩], [.s 110 0, .s 110 0]], [.s 86 3, .s 86 3]⟩,
    ⟨10, 0, 3, 17, [[.s 87 0, .s 87 0], [.s 97 0, .s 97 0], [.s 101 0, .s 101 0], [.s 111 0, .s 111 0]], [.s 87 3, .s 87 3]⟩,
    ⟨10, 0, 4, 10, [[.s 88 0, .s 88 0], [.s 91 0, .s 91 0], [.s 98 0, .s 98 0], [.s 103 0, .s 103 0], [.s 112 0, .s 112 0]], [.s 88 4, .s 88 4]⟩,
    ⟨10, 0, 5, 16, [[.s 89 0, .s 89 0], [.s 99 0, .s 99 0], [.s 102 0, .s 102 0], [.s 113 0, .s 113 0], [.s 114 0, .s 114 0]], [.s 89 3, .s 89 3]⟩,
    ⟨10, 0, 6, 15, [[.s 89 0, .s 89 0], [.s 90 0, .s 90 0], [.s 101 0, .s 101 0], [.s 104 0, .s 104 0], [.s 114 0, .s 114 0]], [.s 90 4, .s 90 4]⟩,
    ⟨10, 0, 7, 11, [[.s 91 0, .s 91 0], [.s 100 0, .s 100 0], [.s 105 0, .s 105 0], [.s 112 0, .s 112 0], [.s 115 0, .s 115 0]], [.s 91 4, .s 91 4]⟩,
    ⟨10, 0, 8, 14, [[.s 92 0, .s 92 0], [.s 102 0, .s 102 0], [.s 106 0, .s 106 0], [.s 116 0, .s 116 0]], [.s 92 3, .s 92 3]⟩,
    ⟨10, 0, 9, 12, [[.s 93 0, .s 93 0], [.s 103 0, .s 103 0], [.s 107 0, .s 107 0], [.s 117 0, .s 117 0]], [.s 93 3, .s 93 3]⟩,
    ⟨10, 0, 10, 13, [[.s 94 0, .s 94 0], [.s 95 0, .s 95 0], [.s 104 0, .s 104 0], [.s 107 0, .s 107 0], [.s 118 0, .s 118 0]], [.s 94 4, .s 94 4]⟩,
    ⟨10, 0, 11, 13, [[.s 95 0, .s 95 0], [.s 105 0, .s 105 0], [.s 106 0, .s 106 0], [.s 118 0, .s 118 0], [.s 119 0, .s 119 0]], [.s 95 4, .s 95 4]⟩,
    ⟨11, 0, 0, 19, [[.s 96 0, .s 96 0], [.s 97 0, .s 97 0], [.f ⟨18, 74, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 74, 0, 0, 0, 1, 0, 1, 0⟩], [.s 120 0, .s 120 0]], [.s 96 3, .s 96 3]⟩,
    ⟨11, 0, 1, 19, [[.s 97 0, .s 97 0], [.s 111 0, .s 111 0], [.s 120 0, .s 120 0], [.s 121 0, .s 121 0]], [.s 97 3, .s 97 3]⟩,
    ⟨11, 0, 2, 12, [[.s 98 0, .s 98 0], [.s 112 0, .s 112 0], [.f ⟨20, 84, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 84, 1, 0, 1, 0, 0, 0, 0⟩], [.s 122 0, .s 122 0]], [.s 98 3, .s 98 3]⟩,
    ⟨11, 0, 3, 18, [[.s 99 0, .s 99 0], [.s 109 0, .s 109 0], [.s 113 0, .s 113 0], [.s 123 0, .s 123 0]], [.s 99 3, .s 99 3]⟩,
    ⟨11, 0, 4, 11, [[.s 100 0, .s 100 0], [.s 103 0, .s 103 0], [.s 110 0, .s 110 0], [.s 115 0, .s 115 0], [.s 124 0, .s 124 0]], [.s 100 4, .s 100 4]⟩,
    ⟨11, 0, 5, 17, [[.s 101 0, .s 101 0], [.s 111 0, .s 111 0], [.s 114 0, .s 114 0], [.s 125 0, .s 125 0], [.s 126 0, .s 126 0]], [.s 101 3, .s 101 3]⟩,
    ⟨11, 0, 6, 16, [[.s 101 0, .s 101 0], [.s 102 0, .s 102 0], [.s 113 0, .s 113 0], [.s 116 0, .s 116 0], [.s 126 0, .s 126 0]], [.s 102 4, .s 102 4]⟩,
    ⟨11, 0, 7, 12, [[.s 103 0, .s 103 0], [.s 112 0, .s 112 0], [.s 117 0, .s 117 0], [.s 124 0, .s 124 0], [.s 127 0, .s 127 0]], [.s 103 4, .s 103 4]⟩,
    ⟨11, 0, 8, 15, [[.s 104 0, .s 104 0], [.s 114 0, .s 114 0], [.s 118 0, .s 118 0], [.s 128 0, .s 128 0]], [.s 104 3, .s 104 3]⟩,
    ⟨11, 0, 9, 13, [[.s 105 0, .s 105 0], [.s 115 0, .s 115 0], [.s 119 0, .s 119 0], [.s 129 0, .s 129 0]], [.s 105 3, .s 105 3]⟩,
    ⟨11, 0, 10, 14, [[.s 106 0, .s 106 0], [.s 107 0, .s 107 0], [.s 116 0, .s 116 0], [.s 119 0, .s 119 0], [.s 130 0, .s 130 0]], [.s 106 4, .s 106 4]⟩,
    ⟨11, 0, 11, 14, [[.s 107 0, .s 107 0], [.s 117 0, .s 117 0], [.s 118 0, .s 118 0], [.s 130 0, .s 130 0], [.s 131 0, .s 131 0]], [.s 107 4, .s 107 4]⟩,
    ⟨12, 0, 0, 20, [[.s 108 0, .s 108 0], [.s 109 0, .s 109 0], [.f ⟨18, 86, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 86, 0, 0, 0, 1, 0, 1, 0⟩], [.s 132 0, .s 132 0]], [.s 108 3, .s 108 3]⟩,
    ⟨12, 0, 1, 20, [[.s 109 0, .s 109 0], [.s 123 0, .s 123 0], [.s 132 0, .s 132 0], [.s 133 0, .s 133 0]], [.s 109 3, .s 109 3]⟩,
    ⟨12, 0, 2, 13, [[.s 110 0, .s 110 0], [.s 124 0, .s 124 0], [.f ⟨20, 96, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 96, 1, 0, 1, 0, 0, 0, 0⟩], [.s 134 0, .s 134 0]], [.s 110 3, .s 110 3]⟩,
    ⟨12, 0, 3, 19, [[.s 111 0, .s 111 0], [.s 121 0, .s 121 0], [.s 125 0, .s 125 0], [.s 135 0, .s 135 0]], [.s 111 3, .s 111 3]⟩,
    ⟨12, 0, 4, 12, [[.s 112 0, .s 112 0], [.s 115 0, .s 115 0], [.s 122 0, .s 122 0], [.s 127 0, .s 127 0], [.s 136 0, .s 136 0]], [.s 112 4, .s 112 4]⟩,
    ⟨12, 0, 5, 18, [[.s 113 0, .s 113 0], [.s 123 0, .s 123 0], [.s 126 0, .s 126 0], [.s 137 0, .s 137 0], [.s 138 0, .s 138 0]], [.s 113 3, .s 113 3]⟩,
    ⟨12, 0, 6, 17, [[.s 113 0, .s 113 0], [.s 114 0, .s 114 0], [.s 125 0, .s 125 0], [.s 128 0, .s 128 0], [.s 138 0, .s 138 0]], [.s 114 4, .s 114 4]⟩,
    ⟨12, 0, 7, 13, [[.s 115 0, .s 115 0], [.s 124 0, .s 124 0], [.s 129 0, .s 129 0], [.s 136 0, .s 136 0], [.s 139 0, .s 139 0]], [.s 115 4, .s 115 4]⟩,
    ⟨12, 0, 8, 16, [[.s 116 0, .s 116 0], [.s 126 0, .s 126 0], [.s 130 0, .s 130 0], [.s 140 0, .s 140 0]], [.s 116 3, .s 116 3]⟩,
    ⟨12, 0, 9, 14, [[.s 117 0, .s 117 0], [.s 127 0, .s 127 0], [.s 131 0, .s 131 0], [.s 141 0, .s 141 0]], [.s 117 3, .s 117 3]⟩,
    ⟨12, 0, 10, 15, [[.s 118 0, .s 118 0], [.s 119 0, .s 119 0], [.s 128 0, .s 128 0], [.s 131 0, .s 131 0], [.s 142 0, .s 142 0]], [.s 118 4, .s 118 4]⟩,
    ⟨12, 0, 11, 15, [[.s 119 0, .s 119 0], [.s 129 0, .s 129 0], [.s 130 0, .s 130 0], [.s 142 0, .s 142 0], [.s 143 0, .s 143 0]], [.s 119 4, .s 119 4]⟩,
    ⟨13, 0, 0, 21, [[.s 120 0, .s 120 0], [.s 121 0, .s 121 0], [.f ⟨18, 98, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 98, 0, 0, 0, 1, 0, 1, 0⟩], [.s 0 0, .s 0 0]], [.s 120 3, .s 120 3]⟩,
    ⟨13, 0, 1, 21, [[.s 121 0, .s 121 0], [.s 135 0, .s 135 0], [.s 0 0, .s 0 0], [.s 1 0, .s 1 0]], [.s 121 3, .s 121 3]⟩,
    ⟨13, 0, 2, 14, [[.s 122 0, .s 122 0], [.s 136 0, .s 136 0], [.f ⟨20, 108, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 108, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0]], [.s 122 3, .s 122 3]⟩,
    ⟨13, 0, 3, 20, [[.s 123 0, .s 123 0], [.s 133 0, .s 133 0], [.s 137 0, .s 137 0], [.s 3 0, .s 3 0]], [.s 123 3, .s 123 3]⟩,
    ⟨13, 0, 4, 13, [[.s 124 0, .s 124 0], [.s 127 0, .s 127 0], [.s 134 0, .s 134 0], [.s 139 0, .s 139 0], [.s 4 0, .s 4 0]], [.s 124 4, .s 124 4]⟩,
    ⟨13, 0, 5, 19, [[.s 125 0, .s 125 0], [.s 135 0, .s 135 0], [.s 138 0, .s 138 0], [.s 5 0, .s 5 0], [.s 6 0, .s 6 0]], [.s 125 3, .s 125 3]⟩,
    ⟨13, 0, 6, 18, [[.s 125 0, .s 125 0], [.s 126 0, .s 126 0], [.s 137 0, .s 137 0], [.s 140 0, .s 140 0], [.s 6 0, .s 6 0]], [.s 126 4, .s 126 4]⟩,
    ⟨13, 0, 7, 14, [[.s 127 0, .s 127 0], [.s 136 0, .s 136 0], [.s 141 0, .s 141 0], [.s 4 0, .s 4 0], [.s 7 0, .s 7 0]], [.s 127 4, .s 127 4]⟩,
    ⟨13, 0, 8, 17, [[.s 128 0, .s 128 0], [.s 138 0, .s 138 0], [.s 142 0, .s 142 0], [.s 8 0, .s 8 0]], [.s 128 3, .s 128 3]⟩,
    ⟨13, 0, 9, 15, [[.s 129 0, .s 129 0], [.s 139 0, .s 139 0], [.s 143 0, .s 143 0], [.s 9 0, .s 9 0]], [.s 129 3, .s 129 3]⟩,
    ⟨13, 0, 10, 16, [[.s 130 0, .s 130 0], [.s 131 0, .s 131 0], [.s 140 0, .s 140 0], [.s 143 0, .s 143 0], [.s 10 0, .s 10 0]], [.s 130 4, .s 130 4]⟩,
    ⟨13, 0, 11, 16, [[.s 131 0, .s 131 0], [.s 141 0, .s 141 0], [.s 142 0, .s 142 0], [.s 10 0, .s 10 0], [.s 11 0, .s 11 0]], [.s 131 4, .s 131 4]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 1), (-1, -1, -2)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨1, 1, 0, 3, [[.f ⟨21, 12, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨21, 13, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨5, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨19, 0, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 12, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 1, 5, [[.f ⟨21, 13, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.f ⟨19, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨19, 1, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 13, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 2, 13, [[.f ⟨21, 14, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.f ⟨22, 12, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨19, 2, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 4 2]⟩,
    ⟨1, 1, 3, 6, [[.f ⟨21, 15, 0, 0, 0, 0, 0, 0, 0⟩], [.s 1 0], [.s 5 0], [.f ⟨19, 3, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 15, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 4, 12, [[.f ⟨21, 16, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨21, 19, 0, 0, 0, 0, 0, 0, 0⟩], [.s 2 0], [.s 7 0], [.f ⟨19, 4, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 19, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 5, 7, [[.f ⟨21, 17, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 6 0], [.f ⟨19, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨19, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 17, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 6, 7, [[.f ⟨21, 17, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨21, 18, 0, 0, 0, 0, 0, 0, 0⟩], [.s 5 0], [.s 8 0], [.f ⟨19, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 17, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨1, 1, 7, 12, [[.f ⟨21, 19, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.s 9 0], [.f ⟨19, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨19, 7, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 19, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨1, 1, 8, 8, [[.f ⟨21, 20, 0, 0, 0, 0, 0, 0, 0⟩], [.s 6 0], [.s 10 0], [.f ⟨19, 8, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 20, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 9, 11, [[.f ⟨21, 21, 0, 0, 0, 0, 0, 0, 0⟩], [.s 7 0], [.s 11 0], [.f ⟨19, 9, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 21, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨1, 1, 10, 9, [[.f ⟨21, 22, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨21, 23, 0, 0, 0, 0, 0, 0, 0⟩], [.s 8 0], [.s 11 0], [.f ⟨19, 10, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 22, 0, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨1, 1, 11, 10, [[.f ⟨21, 23, 0, 0, 0, 0, 0, 0, 0⟩], [.s 9 0], [.s 10 0], [.f ⟨19, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨19, 11, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 23, 0, 0, 0, 0, 0, 0, 4⟩]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(-1, 1, 0), (1, -1, 0), (1, 1, 4)], 1, 1, 4, 2, 0, 0, 0, 0,
   [⟨2, 2, 0, 15, [[.f ⟨22, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨22, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨19, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨19, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨19, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 0, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 12, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨22, 12, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨2, 2, 1, 17, [[.f ⟨22, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.f ⟨19, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 0, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨19, 1, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 1, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 13, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨22, 13, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨2, 2, 2, 25, [[.f ⟨22, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.f ⟨22, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨22, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨19, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 2, 1, 0, 2, 0, 0, 0, 0⟩]], [.s 4 2, .s 4 2]⟩,
    ⟨2, 2, 3, 18, [[.f ⟨22, 15, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 15, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.f ⟨19, 3, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 3, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 15, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨22, 15, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨2, 2, 4, 24, [[.f ⟨22, 16, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 16, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨22, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.f ⟨19, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 4, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 19, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨22, 19, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨2, 2, 5, 19, [[.f ⟨22, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.f ⟨19, 5, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 5, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨19, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 6, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 17, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨22, 17, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨2, 2, 6, 19, [[.f ⟨22, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨22, 18, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 18, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.f ⟨19, 6, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 6, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 17, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨22, 17, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨2, 2, 7, 24, [[.f ⟨22, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.f ⟨19, 4, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 4, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨19, 7, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 7, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 19, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨22, 19, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨2, 2, 8, 20, [[.f ⟨22, 20, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 20, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.f ⟨19, 8, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 8, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 20, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨22, 20, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨2, 2, 9, 23, [[.f ⟨22, 21, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.f ⟨19, 9, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 9, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 21, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨22, 21, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨2, 2, 10, 21, [[.f ⟨22, 22, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 22, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨22, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.f ⟨19, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 10, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 22, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨22, 22, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨2, 2, 11, 22, [[.f ⟨22, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.f ⟨19, 10, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 10, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨19, 11, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨19, 11, 1, 0, 2, 0, 0, 0, 0⟩]], [.f ⟨22, 23, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨22, 23, 1, 0, 1, 0, 0, 0, 4⟩]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 1), (2, -1, -5)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-2, 1, 0, 4, [[.f ⟨25, 12, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨25, 13, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨12, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨21, 0, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨12, 2, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-2, 1, 1, 4, [[.f ⟨25, 13, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.f ⟨21, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨21, 1, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 0, 0, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-2, 1, 2, 13, [[.f ⟨25, 14, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.f ⟨23, 12, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨21, 2, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 4 2]⟩,
    ⟨-2, 1, 3, 5, [[.f ⟨25, 15, 0, 0, 0, 0, 0, 0, 0⟩], [.s 1 0], [.s 5 0], [.f ⟨21, 3, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 1 1]⟩,
    ⟨-2, 1, 4, 12, [[.f ⟨25, 16, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨25, 19, 0, 0, 0, 0, 0, 0, 0⟩], [.s 2 0], [.s 7 0], [.f ⟨21, 4, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 7 1]⟩,
    ⟨-2, 1, 5, 6, [[.f ⟨25, 17, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 6 0], [.f ⟨21, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨21, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 3 2]⟩,
    ⟨-2, 1, 6, 7, [[.f ⟨25, 17, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨25, 18, 0, 0, 0, 0, 0, 0, 0⟩], [.s 5 0], [.s 8 0], [.f ⟨21, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 5 2]⟩,
    ⟨-2, 1, 7, 11, [[.f ⟨25, 19, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.s 9 0], [.f ⟨21, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨21, 7, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 9 1]⟩,
    ⟨-2, 1, 8, 8, [[.f ⟨25, 20, 0, 0, 0, 0, 0, 0, 0⟩], [.s 6 0], [.s 10 0], [.f ⟨21, 8, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 6 3]⟩,
    ⟨-2, 1, 9, 10, [[.f ⟨25, 21, 0, 0, 0, 0, 0, 0, 0⟩], [.s 7 0], [.s 11 0], [.f ⟨21, 9, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 11 1]⟩,
    ⟨-2, 1, 10, 9, [[.f ⟨25, 22, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨25, 23, 0, 0, 0, 0, 0, 0, 0⟩], [.s 8 0], [.s 11 0], [.f ⟨21, 10, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 8 2]⟩,
    ⟨-2, 1, 11, 9, [[.f ⟨25, 23, 0, 0, 0, 0, 0, 0, 0⟩], [.s 9 0], [.s 10 0], [.f ⟨21, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨21, 11, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨21, 10, 0, 0, 0, 0, 0, 0, 1⟩]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(-1, -2, 0), (1, 2, 0), (-2, 1, 10)], -2, 1, 10, 5, 0, 0, 0, 0,
   [⟨-4, 2, 0, 16, [[.f ⟨25, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨25, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 13, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨25, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨23, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨25, 2, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨25, 2, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-4, 2, 1, 16, [[.f ⟨25, 13, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 13, 1, 0, 2, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.f ⟨23, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨23, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨23, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨23, 0, 1, 0, 1, 0, 0, 0, 1⟩]⟩,
    ⟨-4, 2, 2, 25, [[.f ⟨25, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 14, 1, 0, 2, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.f ⟨23, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨23, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨23, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 2, .s 4 2]⟩,
    ⟨-4, 2, 3, 17, [[.f ⟨25, 15, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 15, 1, 0, 2, 0, 0, 0, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.f ⟨23, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 1 1, .s 1 1]⟩,
    ⟨-4, 2, 4, 24, [[.f ⟨25, 16, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 16, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨25, 19, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 19, 1, 0, 2, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.f ⟨23, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 1, .s 7 1]⟩,
    ⟨-4, 2, 5, 18, [[.f ⟨25, 17, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 17, 1, 0, 2, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.f ⟨23, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨23, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 2, .s 3 2]⟩,
    ⟨-4, 2, 6, 19, [[.f ⟨25, 17, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 17, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨25, 18, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 18, 1, 0, 2, 0, 0, 0, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.f ⟨23, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 2, .s 5 2]⟩,
    ⟨-4, 2, 7, 23, [[.f ⟨25, 19, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 19, 1, 0, 2, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.f ⟨23, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨23, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 7, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 9 1, .s 9 1]⟩,
    ⟨-4, 2, 8, 20, [[.f ⟨25, 20, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 20, 1, 0, 2, 0, 0, 0, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.f ⟨23, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 3, .s 6 3]⟩,
    ⟨-4, 2, 9, 22, [[.f ⟨25, 21, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 21, 1, 0, 2, 0, 0, 0, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.f ⟨23, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 11 1, .s 11 1]⟩,
    ⟨-4, 2, 10, 21, [[.f ⟨25, 22, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 22, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨25, 23, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 23, 1, 0, 2, 0, 0, 0, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.f ⟨23, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 2, .s 8 2]⟩,
    ⟨-4, 2, 11, 21, [[.f ⟨25, 23, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 23, 1, 0, 2, 0, 0, 0, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.f ⟨23, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨23, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨23, 10, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨23, 10, 1, 0, 1, 0, 0, 0, 1⟩]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 1), (1, 0, -1)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, 0, 0, 10, [[.f ⟨12, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨12, 1, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨1, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨12, 1, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, 0, 1, 9, [[.f ⟨12, 1, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨0, 1, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 3 1]⟩,
    ⟨-1, 0, 2, 2, [[.f ⟨12, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.f ⟨21, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨0, 2, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 4 2]⟩,
    ⟨-1, 0, 3, 8, [[.f ⟨12, 3, 0, 0, 0, 0, 0, 0, 0⟩], [.s 1 0], [.s 5 0], [.f ⟨0, 3, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 5 1]⟩,
    ⟨-1, 0, 4, 1, [[.f ⟨12, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨12, 7, 0, 0, 0, 0, 0, 0, 0⟩], [.s 2 0], [.s 7 0], [.f ⟨0, 4, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 4, 0, 0, 0, 0, 0, 0, 0⟩]⟩,
    ⟨-1, 0, 5, 7, [[.f ⟨12, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 6 0], [.f ⟨0, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨0, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 6 2]⟩,
    ⟨-1, 0, 6, 6, [[.f ⟨12, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨12, 6, 0, 0, 0, 0, 0, 0, 0⟩], [.s 5 0], [.s 8 0], [.f ⟨0, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 8 1]⟩,
    ⟨-1, 0, 7, 1, [[.f ⟨12, 7, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.s 9 0], [.f ⟨0, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨0, 7, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 4, 0, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-1, 0, 8, 5, [[.f ⟨12, 8, 0, 0, 0, 0, 0, 0, 0⟩], [.s 6 0], [.s 10 0], [.f ⟨0, 8, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 10 2]⟩,
    ⟨-1, 0, 9, 2, [[.f ⟨12, 9, 0, 0, 0, 0, 0, 0, 0⟩], [.s 7 0], [.s 11 0], [.f ⟨0, 9, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 7 2]⟩,
    ⟨-1, 0, 10, 4, [[.f ⟨12, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨12, 11, 0, 0, 0, 0, 0, 0, 0⟩], [.s 8 0], [.s 11 0], [.f ⟨0, 10, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 11 2]⟩,
    ⟨-1, 0, 11, 3, [[.f ⟨12, 11, 0, 0, 0, 0, 0, 0, 0⟩], [.s 9 0], [.s 10 0], [.f ⟨0, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨0, 11, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 9 2]⟩]⟩,
  ⟨1, -12, 0, 0, 0, [(0, -1, 0), (0, 1, 0), (-1, 0, 2)], -1, 0, 2, 12, 0, 0, 0, 0,
   [⟨-2, 0, 0, 11, [[.s 12 0, .s 12 0], [.s 13 0, .s 13 0], [.f ⟨27, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 14, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨11, 0, 0, 0, 0, 0, 0, 0, 0⟩, .s 132 0]], [.s 13 2, .s 13 2]⟩,
    ⟨-2, 0, 1, 9, [[.s 13 0, .s 13 0], [.s 3 0, .s 3 0], [.f ⟨11, 0, 0, 0, 0, 0, 0, 0, 0⟩, .s 132 0], [.f ⟨11, 1, 0, 0, 0, 0, 0, 0, 0⟩, .s 133 0]], [.s 3 1, .s 3 1]⟩,
    ⟨-2, 0, 2, 3, [[.s 14 0, .s 14 0], [.s 4 0, .s 4 0], [.f ⟨9, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 24, 0, 0, 0, 1, 0, 0, 0⟩], [.f ⟨11, 2, 0, 0, 0, 0, 0, 0, 0⟩, .s 134 0]], [.s 4 2, .s 4 2]⟩,
    ⟨-2, 0, 3, 8, [[.s 15 0, .s 15 0], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.f ⟨11, 3, 0, 0, 0, 0, 0, 0, 0⟩, .s 135 0]], [.s 5 1, .s 5 1]⟩,
    ⟨-2, 0, 4, 2, [[.s 16 0, .s 16 0], [.s 19 0, .s 19 0], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.f ⟨11, 4, 0, 0, 0, 0, 0, 0, 0⟩, .s 136 0]], [.f ⟨11, 4, 0, 0, 0, 0, 0, 0, 0⟩, .s 136 0]⟩,
    ⟨-2, 0, 5, 7, [[.s 17 0, .s 17 0], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.f ⟨11, 5, 0, 0, 0, 0, 0, 0, 0⟩, .s 137 0], [.f ⟨11, 6, 0, 0, 0, 0, 0, 0, 0⟩, .s 138 0]], [.f ⟨11, 6, 0, 0, 0, 0, 0, 0, 0⟩, .s 137 0]⟩,
    ⟨-2, 0, 6, 7, [[.s 17 0, .s 17 0], [.s 18 0, .s 18 0], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.f ⟨11, 6, 0, 0, 0, 0, 0, 0, 0⟩, .s 138 0]], [.s 8 1, .s 8 1]⟩,
    ⟨-2, 0, 7, 2, [[.s 19 0, .s 19 0], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.f ⟨11, 4, 0, 0, 0, 0, 0, 0, 0⟩, .s 136 0], [.f ⟨11, 7, 0, 0, 0, 0, 0, 0, 0⟩, .s 139 0]], [.f ⟨11, 4, 0, 0, 0, 0, 0, 0, 1⟩, .s 136 1]⟩,
    ⟨-2, 0, 8, 6, [[.s 20 0, .s 20 0], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.f ⟨11, 8, 0, 0, 0, 0, 0, 0, 0⟩, .s 140 0]], [.s 10 2, .s 10 2]⟩,
    ⟨-2, 0, 9, 3, [[.s 21 0, .s 21 0], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.f ⟨11, 9, 0, 0, 0, 0, 0, 0, 0⟩, .s 141 0]], [.s 7 2, .s 7 2]⟩,
    ⟨-2, 0, 10, 5, [[.s 22 0, .s 22 0], [.s 23 0, .s 23 0], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.f ⟨11, 10, 0, 0, 0, 0, 0, 0, 0⟩, .s 142 0]], [.s 11 2, .s 11 2]⟩,
    ⟨-2, 0, 11, 4, [[.s 23 0, .s 23 0], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.f ⟨11, 10, 0, 0, 0, 0, 0, 0, 0⟩, .s 142 0], [.f ⟨11, 11, 0, 0, 0, 0, 0, 0, 0⟩, .s 143 0]], [.s 9 2, .s 9 2]⟩,
    ⟨-3, 0, 0, 12, [[.s 24 0, .s 24 0], [.s 25 0, .s 25 0], [.f ⟨27, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.s 0 0, .s 0 0]], [.s 25 2, .s 25 2]⟩,
    ⟨-3, 0, 1, 10, [[.s 25 0, .s 25 0], [.s 15 0, .s 15 0], [.s 0 0, .s 0 0], [.s 1 0, .s 1 0]], [.s 15 1, .s 15 1]⟩,
    ⟨-3, 0, 2, 4, [[.s 26 0, .s 26 0], [.s 16 0, .s 16 0], [.f ⟨25, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 12, 0, 0, 0, 1, 0, 0, 0⟩], [.s 2 0, .s 2 0]], [.s 16 2, .s 16 2]⟩,
    ⟨-3, 0, 3, 9, [[.s 27 0, .s 27 0], [.s 13 0, .s 13 0], [.s 17 0, .s 17 0], [.s 3 0, .s 3 0]], [.s 17 1, .s 17 1]⟩,
    ⟨-3, 0, 4, 3, [[.s 28 0, .s 28 0], [.s 31 0, .s 31 0], [.s 14 0, .s 14 0], [.s 19 0, .s 19 0], [.s 4 0, .s 4 0]], [.s 4 0, .s 4 0]⟩,
    ⟨-3, 0, 5, 8, [[.s 29 0, .s 29 0], [.s 15 0, .s 15 0], [.s 18 0, .s 18 0], [.s 5 0, .s 5 0], [.s 6 0, .s 6 0]], [.s 5 0, .s 5 0]⟩,
    ⟨-3, 0, 6, 8, [[.s 29 0, .s 29 0], [.s 30 0, .s 30 0], [.s 17 0, .s 17 0], [.s 20 0, .s 20 0], [.s 6 0, .s 6 0]], [.s 20 1, .s 20 1]⟩,
    ⟨-3, 0, 7, 3, [[.s 31 0, .s 31 0], [.s 16 0, .s 16 0], [.s 21 0, .s 21 0], [.s 4 0, .s 4 0], [.s 7 0, .s 7 0]], [.s 4 1, .s 4 1]⟩,
    ⟨-3, 0, 8, 7, [[.s 32 0, .s 32 0], [.s 18 0, .s 18 0], [.s 22 0, .s 22 0], [.s 8 0, .s 8 0]], [.s 22 2, .s 22 2]⟩,
    ⟨-3, 0, 9, 4, [[.s 33 0, .s 33 0], [.s 19 0, .s 19 0], [.s 23 0, .s 23 0], [.s 9 0, .s 9 0]], [.s 19 2, .s 19 2]⟩,
    ⟨-3, 0, 10, 6, [[.s 34 0, .s 34 0], [.s 35 0, .s 35 0], [.s 20 0, .s 20 0], [.s 23 0, .s 23 0], [.s 10 0, .s 10 0]], [.s 23 2, .s 23 2]⟩,
    ⟨-3, 0, 11, 5, [[.s 35 0, .s 35 0], [.s 21 0, .s 21 0], [.s 22 0, .s 22 0], [.s 10 0, .s 10 0], [.s 11 0, .s 11 0]], [.s 21 2, .s 21 2]⟩,
    ⟨-4, 0, 0, 13, [[.s 36 0, .s 36 0], [.s 37 0, .s 37 0], [.f ⟨28, 134, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 134, 1, 0, 1, 0, 0, 0, 0⟩], [.s 12 0, .s 12 0]], [.s 37 2, .s 37 2]⟩,
    ⟨-4, 0, 1, 11, [[.s 37 0, .s 37 0], [.s 27 0, .s 27 0], [.s 12 0, .s 12 0], [.s 13 0, .s 13 0]], [.s 27 1, .s 27 1]⟩,
    ⟨-4, 0, 2, 5, [[.s 38 0, .s 38 0], [.s 28 0, .s 28 0], [.f ⟨25, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 0, 0, 0, 0, 1, 0, 0, 0⟩], [.s 14 0, .s 14 0]], [.s 28 2, .s 28 2]⟩,
    ⟨-4, 0, 3, 10, [[.s 39 0, .s 39 0], [.s 25 0, .s 25 0], [.s 29 0, .s 29 0], [.s 15 0, .s 15 0]], [.s 29 1, .s 29 1]⟩,
    ⟨-4, 0, 4, 4, [[.s 40 0, .s 40 0], [.s 43 0, .s 43 0], [.s 26 0, .s 26 0], [.s 31 0, .s 31 0], [.s 16 0, .s 16 0]], [.s 16 0, .s 16 0]⟩,
    ⟨-4, 0, 5, 9, [[.s 41 0, .s 41 0], [.s 27 0, .s 27 0], [.s 30 0, .s 30 0], [.s 17 0, .s 17 0], [.s 18 0, .s 18 0]], [.s 17 0, .s 17 0]⟩,
    ⟨-4, 0, 6, 9, [[.s 41 0, .s 41 0], [.s 42 0, .s 42 0], [.s 29 0, .s 29 0], [.s 32 0, .s 32 0], [.s 18 0, .s 18 0]], [.s 32 1, .s 32 1]⟩,
    ⟨-4, 0, 7, 4, [[.s 43 0, .s 43 0], [.s 28 0, .s 28 0], [.s 33 0, .s 33 0], [.s 16 0, .s 16 0], [.s 19 0, .s 19 0]], [.s 16 1, .s 16 1]⟩,
    ⟨-4, 0, 8, 8, [[.s 44 0, .s 44 0], [.s 30 0, .s 30 0], [.s 34 0, .s 34 0], [.s 20 0, .s 20 0]], [.s 34 2, .s 34 2]⟩,
    ⟨-4, 0, 9, 5, [[.s 45 0, .s 45 0], [.s 31 0, .s 31 0], [.s 35 0, .s 35 0], [.s 21 0, .s 21 0]], [.s 31 2, .s 31 2]⟩,
    ⟨-4, 0, 10, 7, [[.s 46 0, .s 46 0], [.s 47 0, .s 47 0], [.s 32 0, .s 32 0], [.s 35 0, .s 35 0], [.s 22 0, .s 22 0]], [.s 35 2, .s 35 2]⟩,
    ⟨-4, 0, 11, 6, [[.s 47 0, .s 47 0], [.s 33 0, .s 33 0], [.s 34 0, .s 34 0], [.s 22 0, .s 22 0], [.s 23 0, .s 23 0]], [.s 33 2, .s 33 2]⟩,
    ⟨-5, 0, 0, 14, [[.s 48 0, .s 48 0], [.s 49 0, .s 49 0], [.f ⟨28, 122, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 122, 1, 0, 1, 0, 0, 0, 0⟩], [.s 24 0, .s 24 0]], [.s 49 2, .s 49 2]⟩,
    ⟨-5, 0, 1, 12, [[.s 49 0, .s 49 0], [.s 39 0, .s 39 0], [.s 24 0, .s 24 0], [.s 25 0, .s 25 0]], [.s 39 1, .s 39 1]⟩,
    ⟨-5, 0, 2, 6, [[.s 50 0, .s 50 0], [.s 40 0, .s 40 0], [.f ⟨26, 132, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 132, 0, 0, 0, 1, 0, 1, 0⟩], [.s 26 0, .s 26 0]], [.s 40 2, .s 40 2]⟩,
    ⟨-5, 0, 3, 11, [[.s 51 0, .s 51 0], [.s 37 0, .s 37 0], [.s 41 0, .s 41 0], [.s 27 0, .s 27 0]], [.s 41 1, .s 41 1]⟩,
    ⟨-5, 0, 4, 5, [[.s 52 0, .s 52 0], [.s 55 0, .s 55 0], [.s 38 0, .s 38 0], [.s 43 0, .s 43 0], [.s 28 0, .s 28 0]], [.s 28 0, .s 28 0]⟩,
    ⟨-5, 0, 5, 10, [[.s 53 0, .s 53 0], [.s 39 0, .s 39 0], [.s 42 0, .s 42 0], [.s 29 0, .s 29 0], [.s 30 0, .s 30 0]], [.s 29 0, .s 29 0]⟩,
    ⟨-5, 0, 6, 10, [[.s 53 0, .s 53 0], [.s 54 0, .s 54 0], [.s 41 0, .s 41 0], [.s 44 0, .s 44 0], [.s 30 0, .s 30 0]], [.s 44 1, .s 44 1]⟩,
    ⟨-5, 0, 7, 5, [[.s 55 0, .s 55 0], [.s 40 0, .s 40 0], [.s 45 0, .s 45 0], [.s 28 0, .s 28 0], [.s 31 0, .s 31 0]], [.s 28 1, .s 28 1]⟩,
    ⟨-5, 0, 8, 9, [[.s 56 0, .s 56 0], [.s 42 0, .s 42 0], [.s 46 0, .s 46 0], [.s 32 0, .s 32 0]], [.s 46 2, .s 46 2]⟩,
    ⟨-5, 0, 9, 6, [[.s 57 0, .s 57 0], [.s 43 0, .s 43 0], [.s 47 0, .s 47 0], [.s 33 0, .s 33 0]], [.s 43 2, .s 43 2]⟩,
    ⟨-5, 0, 10, 8, [[.s 58 0, .s 58 0], [.s 59 0, .s 59 0], [.s 44 0, .s 44 0], [.s 47 0, .s 47 0], [.s 34 0, .s 34 0]], [.s 47 2, .s 47 2]⟩,
    ⟨-5, 0, 11, 7, [[.s 59 0, .s 59 0], [.s 45 0, .s 45 0], [.s 46 0, .s 46 0], [.s 34 0, .s 34 0], [.s 35 0, .s 35 0]], [.s 45 2, .s 45 2]⟩,
    ⟨-6, 0, 0, 15, [[.s 60 0, .s 60 0], [.s 61 0, .s 61 0], [.f ⟨28, 110, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 110, 1, 0, 1, 0, 0, 0, 0⟩], [.s 36 0, .s 36 0]], [.s 61 2, .s 61 2]⟩,
    ⟨-6, 0, 1, 13, [[.s 61 0, .s 61 0], [.s 51 0, .s 51 0], [.s 36 0, .s 36 0], [.s 37 0, .s 37 0]], [.s 51 1, .s 51 1]⟩,
    ⟨-6, 0, 2, 7, [[.s 62 0, .s 62 0], [.s 52 0, .s 52 0], [.f ⟨26, 120, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 120, 0, 0, 0, 1, 0, 1, 0⟩], [.s 38 0, .s 38 0]], [.s 52 2, .s 52 2]⟩,
    ⟨-6, 0, 3, 12, [[.s 63 0, .s 63 0], [.s 49 0, .s 49 0], [.s 53 0, .s 53 0], [.s 39 0, .s 39 0]], [.s 53 1, .s 53 1]⟩,
    ⟨-6, 0, 4, 6, [[.s 64 0, .s 64 0], [.s 67 0, .s 67 0], [.s 50 0, .s 50 0], [.s 55 0, .s 55 0], [.s 40 0, .s 40 0]], [.s 40 0, .s 40 0]⟩,
    ⟨-6, 0, 5, 11, [[.s 65 0, .s 65 0], [.s 51 0, .s 51 0], [.s 54 0, .s 54 0], [.s 41 0, .s 41 0], [.s 42 0, .s 42 0]], [.s 41 0, .s 41 0]⟩,
    ⟨-6, 0, 6, 11, [[.s 65 0, .s 65 0], [.s 66 0, .s 66 0], [.s 53 0, .s 53 0], [.s 56 0, .s 56 0], [.s 42 0, .s 42 0]], [.s 56 1, .s 56 1]⟩,
    ⟨-6, 0, 7, 6, [[.s 67 0, .s 67 0], [.s 52 0, .s 52 0], [.s 57 0, .s 57 0], [.s 40 0, .s 40 0], [.s 43 0, .s 43 0]], [.s 40 1, .s 40 1]⟩,
    ⟨-6, 0, 8, 10, [[.s 68 0, .s 68 0], [.s 54 0, .s 54 0], [.s 58 0, .s 58 0], [.s 44 0, .s 44 0]], [.s 58 2, .s 58 2]⟩,
    ⟨-6, 0, 9, 7, [[.s 69 0, .s 69 0], [.s 55 0, .s 55 0], [.s 59 0, .s 59 0], [.s 45 0, .s 45 0]], [.s 55 2, .s 55 2]⟩,
    ⟨-6, 0, 10, 9, [[.s 70 0, .s 70 0], [.s 71 0, .s 71 0], [.s 56 0, .s 56 0], [.s 59 0, .s 59 0], [.s 46 0, .s 46 0]], [.s 59 2, .s 59 2]⟩,
    ⟨-6, 0, 11, 8, [[.s 71 0, .s 71 0], [.s 57 0, .s 57 0], [.s 58 0, .s 58 0], [.s 46 0, .s 46 0], [.s 47 0, .s 47 0]], [.s 57 2, .s 57 2]⟩,
    ⟨-7, 0, 0, 16, [[.s 72 0, .s 72 0], [.s 73 0, .s 73 0], [.f ⟨28, 98, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 98, 1, 0, 1, 0, 0, 0, 0⟩], [.s 48 0, .s 48 0]], [.s 73 2, .s 73 2]⟩,
    ⟨-7, 0, 1, 14, [[.s 73 0, .s 73 0], [.s 63 0, .s 63 0], [.s 48 0, .s 48 0], [.s 49 0, .s 49 0]], [.s 63 1, .s 63 1]⟩,
    ⟨-7, 0, 2, 8, [[.s 74 0, .s 74 0], [.s 64 0, .s 64 0], [.f ⟨26, 108, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 108, 0, 0, 0, 1, 0, 1, 0⟩], [.s 50 0, .s 50 0]], [.s 64 2, .s 64 2]⟩,
    ⟨-7, 0, 3, 13, [[.s 75 0, .s 75 0], [.s 61 0, .s 61 0], [.s 65 0, .s 65 0], [.s 51 0, .s 51 0]], [.s 65 1, .s 65 1]⟩,
    ⟨-7, 0, 4, 7, [[.s 76 0, .s 76 0], [.s 79 0, .s 79 0], [.s 62 0, .s 62 0], [.s 67 0, .s 67 0], [.s 52 0, .s 52 0]], [.s 52 0, .s 52 0]⟩,
    ⟨-7, 0, 5, 12, [[.s 77 0, .s 77 0], [.s 63 0, .s 63 0], [.s 66 0, .s 66 0], [.s 53 0, .s 53 0], [.s 54 0, .s 54 0]], [.s 53 0, .s 53 0]⟩,
    ⟨-7, 0, 6, 12, [[.s 77 0, .s 77 0], [.s 78 0, .s 78 0], [.s 65 0, .s 65 0], [.s 68 0, .s 68 0], [.s 54 0, .s 54 0]], [.s 68 1, .s 68 1]⟩,
    ⟨-7, 0, 7, 7, [[.s 79 0, .s 79 0], [.s 64 0, .s 64 0], [.s 69 0, .s 69 0], [.s 52 0, .s 52 0], [.s 55 0, .s 55 0]], [.s 52 1, .s 52 1]⟩,
    ⟨-7, 0, 8, 11, [[.s 80 0, .s 80 0], [.s 66 0, .s 66 0], [.s 70 0, .s 70 0], [.s 56 0, .s 56 0]], [.s 70 2, .s 70 2]⟩,
    ⟨-7, 0, 9, 8, [[.s 81 0, .s 81 0], [.s 67 0, .s 67 0], [.s 71 0, .s 71 0], [.s 57 0, .s 57 0]], [.s 67 2, .s 67 2]⟩,
    ⟨-7, 0, 10, 10, [[.s 82 0, .s 82 0], [.s 83 0, .s 83 0], [.s 68 0, .s 68 0], [.s 71 0, .s 71 0], [.s 58 0, .s 58 0]], [.s 71 2, .s 71 2]⟩,
    ⟨-7, 0, 11, 9, [[.s 83 0, .s 83 0], [.s 69 0, .s 69 0], [.s 70 0, .s 70 0], [.s 58 0, .s 58 0], [.s 59 0, .s 59 0]], [.s 69 2, .s 69 2]⟩,
    ⟨-8, 0, 0, 17, [[.s 84 0, .s 84 0], [.s 85 0, .s 85 0], [.f ⟨28, 86, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 86, 1, 0, 1, 0, 0, 0, 0⟩], [.s 60 0, .s 60 0]], [.s 85 2, .s 85 2]⟩,
    ⟨-8, 0, 1, 15, [[.s 85 0, .s 85 0], [.s 75 0, .s 75 0], [.s 60 0, .s 60 0], [.s 61 0, .s 61 0]], [.s 75 1, .s 75 1]⟩,
    ⟨-8, 0, 2, 9, [[.s 86 0, .s 86 0], [.s 76 0, .s 76 0], [.f ⟨26, 96, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 96, 0, 0, 0, 1, 0, 1, 0⟩], [.s 62 0, .s 62 0]], [.s 76 2, .s 76 2]⟩,
    ⟨-8, 0, 3, 14, [[.s 87 0, .s 87 0], [.s 73 0, .s 73 0], [.s 77 0, .s 77 0], [.s 63 0, .s 63 0]], [.s 77 1, .s 77 1]⟩,
    ⟨-8, 0, 4, 8, [[.s 88 0, .s 88 0], [.s 91 0, .s 91 0], [.s 74 0, .s 74 0], [.s 79 0, .s 79 0], [.s 64 0, .s 64 0]], [.s 64 0, .s 64 0]⟩,
    ⟨-8, 0, 5, 13, [[.s 89 0, .s 89 0], [.s 75 0, .s 75 0], [.s 78 0, .s 78 0], [.s 65 0, .s 65 0], [.s 66 0, .s 66 0]], [.s 65 0, .s 65 0]⟩,
    ⟨-8, 0, 6, 13, [[.s 89 0, .s 89 0], [.s 90 0, .s 90 0], [.s 77 0, .s 77 0], [.s 80 0, .s 80 0], [.s 66 0, .s 66 0]], [.s 80 1, .s 80 1]⟩,
    ⟨-8, 0, 7, 8, [[.s 91 0, .s 91 0], [.s 76 0, .s 76 0], [.s 81 0, .s 81 0], [.s 64 0, .s 64 0], [.s 67 0, .s 67 0]], [.s 64 1, .s 64 1]⟩,
    ⟨-8, 0, 8, 12, [[.s 92 0, .s 92 0], [.s 78 0, .s 78 0], [.s 82 0, .s 82 0], [.s 68 0, .s 68 0]], [.s 82 2, .s 82 2]⟩,
    ⟨-8, 0, 9, 9, [[.s 93 0, .s 93 0], [.s 79 0, .s 79 0], [.s 83 0, .s 83 0], [.s 69 0, .s 69 0]], [.s 79 2, .s 79 2]⟩,
    ⟨-8, 0, 10, 11, [[.s 94 0, .s 94 0], [.s 95 0, .s 95 0], [.s 80 0, .s 80 0], [.s 83 0, .s 83 0], [.s 70 0, .s 70 0]], [.s 83 2, .s 83 2]⟩,
    ⟨-8, 0, 11, 10, [[.s 95 0, .s 95 0], [.s 81 0, .s 81 0], [.s 82 0, .s 82 0], [.s 70 0, .s 70 0], [.s 71 0, .s 71 0]], [.s 81 2, .s 81 2]⟩,
    ⟨-9, 0, 0, 18, [[.s 96 0, .s 96 0], [.s 97 0, .s 97 0], [.f ⟨28, 74, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 74, 1, 0, 1, 0, 0, 0, 0⟩], [.s 72 0, .s 72 0]], [.s 97 2, .s 97 2]⟩,
    ⟨-9, 0, 1, 16, [[.s 97 0, .s 97 0], [.s 87 0, .s 87 0], [.s 72 0, .s 72 0], [.s 73 0, .s 73 0]], [.s 87 1, .s 87 1]⟩,
    ⟨-9, 0, 2, 10, [[.s 98 0, .s 98 0], [.s 88 0, .s 88 0], [.f ⟨26, 84, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 84, 0, 0, 0, 1, 0, 1, 0⟩], [.s 74 0, .s 74 0]], [.s 88 2, .s 88 2]⟩,
    ⟨-9, 0, 3, 15, [[.s 99 0, .s 99 0], [.s 85 0, .s 85 0], [.s 89 0, .s 89 0], [.s 75 0, .s 75 0]], [.s 89 1, .s 89 1]⟩,
    ⟨-9, 0, 4, 9, [[.s 100 0, .s 100 0], [.s 103 0, .s 103 0], [.s 86 0, .s 86 0], [.s 91 0, .s 91 0], [.s 76 0, .s 76 0]], [.s 76 0, .s 76 0]⟩,
    ⟨-9, 0, 5, 14, [[.s 101 0, .s 101 0], [.s 87 0, .s 87 0], [.s 90 0, .s 90 0], [.s 77 0, .s 77 0], [.s 78 0, .s 78 0]], [.s 77 0, .s 77 0]⟩,
    ⟨-9, 0, 6, 14, [[.s 101 0, .s 101 0], [.s 102 0, .s 102 0], [.s 89 0, .s 89 0], [.s 92 0, .s 92 0], [.s 78 0, .s 78 0]], [.s 92 1, .s 92 1]⟩,
    ⟨-9, 0, 7, 9, [[.s 103 0, .s 103 0], [.s 88 0, .s 88 0], [.s 93 0, .s 93 0], [.s 76 0, .s 76 0], [.s 79 0, .s 79 0]], [.s 76 1, .s 76 1]⟩,
    ⟨-9, 0, 8, 13, [[.s 104 0, .s 104 0], [.s 90 0, .s 90 0], [.s 94 0, .s 94 0], [.s 80 0, .s 80 0]], [.s 94 2, .s 94 2]⟩,
    ⟨-9, 0, 9, 10, [[.s 105 0, .s 105 0], [.s 91 0, .s 91 0], [.s 95 0, .s 95 0], [.s 81 0, .s 81 0]], [.s 91 2, .s 91 2]⟩,
    ⟨-9, 0, 10, 12, [[.s 106 0, .s 106 0], [.s 107 0, .s 107 0], [.s 92 0, .s 92 0], [.s 95 0, .s 95 0], [.s 82 0, .s 82 0]], [.s 95 2, .s 95 2]⟩,
    ⟨-9, 0, 11, 11, [[.s 107 0, .s 107 0], [.s 93 0, .s 93 0], [.s 94 0, .s 94 0], [.s 82 0, .s 82 0], [.s 83 0, .s 83 0]], [.s 93 2, .s 93 2]⟩,
    ⟨-10, 0, 0, 19, [[.s 108 0, .s 108 0], [.s 109 0, .s 109 0], [.f ⟨28, 62, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 62, 1, 0, 1, 0, 0, 0, 0⟩], [.s 84 0, .s 84 0]], [.s 109 2, .s 109 2]⟩,
    ⟨-10, 0, 1, 17, [[.s 109 0, .s 109 0], [.s 99 0, .s 99 0], [.s 84 0, .s 84 0], [.s 85 0, .s 85 0]], [.s 99 1, .s 99 1]⟩,
    ⟨-10, 0, 2, 11, [[.s 110 0, .s 110 0], [.s 100 0, .s 100 0], [.f ⟨26, 72, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 72, 0, 0, 0, 1, 0, 1, 0⟩], [.s 86 0, .s 86 0]], [.s 100 2, .s 100 2]⟩,
    ⟨-10, 0, 3, 16, [[.s 111 0, .s 111 0], [.s 97 0, .s 97 0], [.s 101 0, .s 101 0], [.s 87 0, .s 87 0]], [.s 101 1, .s 101 1]⟩,
    ⟨-10, 0, 4, 10, [[.s 112 0, .s 112 0], [.s 115 0, .s 115 0], [.s 98 0, .s 98 0], [.s 103 0, .s 103 0], [.s 88 0, .s 88 0]], [.s 88 0, .s 88 0]⟩,
    ⟨-10, 0, 5, 15, [[.s 113 0, .s 113 0], [.s 99 0, .s 99 0], [.s 102 0, .s 102 0], [.s 89 0, .s 89 0], [.s 90 0, .s 90 0]], [.s 89 0, .s 89 0]⟩,
    ⟨-10, 0, 6, 15, [[.s 113 0, .s 113 0], [.s 114 0, .s 114 0], [.s 101 0, .s 101 0], [.s 104 0, .s 104 0], [.s 90 0, .s 90 0]], [.s 104 1, .s 104 1]⟩,
    ⟨-10, 0, 7, 10, [[.s 115 0, .s 115 0], [.s 100 0, .s 100 0], [.s 105 0, .s 105 0], [.s 88 0, .s 88 0], [.s 91 0, .s 91 0]], [.s 88 1, .s 88 1]⟩,
    ⟨-10, 0, 8, 14, [[.s 116 0, .s 116 0], [.s 102 0, .s 102 0], [.s 106 0, .s 106 0], [.s 92 0, .s 92 0]], [.s 106 2, .s 106 2]⟩,
    ⟨-10, 0, 9, 11, [[.s 117 0, .s 117 0], [.s 103 0, .s 103 0], [.s 107 0, .s 107 0], [.s 93 0, .s 93 0]], [.s 103 2, .s 103 2]⟩,
    ⟨-10, 0, 10, 13, [[.s 118 0, .s 118 0], [.s 119 0, .s 119 0], [.s 104 0, .s 104 0], [.s 107 0, .s 107 0], [.s 94 0, .s 94 0]], [.s 107 2, .s 107 2]⟩,
    ⟨-10, 0, 11, 12, [[.s 119 0, .s 119 0], [.s 105 0, .s 105 0], [.s 106 0, .s 106 0], [.s 94 0, .s 94 0], [.s 95 0, .s 95 0]], [.s 105 2, .s 105 2]⟩,
    ⟨-11, 0, 0, 20, [[.s 120 0, .s 120 0], [.s 121 0, .s 121 0], [.f ⟨28, 50, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 50, 1, 0, 1, 0, 0, 0, 0⟩], [.s 96 0, .s 96 0]], [.s 121 2, .s 121 2]⟩,
    ⟨-11, 0, 1, 18, [[.s 121 0, .s 121 0], [.s 111 0, .s 111 0], [.s 96 0, .s 96 0], [.s 97 0, .s 97 0]], [.s 111 1, .s 111 1]⟩,
    ⟨-11, 0, 2, 12, [[.s 122 0, .s 122 0], [.s 112 0, .s 112 0], [.f ⟨26, 60, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 60, 0, 0, 0, 1, 0, 1, 0⟩], [.s 98 0, .s 98 0]], [.s 112 2, .s 112 2]⟩,
    ⟨-11, 0, 3, 17, [[.s 123 0, .s 123 0], [.s 109 0, .s 109 0], [.s 113 0, .s 113 0], [.s 99 0, .s 99 0]], [.s 113 1, .s 113 1]⟩,
    ⟨-11, 0, 4, 11, [[.s 124 0, .s 124 0], [.s 127 0, .s 127 0], [.s 110 0, .s 110 0], [.s 115 0, .s 115 0], [.s 100 0, .s 100 0]], [.s 100 0, .s 100 0]⟩,
    ⟨-11, 0, 5, 16, [[.s 125 0, .s 125 0], [.s 111 0, .s 111 0], [.s 114 0, .s 114 0], [.s 101 0, .s 101 0], [.s 102 0, .s 102 0]], [.s 101 0, .s 101 0]⟩,
    ⟨-11, 0, 6, 16, [[.s 125 0, .s 125 0], [.s 126 0, .s 126 0], [.s 113 0, .s 113 0], [.s 116 0, .s 116 0], [.s 102 0, .s 102 0]], [.s 116 1, .s 116 1]⟩,
    ⟨-11, 0, 7, 11, [[.s 127 0, .s 127 0], [.s 112 0, .s 112 0], [.s 117 0, .s 117 0], [.s 100 0, .s 100 0], [.s 103 0, .s 103 0]], [.s 100 1, .s 100 1]⟩,
    ⟨-11, 0, 8, 15, [[.s 128 0, .s 128 0], [.s 114 0, .s 114 0], [.s 118 0, .s 118 0], [.s 104 0, .s 104 0]], [.s 118 2, .s 118 2]⟩,
    ⟨-11, 0, 9, 12, [[.s 129 0, .s 129 0], [.s 115 0, .s 115 0], [.s 119 0, .s 119 0], [.s 105 0, .s 105 0]], [.s 115 2, .s 115 2]⟩,
    ⟨-11, 0, 10, 14, [[.s 130 0, .s 130 0], [.s 131 0, .s 131 0], [.s 116 0, .s 116 0], [.s 119 0, .s 119 0], [.s 106 0, .s 106 0]], [.s 119 2, .s 119 2]⟩,
    ⟨-11, 0, 11, 13, [[.s 131 0, .s 131 0], [.s 117 0, .s 117 0], [.s 118 0, .s 118 0], [.s 106 0, .s 106 0], [.s 107 0, .s 107 0]], [.s 117 2, .s 117 2]⟩,
    ⟨-12, 0, 0, 21, [[.s 132 0, .s 132 0], [.s 133 0, .s 133 0], [.f ⟨28, 38, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 38, 1, 0, 1, 0, 0, 0, 0⟩], [.s 108 0, .s 108 0]], [.s 133 2, .s 133 2]⟩,
    ⟨-12, 0, 1, 19, [[.s 133 0, .s 133 0], [.s 123 0, .s 123 0], [.s 108 0, .s 108 0], [.s 109 0, .s 109 0]], [.s 123 1, .s 123 1]⟩,
    ⟨-12, 0, 2, 13, [[.s 134 0, .s 134 0], [.s 124 0, .s 124 0], [.f ⟨26, 48, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 48, 0, 0, 0, 1, 0, 1, 0⟩], [.s 110 0, .s 110 0]], [.s 124 2, .s 124 2]⟩,
    ⟨-12, 0, 3, 18, [[.s 135 0, .s 135 0], [.s 121 0, .s 121 0], [.s 125 0, .s 125 0], [.s 111 0, .s 111 0]], [.s 125 1, .s 125 1]⟩,
    ⟨-12, 0, 4, 12, [[.s 136 0, .s 136 0], [.s 139 0, .s 139 0], [.s 122 0, .s 122 0], [.s 127 0, .s 127 0], [.s 112 0, .s 112 0]], [.s 112 0, .s 112 0]⟩,
    ⟨-12, 0, 5, 17, [[.s 137 0, .s 137 0], [.s 123 0, .s 123 0], [.s 126 0, .s 126 0], [.s 113 0, .s 113 0], [.s 114 0, .s 114 0]], [.s 113 0, .s 113 0]⟩,
    ⟨-12, 0, 6, 17, [[.s 137 0, .s 137 0], [.s 138 0, .s 138 0], [.s 125 0, .s 125 0], [.s 128 0, .s 128 0], [.s 114 0, .s 114 0]], [.s 128 1, .s 128 1]⟩,
    ⟨-12, 0, 7, 12, [[.s 139 0, .s 139 0], [.s 124 0, .s 124 0], [.s 129 0, .s 129 0], [.s 112 0, .s 112 0], [.s 115 0, .s 115 0]], [.s 112 1, .s 112 1]⟩,
    ⟨-12, 0, 8, 16, [[.s 140 0, .s 140 0], [.s 126 0, .s 126 0], [.s 130 0, .s 130 0], [.s 116 0, .s 116 0]], [.s 130 2, .s 130 2]⟩,
    ⟨-12, 0, 9, 13, [[.s 141 0, .s 141 0], [.s 127 0, .s 127 0], [.s 131 0, .s 131 0], [.s 117 0, .s 117 0]], [.s 127 2, .s 127 2]⟩,
    ⟨-12, 0, 10, 15, [[.s 142 0, .s 142 0], [.s 143 0, .s 143 0], [.s 128 0, .s 128 0], [.s 131 0, .s 131 0], [.s 118 0, .s 118 0]], [.s 131 2, .s 131 2]⟩,
    ⟨-12, 0, 11, 14, [[.s 143 0, .s 143 0], [.s 129 0, .s 129 0], [.s 130 0, .s 130 0], [.s 118 0, .s 118 0], [.s 119 0, .s 119 0]], [.s 129 2, .s 129 2]⟩,
    ⟨-13, 0, 0, 22, [[.s 0 0, .s 0 0], [.s 1 0, .s 1 0], [.f ⟨28, 26, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 26, 1, 0, 1, 0, 0, 0, 0⟩], [.s 120 0, .s 120 0]], [.s 1 2, .s 1 2]⟩,
    ⟨-13, 0, 1, 20, [[.s 1 0, .s 1 0], [.s 135 0, .s 135 0], [.s 120 0, .s 120 0], [.s 121 0, .s 121 0]], [.s 135 1, .s 135 1]⟩,
    ⟨-13, 0, 2, 14, [[.s 2 0, .s 2 0], [.s 136 0, .s 136 0], [.f ⟨26, 36, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 36, 0, 0, 0, 1, 0, 1, 0⟩], [.s 122 0, .s 122 0]], [.s 136 2, .s 136 2]⟩,
    ⟨-13, 0, 3, 19, [[.s 3 0, .s 3 0], [.s 133 0, .s 133 0], [.s 137 0, .s 137 0], [.s 123 0, .s 123 0]], [.s 137 1, .s 137 1]⟩,
    ⟨-13, 0, 4, 13, [[.s 4 0, .s 4 0], [.s 7 0, .s 7 0], [.s 134 0, .s 134 0], [.s 139 0, .s 139 0], [.s 124 0, .s 124 0]], [.s 124 0, .s 124 0]⟩,
    ⟨-13, 0, 5, 18, [[.s 5 0, .s 5 0], [.s 135 0, .s 135 0], [.s 138 0, .s 138 0], [.s 125 0, .s 125 0], [.s 126 0, .s 126 0]], [.s 125 0, .s 125 0]⟩,
    ⟨-13, 0, 6, 18, [[.s 5 0, .s 5 0], [.s 6 0, .s 6 0], [.s 137 0, .s 137 0], [.s 140 0, .s 140 0], [.s 126 0, .s 126 0]], [.s 140 1, .s 140 1]⟩,
    ⟨-13, 0, 7, 13, [[.s 7 0, .s 7 0], [.s 136 0, .s 136 0], [.s 141 0, .s 141 0], [.s 124 0, .s 124 0], [.s 127 0, .s 127 0]], [.s 124 1, .s 124 1]⟩,
    ⟨-13, 0, 8, 17, [[.s 8 0, .s 8 0], [.s 138 0, .s 138 0], [.s 142 0, .s 142 0], [.s 128 0, .s 128 0]], [.s 142 2, .s 142 2]⟩,
    ⟨-13, 0, 9, 14, [[.s 9 0, .s 9 0], [.s 139 0, .s 139 0], [.s 143 0, .s 143 0], [.s 129 0, .s 129 0]], [.s 139 2, .s 139 2]⟩,
    ⟨-13, 0, 10, 16, [[.s 10 0, .s 10 0], [.s 11 0, .s 11 0], [.s 140 0, .s 140 0], [.s 143 0, .s 143 0], [.s 130 0, .s 130 0]], [.s 143 2, .s 143 2]⟩,
    ⟨-13, 0, 11, 15, [[.s 11 0, .s 11 0], [.s 141 0, .s 141 0], [.s 142 0, .s 142 0], [.s 130 0, .s 130 0], [.s 131 0, .s 131 0]], [.s 141 2, .s 141 2]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(-1, -2, 1), (1, -1, 1), (1, 2, -2), (-1, 1, -2)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨0, -1, 0, 22, [[.f ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨1, 1, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨14, 14, 0, 0, 0, 0, 0, 0, 0⟩], [.s 12 0]], [.f ⟨1, 1, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, -1, 1, 21, [[.f ⟨1, 1, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 12 0], [.s 13 0]], [.s 3 1]⟩,
    ⟨0, -1, 2, 11, [[.f ⟨1, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.s 14 0]], [.f ⟨0, 0, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, -1, 3, 20, [[.f ⟨1, 3, 0, 0, 0, 0, 0, 0, 0⟩], [.s 1 0], [.s 5 0], [.s 15 0]], [.s 5 1]⟩,
    ⟨0, -1, 4, 12, [[.f ⟨1, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨1, 7, 0, 0, 0, 0, 0, 0, 0⟩], [.s 2 0], [.s 7 0], [.s 16 0]], [.s 2 1]⟩,
    ⟨0, -1, 5, 19, [[.f ⟨1, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 6 0], [.s 17 0], [.s 18 0]], [.s 6 2]⟩,
    ⟨0, -1, 6, 18, [[.f ⟨1, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨1, 6, 0, 0, 0, 0, 0, 0, 0⟩], [.s 5 0], [.s 8 0], [.s 18 0]], [.s 8 1]⟩,
    ⟨0, -1, 7, 13, [[.f ⟨1, 7, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.s 9 0], [.s 16 0], [.s 19 0]], [.s 4 3]⟩,
    ⟨0, -1, 8, 17, [[.f ⟨1, 8, 0, 0, 0, 0, 0, 0, 0⟩], [.s 6 0], [.s 10 0], [.s 20 0]], [.s 10 2]⟩,
    ⟨0, -1, 9, 14, [[.f ⟨1, 9, 0, 0, 0, 0, 0, 0, 0⟩], [.s 7 0], [.s 11 0], [.s 21 0]], [.s 7 2]⟩,
    ⟨0, -1, 10, 16, [[.f ⟨1, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨1, 11, 0, 0, 0, 0, 0, 0, 0⟩], [.s 8 0], [.s 11 0], [.s 22 0]], [.f ⟨1, 11, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨0, -1, 11, 15, [[.f ⟨1, 11, 0, 0, 0, 0, 0, 0, 0⟩], [.s 9 0], [.s 10 0], [.s 22 0], [.s 23 0]], [.s 9 2]⟩,
    ⟨1, -1, 0, 22, [[.s 0 0], [.s 1 0], [.f ⟨16, 14, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨3, 0, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 1 2]⟩,
    ⟨1, -1, 1, 21, [[.s 1 0], [.s 15 0], [.f ⟨3, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨3, 1, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 15 1]⟩,
    ⟨1, -1, 2, 11, [[.s 2 0], [.s 16 0], [.f ⟨5, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨3, 2, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨5, 0, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨1, -1, 3, 20, [[.s 3 0], [.s 13 0], [.s 17 0], [.f ⟨3, 3, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 17 1]⟩,
    ⟨1, -1, 4, 12, [[.s 4 0], [.s 7 0], [.s 14 0], [.s 19 0], [.f ⟨3, 4, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 14 1]⟩,
    ⟨1, -1, 5, 19, [[.s 5 0], [.s 15 0], [.s 18 0], [.f ⟨3, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨3, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 18 2]⟩,
    ⟨1, -1, 6, 18, [[.s 5 0], [.s 6 0], [.s 17 0], [.s 20 0], [.f ⟨3, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 20 1]⟩,
    ⟨1, -1, 7, 13, [[.s 7 0], [.s 16 0], [.s 21 0], [.f ⟨3, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨3, 7, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 16 3]⟩,
    ⟨1, -1, 8, 17, [[.s 8 0], [.s 18 0], [.s 22 0], [.f ⟨3, 8, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 22 2]⟩,
    ⟨1, -1, 9, 14, [[.s 9 0], [.s 19 0], [.s 23 0], [.f ⟨3, 9, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 19 2]⟩,
    ⟨1, -1, 10, 16, [[.s 10 0], [.s 11 0], [.s 20 0], [.s 23 0], [.f ⟨3, 10, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 11 3]⟩,
    ⟨1, -1, 11, 15, [[.s 11 0], [.s 21 0], [.s 22 0], [.f ⟨3, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨3, 11, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 21 2]⟩]⟩,
  ⟨1, -1, -1, 0, 0, [(-1, -2, 3), (1, -1, 1), (-1, 1, -2)], -1, -2, 3, 3, 0, 0, 0, 0,
   [⟨-1, -2, 0, 34, [[.f ⟨2, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨2, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.s 14 0, .s 14 0], [.s 12 0, .s 12 0]], [.f ⟨2, 1, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨2, 1, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-1, -2, 1, 33, [[.f ⟨2, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 12 0, .s 12 0], [.s 13 0, .s 13 0]], [.s 3 1, .s 3 1]⟩,
    ⟨-1, -2, 2, 23, [[.f ⟨2, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.f ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.s 14 0, .s 14 0]], [.f ⟨1, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, -2, 3, 32, [[.f ⟨2, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 3, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.s 15 0, .s 15 0]], [.s 5 1, .s 5 1]⟩,
    ⟨-1, -2, 4, 24, [[.f ⟨2, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨2, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.s 16 0, .s 16 0]], [.s 2 1, .s 2 1]⟩,
    ⟨-1, -2, 5, 31, [[.f ⟨2, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 18 0, .s 18 0]], [.s 6 2, .s 6 2]⟩,
    ⟨-1, -2, 6, 30, [[.f ⟨2, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨2, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.s 18 0, .s 18 0]], [.s 8 1, .s 8 1]⟩,
    ⟨-1, -2, 7, 25, [[.f ⟨2, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.s 16 0, .s 16 0], [.s 19 0, .s 19 0]], [.s 4 3, .s 4 3]⟩,
    ⟨-1, -2, 8, 29, [[.f ⟨2, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 8, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.s 20 0, .s 20 0]], [.s 10 2, .s 10 2]⟩,
    ⟨-1, -2, 9, 26, [[.f ⟨2, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.s 21 0, .s 21 0]], [.s 7 2, .s 7 2]⟩,
    ⟨-1, -2, 10, 28, [[.f ⟨2, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨2, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.s 22 0, .s 22 0]], [.f ⟨2, 11, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨2, 11, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨-1, -2, 11, 27, [[.f ⟨2, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.s 22 0, .s 22 0], [.s 23 0, .s 23 0]], [.s 9 2, .s 9 2]⟩,
    ⟨0, -2, 0, 34, [[.s 0 0, .s 0 0], [.s 1 0, .s 1 0], [.f ⟨16, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨16, 14, 1, 0, 2, 0, 0, 0, 0⟩], [.f ⟨16, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 12, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 1 2, .s 1 2]⟩,
    ⟨0, -2, 1, 33, [[.s 1 0, .s 1 0], [.s 15 0, .s 15 0], [.f ⟨16, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨16, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 13, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 15 1, .s 15 1]⟩,
    ⟨0, -2, 2, 23, [[.s 2 0, .s 2 0], [.s 16 0, .s 16 0], [.f ⟨13, 0, 0, 0, 0, 0, 0, 0, 0⟩, .s 0 0], [.f ⟨16, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 14, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨13, 0, 0, 0, 0, 0, 0, 0, 2⟩, .s 0 2]⟩,
    ⟨0, -2, 3, 32, [[.s 3 0, .s 3 0], [.s 13 0, .s 13 0], [.s 17 0, .s 17 0], [.f ⟨16, 15, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 15, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 17 1, .s 17 1]⟩,
    ⟨0, -2, 4, 24, [[.s 4 0, .s 4 0], [.s 7 0, .s 7 0], [.s 14 0, .s 14 0], [.s 19 0, .s 19 0], [.f ⟨16, 16, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 16, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 14 1, .s 14 1]⟩,
    ⟨0, -2, 5, 31, [[.s 5 0, .s 5 0], [.s 15 0, .s 15 0], [.s 18 0, .s 18 0], [.f ⟨16, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨16, 18, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 18, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 18 2, .s 18 2]⟩,
    ⟨0, -2, 6, 30, [[.s 5 0, .s 5 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 20 0, .s 20 0], [.f ⟨16, 18, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 18, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 20 1, .s 20 1]⟩,
    ⟨0, -2, 7, 25, [[.s 7 0, .s 7 0], [.s 16 0, .s 16 0], [.s 21 0, .s 21 0], [.f ⟨16, 16, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 16, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨16, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 19, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 16 3, .s 16 3]⟩,
    ⟨0, -2, 8, 29, [[.s 8 0, .s 8 0], [.s 18 0, .s 18 0], [.s 22 0, .s 22 0], [.f ⟨16, 20, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 20, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 22 2, .s 22 2]⟩,
    ⟨0, -2, 9, 26, [[.s 9 0, .s 9 0], [.s 19 0, .s 19 0], [.s 23 0, .s 23 0], [.f ⟨16, 21, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 21, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 19 2, .s 19 2]⟩,
    ⟨0, -2, 10, 28, [[.s 10 0, .s 10 0], [.s 11 0, .s 11 0], [.s 20 0, .s 20 0], [.s 23 0, .s 23 0], [.f ⟨16, 22, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 22, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 11 3, .s 11 3]⟩,
    ⟨0, -2, 11, 27, [[.s 11 0, .s 11 0], [.s 21 0, .s 21 0], [.s 22 0, .s 22 0], [.f ⟨16, 22, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 22, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨16, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 23, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 21 2, .s 21 2]⟩]⟩,
  ⟨1, 2, -1, 0, 0, [(1, -1, 3), (-1, -2, 1), (1, 2, -2)], 1, -1, 3, 3, 0, 0, 0, 0,
   [⟨2, -2, 0, 34, [[.f ⟨16, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 12, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨16, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 13, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨16, 26, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 26, 0, 0, 0, 1, 0, 1, 0⟩], [.s 12 0, .s 12 0]], [.f ⟨16, 13, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨16, 13, 0, 0, 0, 1, 0, 1, 2⟩]⟩,
    ⟨2, -2, 1, 33, [[.f ⟨16, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 13, 0, 0, 0, 1, 0, 1, 0⟩], [.s 3 0, .s 3 0], [.s 12 0, .s 12 0], [.s 13 0, .s 13 0]], [.s 3 1, .s 3 1]⟩,
    ⟨2, -2, 2, 23, [[.f ⟨16, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 14, 0, 0, 0, 1, 0, 1, 0⟩], [.s 4 0, .s 4 0], [.f ⟨3, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.s 14 0, .s 14 0]], [.f ⟨3, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨4, 0, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨2, -2, 3, 32, [[.f ⟨16, 15, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 15, 0, 0, 0, 1, 0, 1, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.s 15 0, .s 15 0]], [.s 5 1, .s 5 1]⟩,
    ⟨2, -2, 4, 24, [[.f ⟨16, 16, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 16, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨16, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 19, 0, 0, 0, 1, 0, 1, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.s 16 0, .s 16 0]], [.s 2 1, .s 2 1]⟩,
    ⟨2, -2, 5, 31, [[.f ⟨16, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 17, 0, 0, 0, 1, 0, 1, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 18 0, .s 18 0]], [.s 6 2, .s 6 2]⟩,
    ⟨2, -2, 6, 30, [[.f ⟨16, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 17, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨16, 18, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 18, 0, 0, 0, 1, 0, 1, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.s 18 0, .s 18 0]], [.s 8 1, .s 8 1]⟩,
    ⟨2, -2, 7, 25, [[.f ⟨16, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 19, 0, 0, 0, 1, 0, 1, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.s 16 0, .s 16 0], [.s 19 0, .s 19 0]], [.s 4 3, .s 4 3]⟩,
    ⟨2, -2, 8, 29, [[.f ⟨16, 20, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 20, 0, 0, 0, 1, 0, 1, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.s 20 0, .s 20 0]], [.s 10 2, .s 10 2]⟩,
    ⟨2, -2, 9, 26, [[.f ⟨16, 21, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 21, 0, 0, 0, 1, 0, 1, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.s 21 0, .s 21 0]], [.s 7 2, .s 7 2]⟩,
    ⟨2, -2, 10, 28, [[.f ⟨16, 22, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 22, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨16, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 23, 0, 0, 0, 1, 0, 1, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.s 22 0, .s 22 0]], [.f ⟨16, 23, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨16, 23, 0, 0, 0, 1, 0, 1, 3⟩]⟩,
    ⟨2, -2, 11, 27, [[.f ⟨16, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨16, 23, 0, 0, 0, 1, 0, 1, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.s 22 0, .s 22 0], [.s 23 0, .s 23 0]], [.s 9 2, .s 9 2]⟩,
    ⟨3, -2, 0, 34, [[.s 0 0, .s 0 0], [.s 1 0, .s 1 0], [.f ⟨16, 14, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨16, 14, 0, 0, 0, 1, 0, 2, 0⟩], [.f ⟨4, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 1 2, .s 1 2]⟩,
    ⟨3, -2, 1, 33, [[.s 1 0, .s 1 0], [.s 15 0, .s 15 0], [.f ⟨4, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨4, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 15 1, .s 15 1]⟩,
    ⟨3, -2, 2, 23, [[.s 2 0, .s 2 0], [.s 16 0, .s 16 0], [.f ⟨17, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨4, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨17, 0, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨17, 0, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨3, -2, 3, 32, [[.s 3 0, .s 3 0], [.s 13 0, .s 13 0], [.s 17 0, .s 17 0], [.f ⟨4, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 17 1, .s 17 1]⟩,
    ⟨3, -2, 4, 24, [[.s 4 0, .s 4 0], [.s 7 0, .s 7 0], [.s 14 0, .s 14 0], [.s 19 0, .s 19 0], [.f ⟨4, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 14 1, .s 14 1]⟩,
    ⟨3, -2, 5, 31, [[.s 5 0, .s 5 0], [.s 15 0, .s 15 0], [.s 18 0, .s 18 0], [.f ⟨4, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨4, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 18 2, .s 18 2]⟩,
    ⟨3, -2, 6, 30, [[.s 5 0, .s 5 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 20 0, .s 20 0], [.f ⟨4, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 20 1, .s 20 1]⟩,
    ⟨3, -2, 7, 25, [[.s 7 0, .s 7 0], [.s 16 0, .s 16 0], [.s 21 0, .s 21 0], [.f ⟨4, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨4, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 7, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 16 3, .s 16 3]⟩,
    ⟨3, -2, 8, 29, [[.s 8 0, .s 8 0], [.s 18 0, .s 18 0], [.s 22 0, .s 22 0], [.f ⟨4, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 22 2, .s 22 2]⟩,
    ⟨3, -2, 9, 26, [[.s 9 0, .s 9 0], [.s 19 0, .s 19 0], [.s 23 0, .s 23 0], [.f ⟨4, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 19 2, .s 19 2]⟩,
    ⟨3, -2, 10, 28, [[.s 10 0, .s 10 0], [.s 11 0, .s 11 0], [.s 20 0, .s 20 0], [.s 23 0, .s 23 0], [.f ⟨4, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 11 3, .s 11 3]⟩,
    ⟨3, -2, 11, 27, [[.s 11 0, .s 11 0], [.s 21 0, .s 21 0], [.s 22 0, .s 22 0], [.f ⟨4, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨4, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 21 2, .s 21 2]⟩]⟩,
  ⟨2, -1, -1, 2, -1, [(-1, -2, 3), (1, -1, 3)], -1, -2, 3, 3, 1, -1, 3, 3,
   [⟨1, -3, 0, 46, [[.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0]], [.s 13 2, .s 13 2, .s 13 2, .s 13 2]⟩,
    ⟨1, -3, 1, 45, [[.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0]], [.s 3 1, .s 3 1, .s 3 1, .s 3 1]⟩,
    ⟨1, -3, 2, 35, [[.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0]], [.s 12 2, .s 12 2, .s 12 2, .s 12 2]⟩,
    ⟨1, -3, 3, 44, [[.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0]], [.s 5 1, .s 5 1, .s 5 1, .s 5 1]⟩,
    ⟨1, -3, 4, 36, [[.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0]], [.s 2 1, .s 2 1, .s 2 1, .s 2 1]⟩,
    ⟨1, -3, 5, 43, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 6 2, .s 6 2, .s 6 2, .s 6 2]⟩,
    ⟨1, -3, 6, 42, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 8 1, .s 8 1, .s 8 1, .s 8 1]⟩,
    ⟨1, -3, 7, 37, [[.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0]], [.s 4 3, .s 4 3, .s 4 3, .s 4 3]⟩,
    ⟨1, -3, 8, 41, [[.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0]], [.s 10 2, .s 10 2, .s 10 2, .s 10 2]⟩,
    ⟨1, -3, 9, 38, [[.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0]], [.s 7 2, .s 7 2, .s 7 2, .s 7 2]⟩,
    ⟨1, -3, 10, 40, [[.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0]], [.s 23 3, .s 23 3, .s 23 3, .s 23 3]⟩,
    ⟨1, -3, 11, 39, [[.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0]], [.s 9 2, .s 9 2, .s 9 2, .s 9 2]⟩,
    ⟨1, -2, 0, 34, [[.f ⟨14, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 12, 1, 0, 1, 0, 0, 0, 0⟩, .s 24 0, .s 24 0], [.f ⟨14, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 13, 1, 0, 1, 0, 0, 0, 0⟩, .s 25 0, .s 25 0], [.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.f ⟨15, 0, 0, 0, 0, 0, 0, 0, 0⟩, .s 0 0, .f ⟨15, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 0 0]], [.f ⟨14, 13, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨14, 13, 1, 0, 1, 0, 0, 0, 2⟩, .s 25 2, .s 25 2]⟩,
    ⟨1, -2, 1, 33, [[.f ⟨14, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 13, 1, 0, 1, 0, 0, 0, 0⟩, .s 25 0, .s 25 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.f ⟨15, 0, 0, 0, 0, 0, 0, 0, 0⟩, .s 0 0, .f ⟨15, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 0 0], [.f ⟨15, 1, 0, 0, 0, 0, 0, 0, 0⟩, .s 1 0, .f ⟨15, 1, 0, 1, 1, 0, 0, 0, 0⟩, .s 1 0]], [.s 15 1, .s 15 1, .s 15 1, .s 15 1]⟩,
    ⟨1, -2, 2, 23, [[.f ⟨14, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 14, 1, 0, 1, 0, 0, 0, 0⟩, .s 26 0, .s 26 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.f ⟨13, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 12, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 12, 0, 1, 0, 0, 0, 0, 0⟩, .s 24 0], [.f ⟨15, 2, 0, 0, 0, 0, 0, 0, 0⟩, .s 2 0, .f ⟨15, 2, 0, 1, 1, 0, 0, 0, 0⟩, .s 2 0]], [.f ⟨13, 12, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨14, 12, 1, 0, 0, 0, 0, 0, 2⟩, .f ⟨15, 12, 0, 1, 0, 0, 0, 0, 2⟩, .s 24 2]⟩,
    ⟨1, -2, 3, 32, [[.f ⟨14, 15, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 15, 1, 0, 1, 0, 0, 0, 0⟩, .s 27 0, .s 27 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.f ⟨15, 3, 0, 0, 0, 0, 0, 0, 0⟩, .s 3 0, .f ⟨15, 3, 0, 1, 1, 0, 0, 0, 0⟩, .s 3 0]], [.s 17 1, .s 17 1, .s 17 1, .s 17 1]⟩,
    ⟨1, -2, 4, 24, [[.f ⟨14, 16, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 16, 1, 0, 1, 0, 0, 0, 0⟩, .s 28 0, .s 28 0], [.f ⟨14, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 19, 1, 0, 1, 0, 0, 0, 0⟩, .s 31 0, .s 31 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.f ⟨15, 4, 0, 0, 0, 0, 0, 0, 0⟩, .s 4 0, .f ⟨15, 4, 0, 1, 1, 0, 0, 0, 0⟩, .s 4 0]], [.s 14 1, .s 14 1, .s 14 1, .s 14 1]⟩,
    ⟨1, -2, 5, 31, [[.f ⟨14, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 17, 1, 0, 1, 0, 0, 0, 0⟩, .s 29 0, .s 29 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.f ⟨15, 5, 0, 0, 0, 0, 0, 0, 0⟩, .s 5 0, .f ⟨15, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 5 0], [.f ⟨15, 6, 0, 0, 0, 0, 0, 0, 0⟩, .s 6 0, .f ⟨15, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 6 0]], [.s 18 2, .s 18 2, .s 18 2, .s 18 2]⟩,
    ⟨1, -2, 6, 30, [[.f ⟨14, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 17, 1, 0, 1, 0, 0, 0, 0⟩, .s 29 0, .s 29 0], [.f ⟨14, 18, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 18, 1, 0, 1, 0, 0, 0, 0⟩, .s 30 0, .s 30 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.f ⟨15, 6, 0, 0, 0, 0, 0, 0, 0⟩, .s 6 0, .f ⟨15, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 6 0]], [.s 20 1, .s 20 1, .s 20 1, .s 20 1]⟩,
    ⟨1, -2, 7, 25, [[.f ⟨14, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 19, 1, 0, 1, 0, 0, 0, 0⟩, .s 31 0, .s 31 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.f ⟨15, 4, 0, 0, 0, 0, 0, 0, 0⟩, .s 4 0, .f ⟨15, 4, 0, 1, 1, 0, 0, 0, 0⟩, .s 4 0], [.f ⟨15, 7, 0, 0, 0, 0, 0, 0, 0⟩, .s 7 0, .f ⟨15, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 7 0]], [.s 16 3, .s 16 3, .s 16 3, .s 16 3]⟩,
    ⟨1, -2, 8, 29, [[.f ⟨14, 20, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 20, 1, 0, 1, 0, 0, 0, 0⟩, .s 32 0, .s 32 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.f ⟨15, 8, 0, 0, 0, 0, 0, 0, 0⟩, .s 8 0, .f ⟨15, 8, 0, 1, 1, 0, 0, 0, 0⟩, .s 8 0]], [.s 22 2, .s 22 2, .s 22 2, .s 22 2]⟩,
    ⟨1, -2, 9, 26, [[.f ⟨14, 21, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 21, 1, 0, 1, 0, 0, 0, 0⟩, .s 33 0, .s 33 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.f ⟨15, 9, 0, 0, 0, 0, 0, 0, 0⟩, .s 9 0, .f ⟨15, 9, 0, 1, 1, 0, 0, 0, 0⟩, .s 9 0]], [.s 19 2, .s 19 2, .s 19 2, .s 19 2]⟩,
    ⟨1, -2, 10, 28, [[.f ⟨14, 22, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 22, 1, 0, 1, 0, 0, 0, 0⟩, .s 34 0, .s 34 0], [.f ⟨14, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 23, 1, 0, 1, 0, 0, 0, 0⟩, .s 35 0, .s 35 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.f ⟨15, 10, 0, 0, 0, 0, 0, 0, 0⟩, .s 10 0, .f ⟨15, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 10 0]], [.f ⟨14, 23, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨14, 23, 1, 0, 1, 0, 0, 0, 3⟩, .s 35 3, .s 35 3]⟩,
    ⟨1, -2, 11, 27, [[.f ⟨14, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨14, 23, 1, 0, 1, 0, 0, 0, 0⟩, .s 35 0, .s 35 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.f ⟨15, 10, 0, 0, 0, 0, 0, 0, 0⟩, .s 10 0, .f ⟨15, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 10 0], [.f ⟨15, 11, 0, 0, 0, 0, 0, 0, 0⟩, .s 11 0, .f ⟨15, 11, 0, 1, 1, 0, 0, 0, 0⟩, .s 11 0]], [.s 21 2, .s 21 2, .s 21 2, .s 21 2]⟩,
    ⟨2, -3, 0, 46, [[.s 0 0, .s 0 0, .s 0 0, .s 0 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0]], [.s 1 2, .s 1 2, .s 1 2, .s 1 2]⟩,
    ⟨2, -3, 1, 45, [[.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0]], [.s 27 1, .s 27 1, .s 27 1, .s 27 1]⟩,
    ⟨2, -3, 2, 35, [[.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.f ⟨15, 0, 0, 0, 0, 0, 0, 0, 0⟩, .s 0 0, .f ⟨15, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 0 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0]], [.f ⟨15, 0, 0, 0, 0, 0, 0, 0, 2⟩, .s 0 2, .f ⟨15, 0, 0, 1, 1, 0, 0, 0, 2⟩, .s 0 2]⟩,
    ⟨2, -3, 3, 44, [[.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0]], [.s 29 1, .s 29 1, .s 29 1, .s 29 1]⟩,
    ⟨2, -3, 4, 36, [[.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0]], [.s 26 1, .s 26 1, .s 26 1, .s 26 1]⟩,
    ⟨2, -3, 5, 43, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.s 30 2, .s 30 2, .s 30 2, .s 30 2]⟩,
    ⟨2, -3, 6, 42, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.s 32 1, .s 32 1, .s 32 1, .s 32 1]⟩,
    ⟨2, -3, 7, 37, [[.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0]], [.s 28 3, .s 28 3, .s 28 3, .s 28 3]⟩,
    ⟨2, -3, 8, 41, [[.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0]], [.s 34 2, .s 34 2, .s 34 2, .s 34 2]⟩,
    ⟨2, -3, 9, 38, [[.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0]], [.s 31 2, .s 31 2, .s 31 2, .s 31 2]⟩,
    ⟨2, -3, 10, 40, [[.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0]], [.s 11 3, .s 11 3, .s 11 3, .s 11 3]⟩,
    ⟨2, -3, 11, 39, [[.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0]], [.s 33 2, .s 33 2, .s 33 2, .s 33 2]⟩]⟩,
  ⟨1, 2, -1, 0, 0, [(0, -12, 3), (1, 2, 1), (-1, -2, -2)], 0, -12, 3, 12, 0, 0, 0, 0,
   [⟨3, -1, 0, 22, [[.f ⟨3, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨3, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 1, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨15, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨15, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.s 12 0, .s 12 0]], [.f ⟨3, 1, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨4, 1, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨3, -1, 1, 21, [[.f ⟨3, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 1, 1, 0, 0, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 12 0, .s 12 0], [.s 13 0, .s 13 0]], [.s 3 1, .s 3 1]⟩,
    ⟨3, -1, 2, 12, [[.f ⟨3, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.f ⟨6, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.s 14 0, .s 14 0]], [.f ⟨3, 2, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 2, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, -1, 3, 20, [[.f ⟨3, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 3, 1, 0, 0, 0, 0, 0, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.s 15 0, .s 15 0]], [.s 5 1, .s 5 1]⟩,
    ⟨3, -1, 4, 13, [[.f ⟨3, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨3, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.s 16 0, .s 16 0]], [.f ⟨3, 4, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 4, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, -1, 5, 19, [[.f ⟨3, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 18 0, .s 18 0]], [.s 6 2, .s 6 2]⟩,
    ⟨3, -1, 6, 18, [[.f ⟨3, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨3, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.s 18 0, .s 18 0]], [.s 8 1, .s 8 1]⟩,
    ⟨3, -1, 7, 14, [[.f ⟨3, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.s 16 0, .s 16 0], [.s 19 0, .s 19 0]], [.f ⟨3, 7, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 7, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, -1, 8, 17, [[.f ⟨3, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 8, 1, 0, 0, 0, 0, 0, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.s 20 0, .s 20 0]], [.s 10 2, .s 10 2]⟩,
    ⟨3, -1, 9, 15, [[.f ⟨3, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 9, 1, 0, 0, 0, 0, 0, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.s 21 0, .s 21 0]], [.f ⟨3, 9, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 9, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, -1, 10, 16, [[.f ⟨3, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 10, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨3, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 11, 1, 0, 0, 0, 0, 0, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.s 22 0, .s 22 0]], [.f ⟨3, 11, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨4, 11, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨3, -1, 11, 16, [[.f ⟨3, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 11, 1, 0, 0, 0, 0, 0, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.s 22 0, .s 22 0], [.s 23 0, .s 23 0]], [.f ⟨3, 11, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨4, 11, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨4, -1, 0, 22, [[.s 0 0, .s 0 0], [.s 1 0, .s 1 0], [.f ⟨4, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨4, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨18, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 1 2, .s 1 2]⟩,
    ⟨4, -1, 1, 22, [[.s 1 0, .s 1 0], [.s 15 0, .s 15 0], [.f ⟨18, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨18, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 1 3, .s 1 3]⟩,
    ⟨4, -1, 2, 13, [[.s 2 0, .s 2 0], [.s 16 0, .s 16 0], [.f ⟨6, 24, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 12, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨18, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 2 3, .s 2 3]⟩,
    ⟨4, -1, 3, 21, [[.s 3 0, .s 3 0], [.s 13 0, .s 13 0], [.s 17 0, .s 17 0], [.f ⟨18, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 3, .s 3 3]⟩,
    ⟨4, -1, 4, 14, [[.s 4 0, .s 4 0], [.s 7 0, .s 7 0], [.s 14 0, .s 14 0], [.s 19 0, .s 19 0], [.f ⟨18, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 4 4, .s 4 4]⟩,
    ⟨4, -1, 5, 20, [[.s 5 0, .s 5 0], [.s 15 0, .s 15 0], [.s 18 0, .s 18 0], [.f ⟨18, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨18, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 3, .s 5 3]⟩,
    ⟨4, -1, 6, 19, [[.s 5 0, .s 5 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 20 0, .s 20 0], [.f ⟨18, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 6 4, .s 6 4]⟩,
    ⟨4, -1, 7, 15, [[.s 7 0, .s 7 0], [.s 16 0, .s 16 0], [.s 21 0, .s 21 0], [.f ⟨18, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨18, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 7, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 4, .s 7 4]⟩,
    ⟨4, -1, 8, 18, [[.s 8 0, .s 8 0], [.s 18 0, .s 18 0], [.s 22 0, .s 22 0], [.f ⟨18, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 8 3, .s 8 3]⟩,
    ⟨4, -1, 9, 16, [[.s 9 0, .s 9 0], [.s 19 0, .s 19 0], [.s 23 0, .s 23 0], [.f ⟨18, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 9 3, .s 9 3]⟩,
    ⟨4, -1, 10, 17, [[.s 10 0, .s 10 0], [.s 11 0, .s 11 0], [.s 20 0, .s 20 0], [.s 23 0, .s 23 0], [.f ⟨18, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 10 4, .s 10 4]⟩,
    ⟨4, -1, 11, 17, [[.s 11 0, .s 11 0], [.s 21 0, .s 21 0], [.s 22 0, .s 22 0], [.f ⟨18, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨18, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨18, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 11 4, .s 11 4]⟩]⟩,
  ⟨2, 2, -1, 12, 0, [(0, -12, 3), (1, 2, 3)], 0, -12, 3, 12, 1, 2, 3, 12,
   [⟨5, -1, 0, 23, [[.f ⟨17, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 12, 1, 0, 1, 0, 0, 0, 0⟩, .s 132 0, .s 132 0], [.f ⟨17, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 13, 1, 0, 1, 0, 0, 0, 0⟩, .s 133 0, .s 133 0], [.f ⟨17, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 2, 1, 0, 2, 0, 0, 0, 0⟩, .s 122 0, .s 122 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0]], [.f ⟨17, 12, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 12, 1, 0, 1, 0, 0, 0, 3⟩, .s 132 3, .s 132 3]⟩,
    ⟨5, -1, 1, 23, [[.f ⟨17, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 13, 1, 0, 1, 0, 0, 0, 0⟩, .s 133 0, .s 133 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0]], [.f ⟨17, 13, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 13, 1, 0, 1, 0, 0, 0, 3⟩, .s 133 3, .s 133 3]⟩,
    ⟨5, -1, 2, 14, [[.f ⟨17, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 14, 1, 0, 1, 0, 0, 0, 0⟩, .s 134 0, .s 134 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.f ⟨6, 36, 0, 0, 0, 0, 0, 0, 0⟩, .s 24 0, .f ⟨6, 36, 0, 1, 1, 0, 0, 0, 0⟩, .s 24 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0]], [.f ⟨17, 14, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 14, 1, 0, 1, 0, 0, 0, 3⟩, .s 134 3, .s 134 3]⟩,
    ⟨5, -1, 3, 22, [[.f ⟨17, 15, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 15, 1, 0, 1, 0, 0, 0, 0⟩, .s 135 0, .s 135 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0]], [.f ⟨17, 15, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 15, 1, 0, 1, 0, 0, 0, 3⟩, .s 135 3, .s 135 3]⟩,
    ⟨5, -1, 4, 15, [[.f ⟨17, 16, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 16, 1, 0, 1, 0, 0, 0, 0⟩, .s 136 0, .s 136 0], [.f ⟨17, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 19, 1, 0, 1, 0, 0, 0, 0⟩, .s 139 0, .s 139 0], [.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0]], [.f ⟨17, 16, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨17, 16, 1, 0, 1, 0, 0, 0, 4⟩, .s 136 4, .s 136 4]⟩,
    ⟨5, -1, 5, 21, [[.f ⟨17, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 17, 1, 0, 1, 0, 0, 0, 0⟩, .s 137 0, .s 137 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.f ⟨17, 17, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 17, 1, 0, 1, 0, 0, 0, 3⟩, .s 137 3, .s 137 3]⟩,
    ⟨5, -1, 6, 20, [[.f ⟨17, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 17, 1, 0, 1, 0, 0, 0, 0⟩, .s 137 0, .s 137 0], [.f ⟨17, 18, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 18, 1, 0, 1, 0, 0, 0, 0⟩, .s 138 0, .s 138 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.f ⟨17, 18, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨17, 18, 1, 0, 1, 0, 0, 0, 4⟩, .s 138 4, .s 138 4]⟩,
    ⟨5, -1, 7, 16, [[.f ⟨17, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 19, 1, 0, 1, 0, 0, 0, 0⟩, .s 139 0, .s 139 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0]], [.f ⟨17, 19, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨17, 19, 1, 0, 1, 0, 0, 0, 4⟩, .s 139 4, .s 139 4]⟩,
    ⟨5, -1, 8, 19, [[.f ⟨17, 20, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 20, 1, 0, 1, 0, 0, 0, 0⟩, .s 140 0, .s 140 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0]], [.f ⟨17, 20, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 20, 1, 0, 1, 0, 0, 0, 3⟩, .s 140 3, .s 140 3]⟩,
    ⟨5, -1, 9, 17, [[.f ⟨17, 21, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 21, 1, 0, 1, 0, 0, 0, 0⟩, .s 141 0, .s 141 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0]], [.f ⟨17, 21, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨17, 21, 1, 0, 1, 0, 0, 0, 3⟩, .s 141 3, .s 141 3]⟩,
    ⟨5, -1, 10, 18, [[.f ⟨17, 22, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 22, 1, 0, 1, 0, 0, 0, 0⟩, .s 142 0, .s 142 0], [.f ⟨17, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 23, 1, 0, 1, 0, 0, 0, 0⟩, .s 143 0, .s 143 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0]], [.f ⟨17, 22, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨17, 22, 1, 0, 1, 0, 0, 0, 4⟩, .s 142 4, .s 142 4]⟩,
    ⟨5, -1, 11, 18, [[.f ⟨17, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨17, 23, 1, 0, 1, 0, 0, 0, 0⟩, .s 143 0, .s 143 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0]], [.f ⟨17, 23, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨17, 23, 1, 0, 1, 0, 0, 0, 4⟩, .s 143 4, .s 143 4]⟩,
    ⟨6, -1, 0, 24, [[.s 0 0, .s 0 0, .s 0 0, .s 0 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.f ⟨17, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨17, 14, 1, 0, 2, 0, 0, 0, 0⟩, .s 134 0, .s 134 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0]], [.s 0 3, .s 0 3, .s 0 3, .s 0 3]⟩,
    ⟨6, -1, 1, 24, [[.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0]], [.s 1 3, .s 1 3, .s 1 3, .s 1 3]⟩,
    ⟨6, -1, 2, 15, [[.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.f ⟨6, 48, 0, 0, 0, 0, 0, 0, 0⟩, .s 36 0, .f ⟨6, 48, 0, 1, 1, 0, 0, 0, 0⟩, .s 36 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0]], [.s 2 3, .s 2 3, .s 2 3, .s 2 3]⟩,
    ⟨6, -1, 3, 23, [[.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0]], [.s 3 3, .s 3 3, .s 3 3, .s 3 3]⟩,
    ⟨6, -1, 4, 16, [[.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0]], [.s 4 4, .s 4 4, .s 4 4, .s 4 4]⟩,
    ⟨6, -1, 5, 22, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 5 3, .s 5 3, .s 5 3, .s 5 3]⟩,
    ⟨6, -1, 6, 21, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 6 4, .s 6 4, .s 6 4, .s 6 4]⟩,
    ⟨6, -1, 7, 17, [[.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0]], [.s 7 4, .s 7 4, .s 7 4, .s 7 4]⟩,
    ⟨6, -1, 8, 20, [[.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0]], [.s 8 3, .s 8 3, .s 8 3, .s 8 3]⟩,
    ⟨6, -1, 9, 18, [[.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0]], [.s 9 3, .s 9 3, .s 9 3, .s 9 3]⟩,
    ⟨6, -1, 10, 19, [[.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0]], [.s 10 4, .s 10 4, .s 10 4, .s 10 4]⟩,
    ⟨6, -1, 11, 19, [[.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0]], [.s 11 4, .s 11 4, .s 11 4, .s 11 4]⟩,
    ⟨7, -1, 0, 25, [[.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 36 0, .s 36 0, .s 36 0, .s 36 0]], [.s 12 3, .s 12 3, .s 12 3, .s 12 3]⟩,
    ⟨7, -1, 1, 25, [[.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 36 0, .s 36 0, .s 36 0, .s 36 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0]], [.s 13 3, .s 13 3, .s 13 3, .s 13 3]⟩,
    ⟨7, -1, 2, 16, [[.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.f ⟨6, 60, 0, 0, 0, 0, 0, 0, 0⟩, .s 48 0, .f ⟨6, 60, 0, 1, 1, 0, 0, 0, 0⟩, .s 48 0], [.s 38 0, .s 38 0, .s 38 0, .s 38 0]], [.s 14 3, .s 14 3, .s 14 3, .s 14 3]⟩,
    ⟨7, -1, 3, 24, [[.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0]], [.s 15 3, .s 15 3, .s 15 3, .s 15 3]⟩,
    ⟨7, -1, 4, 17, [[.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0]], [.s 16 4, .s 16 4, .s 16 4, .s 16 4]⟩,
    ⟨7, -1, 5, 23, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0]], [.s 17 3, .s 17 3, .s 17 3, .s 17 3]⟩,
    ⟨7, -1, 6, 22, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0]], [.s 18 4, .s 18 4, .s 18 4, .s 18 4]⟩,
    ⟨7, -1, 7, 18, [[.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0]], [.s 19 4, .s 19 4, .s 19 4, .s 19 4]⟩,
    ⟨7, -1, 8, 21, [[.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0]], [.s 20 3, .s 20 3, .s 20 3, .s 20 3]⟩,
    ⟨7, -1, 9, 19, [[.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0]], [.s 21 3, .s 21 3, .s 21 3, .s 21 3]⟩,
    ⟨7, -1, 10, 20, [[.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0]], [.s 22 4, .s 22 4, .s 22 4, .s 22 4]⟩,
    ⟨7, -1, 11, 20, [[.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0]], [.s 23 4, .s 23 4, .s 23 4, .s 23 4]⟩,
    ⟨8, -1, 0, 26, [[.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 48 0, .s 48 0, .s 48 0, .s 48 0]], [.s 24 3, .s 24 3, .s 24 3, .s 24 3]⟩,
    ⟨8, -1, 1, 26, [[.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 48 0, .s 48 0, .s 48 0, .s 48 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0]], [.s 25 3, .s 25 3, .s 25 3, .s 25 3]⟩,
    ⟨8, -1, 2, 17, [[.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.f ⟨6, 72, 0, 0, 0, 0, 0, 0, 0⟩, .s 60 0, .f ⟨6, 72, 0, 1, 1, 0, 0, 0, 0⟩, .s 60 0], [.s 50 0, .s 50 0, .s 50 0, .s 50 0]], [.s 26 3, .s 26 3, .s 26 3, .s 26 3]⟩,
    ⟨8, -1, 3, 25, [[.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0]], [.s 27 3, .s 27 3, .s 27 3, .s 27 3]⟩,
    ⟨8, -1, 4, 18, [[.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 38 0, .s 38 0, .s 38 0, .s 38 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0]], [.s 28 4, .s 28 4, .s 28 4, .s 28 4]⟩,
    ⟨8, -1, 5, 24, [[.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0]], [.s 29 3, .s 29 3, .s 29 3, .s 29 3]⟩,
    ⟨8, -1, 6, 23, [[.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0]], [.s 30 4, .s 30 4, .s 30 4, .s 30 4]⟩,
    ⟨8, -1, 7, 19, [[.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0]], [.s 31 4, .s 31 4, .s 31 4, .s 31 4]⟩,
    ⟨8, -1, 8, 22, [[.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0]], [.s 32 3, .s 32 3, .s 32 3, .s 32 3]⟩,
    ⟨8, -1, 9, 20, [[.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0]], [.s 33 3, .s 33 3, .s 33 3, .s 33 3]⟩,
    ⟨8, -1, 10, 21, [[.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0]], [.s 34 4, .s 34 4, .s 34 4, .s 34 4]⟩,
    ⟨8, -1, 11, 21, [[.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0]], [.s 35 4, .s 35 4, .s 35 4, .s 35 4]⟩,
    ⟨9, -1, 0, 27, [[.s 36 0, .s 36 0, .s 36 0, .s 36 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 60 0, .s 60 0, .s 60 0, .s 60 0]], [.s 36 3, .s 36 3, .s 36 3, .s 36 3]⟩,
    ⟨9, -1, 1, 27, [[.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 60 0, .s 60 0, .s 60 0, .s 60 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0]], [.s 37 3, .s 37 3, .s 37 3, .s 37 3]⟩,
    ⟨9, -1, 2, 18, [[.s 38 0, .s 38 0, .s 38 0, .s 38 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.f ⟨6, 84, 0, 0, 0, 0, 0, 0, 0⟩, .s 72 0, .f ⟨6, 84, 0, 1, 1, 0, 0, 0, 0⟩, .s 72 0], [.s 62 0, .s 62 0, .s 62 0, .s 62 0]], [.s 38 3, .s 38 3, .s 38 3, .s 38 3]⟩,
    ⟨9, -1, 3, 26, [[.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0]], [.s 39 3, .s 39 3, .s 39 3, .s 39 3]⟩,
    ⟨9, -1, 4, 19, [[.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 50 0, .s 50 0, .s 50 0, .s 50 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0]], [.s 40 4, .s 40 4, .s 40 4, .s 40 4]⟩,
    ⟨9, -1, 5, 25, [[.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0]], [.s 41 3, .s 41 3, .s 41 3, .s 41 3]⟩,
    ⟨9, -1, 6, 24, [[.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0]], [.s 42 4, .s 42 4, .s 42 4, .s 42 4]⟩,
    ⟨9, -1, 7, 20, [[.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0]], [.s 43 4, .s 43 4, .s 43 4, .s 43 4]⟩,
    ⟨9, -1, 8, 23, [[.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0]], [.s 44 3, .s 44 3, .s 44 3, .s 44 3]⟩,
    ⟨9, -1, 9, 21, [[.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0]], [.s 45 3, .s 45 3, .s 45 3, .s 45 3]⟩,
    ⟨9, -1, 10, 22, [[.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0]], [.s 46 4, .s 46 4, .s 46 4, .s 46 4]⟩,
    ⟨9, -1, 11, 22, [[.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0]], [.s 47 4, .s 47 4, .s 47 4, .s 47 4]⟩,
    ⟨10, -1, 0, 28, [[.s 48 0, .s 48 0, .s 48 0, .s 48 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.s 38 0, .s 38 0, .s 38 0, .s 38 0], [.s 72 0, .s 72 0, .s 72 0, .s 72 0]], [.s 48 3, .s 48 3, .s 48 3, .s 48 3]⟩,
    ⟨10, -1, 1, 28, [[.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 72 0, .s 72 0, .s 72 0, .s 72 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0]], [.s 49 3, .s 49 3, .s 49 3, .s 49 3]⟩,
    ⟨10, -1, 2, 19, [[.s 50 0, .s 50 0, .s 50 0, .s 50 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.f ⟨6, 96, 0, 0, 0, 0, 0, 0, 0⟩, .s 84 0, .f ⟨6, 96, 0, 1, 1, 0, 0, 0, 0⟩, .s 84 0], [.s 74 0, .s 74 0, .s 74 0, .s 74 0]], [.s 50 3, .s 50 3, .s 50 3, .s 50 3]⟩,
    ⟨10, -1, 3, 27, [[.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0]], [.s 51 3, .s 51 3, .s 51 3, .s 51 3]⟩,
    ⟨10, -1, 4, 20, [[.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 62 0, .s 62 0, .s 62 0, .s 62 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0]], [.s 52 4, .s 52 4, .s 52 4, .s 52 4]⟩,
    ⟨10, -1, 5, 26, [[.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0]], [.s 53 3, .s 53 3, .s 53 3, .s 53 3]⟩,
    ⟨10, -1, 6, 25, [[.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0]], [.s 54 4, .s 54 4, .s 54 4, .s 54 4]⟩,
    ⟨10, -1, 7, 21, [[.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0]], [.s 55 4, .s 55 4, .s 55 4, .s 55 4]⟩,
    ⟨10, -1, 8, 24, [[.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0]], [.s 56 3, .s 56 3, .s 56 3, .s 56 3]⟩,
    ⟨10, -1, 9, 22, [[.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0]], [.s 57 3, .s 57 3, .s 57 3, .s 57 3]⟩,
    ⟨10, -1, 10, 23, [[.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0]], [.s 58 4, .s 58 4, .s 58 4, .s 58 4]⟩,
    ⟨10, -1, 11, 23, [[.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0]], [.s 59 4, .s 59 4, .s 59 4, .s 59 4]⟩,
    ⟨11, -1, 0, 29, [[.s 60 0, .s 60 0, .s 60 0, .s 60 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.s 50 0, .s 50 0, .s 50 0, .s 50 0], [.s 84 0, .s 84 0, .s 84 0, .s 84 0]], [.s 60 3, .s 60 3, .s 60 3, .s 60 3]⟩,
    ⟨11, -1, 1, 29, [[.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 84 0, .s 84 0, .s 84 0, .s 84 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0]], [.s 61 3, .s 61 3, .s 61 3, .s 61 3]⟩,
    ⟨11, -1, 2, 20, [[.s 62 0, .s 62 0, .s 62 0, .s 62 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.f ⟨6, 108, 0, 0, 0, 0, 0, 0, 0⟩, .s 96 0, .f ⟨6, 108, 0, 1, 1, 0, 0, 0, 0⟩, .s 96 0], [.s 86 0, .s 86 0, .s 86 0, .s 86 0]], [.s 62 3, .s 62 3, .s 62 3, .s 62 3]⟩,
    ⟨11, -1, 3, 28, [[.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0]], [.s 63 3, .s 63 3, .s 63 3, .s 63 3]⟩,
    ⟨11, -1, 4, 21, [[.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 74 0, .s 74 0, .s 74 0, .s 74 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0]], [.s 64 4, .s 64 4, .s 64 4, .s 64 4]⟩,
    ⟨11, -1, 5, 27, [[.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0]], [.s 65 3, .s 65 3, .s 65 3, .s 65 3]⟩,
    ⟨11, -1, 6, 26, [[.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0]], [.s 66 4, .s 66 4, .s 66 4, .s 66 4]⟩,
    ⟨11, -1, 7, 22, [[.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0]], [.s 67 4, .s 67 4, .s 67 4, .s 67 4]⟩,
    ⟨11, -1, 8, 25, [[.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0]], [.s 68 3, .s 68 3, .s 68 3, .s 68 3]⟩,
    ⟨11, -1, 9, 23, [[.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0]], [.s 69 3, .s 69 3, .s 69 3, .s 69 3]⟩,
    ⟨11, -1, 10, 24, [[.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0]], [.s 70 4, .s 70 4, .s 70 4, .s 70 4]⟩,
    ⟨11, -1, 11, 24, [[.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0]], [.s 71 4, .s 71 4, .s 71 4, .s 71 4]⟩,
    ⟨12, -1, 0, 30, [[.s 72 0, .s 72 0, .s 72 0, .s 72 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.s 62 0, .s 62 0, .s 62 0, .s 62 0], [.s 96 0, .s 96 0, .s 96 0, .s 96 0]], [.s 72 3, .s 72 3, .s 72 3, .s 72 3]⟩,
    ⟨12, -1, 1, 30, [[.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 96 0, .s 96 0, .s 96 0, .s 96 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0]], [.s 73 3, .s 73 3, .s 73 3, .s 73 3]⟩,
    ⟨12, -1, 2, 21, [[.s 74 0, .s 74 0, .s 74 0, .s 74 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.f ⟨6, 120, 0, 0, 0, 0, 0, 0, 0⟩, .s 108 0, .f ⟨6, 120, 0, 1, 1, 0, 0, 0, 0⟩, .s 108 0], [.s 98 0, .s 98 0, .s 98 0, .s 98 0]], [.s 74 3, .s 74 3, .s 74 3, .s 74 3]⟩,
    ⟨12, -1, 3, 29, [[.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0]], [.s 75 3, .s 75 3, .s 75 3, .s 75 3]⟩,
    ⟨12, -1, 4, 22, [[.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 86 0, .s 86 0, .s 86 0, .s 86 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0]], [.s 76 4, .s 76 4, .s 76 4, .s 76 4]⟩,
    ⟨12, -1, 5, 28, [[.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0]], [.s 77 3, .s 77 3, .s 77 3, .s 77 3]⟩,
    ⟨12, -1, 6, 27, [[.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0]], [.s 78 4, .s 78 4, .s 78 4, .s 78 4]⟩,
    ⟨12, -1, 7, 23, [[.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0]], [.s 79 4, .s 79 4, .s 79 4, .s 79 4]⟩,
    ⟨12, -1, 8, 26, [[.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0]], [.s 80 3, .s 80 3, .s 80 3, .s 80 3]⟩,
    ⟨12, -1, 9, 24, [[.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0]], [.s 81 3, .s 81 3, .s 81 3, .s 81 3]⟩,
    ⟨12, -1, 10, 25, [[.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0]], [.s 82 4, .s 82 4, .s 82 4, .s 82 4]⟩,
    ⟨12, -1, 11, 25, [[.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0]], [.s 83 4, .s 83 4, .s 83 4, .s 83 4]⟩,
    ⟨13, -1, 0, 31, [[.s 84 0, .s 84 0, .s 84 0, .s 84 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.s 74 0, .s 74 0, .s 74 0, .s 74 0], [.s 108 0, .s 108 0, .s 108 0, .s 108 0]], [.s 84 3, .s 84 3, .s 84 3, .s 84 3]⟩,
    ⟨13, -1, 1, 31, [[.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 108 0, .s 108 0, .s 108 0, .s 108 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0]], [.s 85 3, .s 85 3, .s 85 3, .s 85 3]⟩,
    ⟨13, -1, 2, 22, [[.s 86 0, .s 86 0, .s 86 0, .s 86 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.f ⟨6, 132, 0, 0, 0, 0, 0, 0, 0⟩, .s 120 0, .f ⟨6, 132, 0, 1, 1, 0, 0, 0, 0⟩, .s 120 0], [.s 110 0, .s 110 0, .s 110 0, .s 110 0]], [.s 86 3, .s 86 3, .s 86 3, .s 86 3]⟩,
    ⟨13, -1, 3, 30, [[.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0]], [.s 87 3, .s 87 3, .s 87 3, .s 87 3]⟩,
    ⟨13, -1, 4, 23, [[.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 98 0, .s 98 0, .s 98 0, .s 98 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0]], [.s 88 4, .s 88 4, .s 88 4, .s 88 4]⟩,
    ⟨13, -1, 5, 29, [[.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0]], [.s 89 3, .s 89 3, .s 89 3, .s 89 3]⟩,
    ⟨13, -1, 6, 28, [[.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0]], [.s 90 4, .s 90 4, .s 90 4, .s 90 4]⟩,
    ⟨13, -1, 7, 24, [[.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0]], [.s 91 4, .s 91 4, .s 91 4, .s 91 4]⟩,
    ⟨13, -1, 8, 27, [[.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0]], [.s 92 3, .s 92 3, .s 92 3, .s 92 3]⟩,
    ⟨13, -1, 9, 25, [[.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0]], [.s 93 3, .s 93 3, .s 93 3, .s 93 3]⟩,
    ⟨13, -1, 10, 26, [[.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0]], [.s 94 4, .s 94 4, .s 94 4, .s 94 4]⟩,
    ⟨13, -1, 11, 26, [[.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0]], [.s 95 4, .s 95 4, .s 95 4, .s 95 4]⟩,
    ⟨14, -1, 0, 32, [[.s 96 0, .s 96 0, .s 96 0, .s 96 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.s 86 0, .s 86 0, .s 86 0, .s 86 0], [.s 120 0, .s 120 0, .s 120 0, .s 120 0]], [.s 96 3, .s 96 3, .s 96 3, .s 96 3]⟩,
    ⟨14, -1, 1, 32, [[.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 120 0, .s 120 0, .s 120 0, .s 120 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0]], [.s 97 3, .s 97 3, .s 97 3, .s 97 3]⟩,
    ⟨14, -1, 2, 23, [[.s 98 0, .s 98 0, .s 98 0, .s 98 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.f ⟨6, 0, 0, 0, 1, 0, 0, 0, 0⟩, .s 132 0, .f ⟨6, 0, 0, 1, 2, 0, 0, 0, 0⟩, .s 132 0], [.s 122 0, .s 122 0, .s 122 0, .s 122 0]], [.s 98 3, .s 98 3, .s 98 3, .s 98 3]⟩,
    ⟨14, -1, 3, 31, [[.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0]], [.s 99 3, .s 99 3, .s 99 3, .s 99 3]⟩,
    ⟨14, -1, 4, 24, [[.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 110 0, .s 110 0, .s 110 0, .s 110 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0]], [.s 100 4, .s 100 4, .s 100 4, .s 100 4]⟩,
    ⟨14, -1, 5, 30, [[.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0]], [.s 101 3, .s 101 3, .s 101 3, .s 101 3]⟩,
    ⟨14, -1, 6, 29, [[.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0]], [.s 102 4, .s 102 4, .s 102 4, .s 102 4]⟩,
    ⟨14, -1, 7, 25, [[.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0]], [.s 103 4, .s 103 4, .s 103 4, .s 103 4]⟩,
    ⟨14, -1, 8, 28, [[.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0]], [.s 104 3, .s 104 3, .s 104 3, .s 104 3]⟩,
    ⟨14, -1, 9, 26, [[.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0]], [.s 105 3, .s 105 3, .s 105 3, .s 105 3]⟩,
    ⟨14, -1, 10, 27, [[.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0]], [.s 106 4, .s 106 4, .s 106 4, .s 106 4]⟩,
    ⟨14, -1, 11, 27, [[.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0]], [.s 107 4, .s 107 4, .s 107 4, .s 107 4]⟩,
    ⟨15, -1, 0, 33, [[.s 108 0, .s 108 0, .s 108 0, .s 108 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.s 98 0, .s 98 0, .s 98 0, .s 98 0], [.s 132 0, .s 132 0, .s 132 0, .s 132 0]], [.s 108 3, .s 108 3, .s 108 3, .s 108 3]⟩,
    ⟨15, -1, 1, 33, [[.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 132 0, .s 132 0, .s 132 0, .s 132 0], [.s 133 0, .s 133 0, .s 133 0, .s 133 0]], [.s 109 3, .s 109 3, .s 109 3, .s 109 3]⟩,
    ⟨15, -1, 2, 24, [[.s 110 0, .s 110 0, .s 110 0, .s 110 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.f ⟨6, 12, 0, 0, 1, 0, 0, 0, 0⟩, .s 0 0, .f ⟨6, 12, 0, 1, 2, 0, 0, 0, 0⟩, .s 0 0], [.s 134 0, .s 134 0, .s 134 0, .s 134 0]], [.s 110 3, .s 110 3, .s 110 3, .s 110 3]⟩,
    ⟨15, -1, 3, 32, [[.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0]], [.s 111 3, .s 111 3, .s 111 3, .s 111 3]⟩,
    ⟨15, -1, 4, 25, [[.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 122 0, .s 122 0, .s 122 0, .s 122 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0]], [.s 112 4, .s 112 4, .s 112 4, .s 112 4]⟩,
    ⟨15, -1, 5, 31, [[.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0]], [.s 113 3, .s 113 3, .s 113 3, .s 113 3]⟩,
    ⟨15, -1, 6, 30, [[.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0]], [.s 114 4, .s 114 4, .s 114 4, .s 114 4]⟩,
    ⟨15, -1, 7, 26, [[.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0]], [.s 115 4, .s 115 4, .s 115 4, .s 115 4]⟩,
    ⟨15, -1, 8, 29, [[.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0]], [.s 116 3, .s 116 3, .s 116 3, .s 116 3]⟩,
    ⟨15, -1, 9, 27, [[.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0]], [.s 117 3, .s 117 3, .s 117 3, .s 117 3]⟩,
    ⟨15, -1, 10, 28, [[.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0]], [.s 118 4, .s 118 4, .s 118 4, .s 118 4]⟩,
    ⟨15, -1, 11, 28, [[.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0]], [.s 119 4, .s 119 4, .s 119 4, .s 119 4]⟩,
    ⟨16, -1, 0, 34, [[.s 120 0, .s 120 0, .s 120 0, .s 120 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.s 110 0, .s 110 0, .s 110 0, .s 110 0], [.s 0 0, .s 0 0, .s 0 0, .s 0 0]], [.s 120 3, .s 120 3, .s 120 3, .s 120 3]⟩,
    ⟨16, -1, 1, 34, [[.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0], [.s 0 0, .s 0 0, .s 0 0, .s 0 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0]], [.s 121 3, .s 121 3, .s 121 3, .s 121 3]⟩,
    ⟨16, -1, 2, 25, [[.s 122 0, .s 122 0, .s 122 0, .s 122 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.f ⟨6, 24, 0, 0, 1, 0, 0, 0, 0⟩, .s 12 0, .f ⟨6, 24, 0, 1, 2, 0, 0, 0, 0⟩, .s 12 0], [.s 2 0, .s 2 0, .s 2 0, .s 2 0]], [.s 122 3, .s 122 3, .s 122 3, .s 122 3]⟩,
    ⟨16, -1, 3, 33, [[.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 133 0, .s 133 0, .s 133 0, .s 133 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0]], [.s 123 3, .s 123 3, .s 123 3, .s 123 3]⟩,
    ⟨16, -1, 4, 26, [[.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 134 0, .s 134 0, .s 134 0, .s 134 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0]], [.s 124 4, .s 124 4, .s 124 4, .s 124 4]⟩,
    ⟨16, -1, 5, 32, [[.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0]], [.s 125 3, .s 125 3, .s 125 3, .s 125 3]⟩,
    ⟨16, -1, 6, 31, [[.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0]], [.s 126 4, .s 126 4, .s 126 4, .s 126 4]⟩,
    ⟨16, -1, 7, 27, [[.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0]], [.s 127 4, .s 127 4, .s 127 4, .s 127 4]⟩,
    ⟨16, -1, 8, 30, [[.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0]], [.s 128 3, .s 128 3, .s 128 3, .s 128 3]⟩,
    ⟨16, -1, 9, 28, [[.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0]], [.s 129 3, .s 129 3, .s 129 3, .s 129 3]⟩,
    ⟨16, -1, 10, 29, [[.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0]], [.s 130 4, .s 130 4, .s 130 4, .s 130 4]⟩,
    ⟨16, -1, 11, 29, [[.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0]], [.s 131 4, .s 131 4, .s 131 4, .s 131 4]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(0, 12, 3), (1, -1, 1), (-1, 1, -2)], 0, 12, 3, 12, 0, 0, 0, 0,
   [⟨2, 1, 0, 4, [[.f ⟨7, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨7, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 1, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨6, 2, 0, 0, 0, 0, 0, 0, 0⟩, .s 14 0], [.s 12 0, .s 12 0]], [.f ⟨7, 0, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 0, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, 1, 1, 6, [[.f ⟨7, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 1, 1, 0, 0, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 12 0, .s 12 0], [.s 13 0, .s 13 0]], [.f ⟨7, 1, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 1, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, 1, 2, 14, [[.f ⟨7, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.f ⟨8, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.s 14 0, .s 14 0]], [.f ⟨7, 2, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 2, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, 1, 3, 7, [[.f ⟨7, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 3, 1, 0, 0, 0, 0, 0, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.s 15 0, .s 15 0]], [.f ⟨7, 3, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 3, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, 1, 4, 13, [[.f ⟨7, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨7, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.s 16 0, .s 16 0]], [.f ⟨7, 4, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨8, 4, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨2, 1, 5, 8, [[.f ⟨7, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 18 0, .s 18 0]], [.f ⟨7, 5, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 5, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, 1, 6, 8, [[.f ⟨7, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨7, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 6, 1, 0, 0, 0, 0, 0, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.s 18 0, .s 18 0]], [.f ⟨7, 5, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨8, 5, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨2, 1, 7, 13, [[.f ⟨7, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 7, 1, 0, 0, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.s 16 0, .s 16 0], [.s 19 0, .s 19 0]], [.f ⟨7, 7, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨8, 7, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨2, 1, 8, 9, [[.f ⟨7, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 8, 1, 0, 0, 0, 0, 0, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.s 20 0, .s 20 0]], [.f ⟨7, 8, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 8, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, 1, 9, 12, [[.f ⟨7, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 9, 1, 0, 0, 0, 0, 0, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.s 21 0, .s 21 0]], [.f ⟨7, 9, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨8, 9, 1, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨2, 1, 10, 10, [[.f ⟨7, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 10, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨7, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 11, 1, 0, 0, 0, 0, 0, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.s 22 0, .s 22 0]], [.f ⟨7, 10, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨8, 10, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨2, 1, 11, 11, [[.f ⟨7, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 11, 1, 0, 0, 0, 0, 0, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.s 22 0, .s 22 0], [.s 23 0, .s 23 0]], [.f ⟨7, 11, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨8, 11, 1, 0, 0, 0, 0, 0, 4⟩]⟩,
    ⟨3, 1, 0, 5, [[.s 0 0, .s 0 0], [.s 1 0, .s 1 0], [.f ⟨6, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 2, 0, 0, 0, 1, 0, 0, 0⟩], [.f ⟨20, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 0, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 0 3, .s 0 3]⟩,
    ⟨3, 1, 1, 7, [[.s 1 0, .s 1 0], [.s 15 0, .s 15 0], [.f ⟨20, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 0, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨20, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 1, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 1 3, .s 1 3]⟩,
    ⟨3, 1, 2, 15, [[.s 2 0, .s 2 0], [.s 16 0, .s 16 0], [.s 0 0, .s 0 0], [.f ⟨20, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 2, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 2 3, .s 2 3]⟩,
    ⟨3, 1, 3, 8, [[.s 3 0, .s 3 0], [.s 13 0, .s 13 0], [.s 17 0, .s 17 0], [.f ⟨20, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 3, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 3 3, .s 3 3]⟩,
    ⟨3, 1, 4, 14, [[.s 4 0, .s 4 0], [.s 7 0, .s 7 0], [.s 14 0, .s 14 0], [.s 19 0, .s 19 0], [.f ⟨20, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 4, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 4 4, .s 4 4]⟩,
    ⟨3, 1, 5, 9, [[.s 5 0, .s 5 0], [.s 15 0, .s 15 0], [.s 18 0, .s 18 0], [.f ⟨20, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 5, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨20, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 6, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 5 3, .s 5 3]⟩,
    ⟨3, 1, 6, 9, [[.s 5 0, .s 5 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 20 0, .s 20 0], [.f ⟨20, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 6, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 5 4, .s 5 4]⟩,
    ⟨3, 1, 7, 14, [[.s 7 0, .s 7 0], [.s 16 0, .s 16 0], [.s 21 0, .s 21 0], [.f ⟨20, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 4, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨20, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 7, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 7 4, .s 7 4]⟩,
    ⟨3, 1, 8, 10, [[.s 8 0, .s 8 0], [.s 18 0, .s 18 0], [.s 22 0, .s 22 0], [.f ⟨20, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 8, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 8 3, .s 8 3]⟩,
    ⟨3, 1, 9, 13, [[.s 9 0, .s 9 0], [.s 19 0, .s 19 0], [.s 23 0, .s 23 0], [.f ⟨20, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 9, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 9 3, .s 9 3]⟩,
    ⟨3, 1, 10, 11, [[.s 10 0, .s 10 0], [.s 11 0, .s 11 0], [.s 20 0, .s 20 0], [.s 23 0, .s 23 0], [.f ⟨20, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 10, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 10 4, .s 10 4]⟩,
    ⟨3, 1, 11, 12, [[.s 11 0, .s 11 0], [.s 21 0, .s 21 0], [.s 22 0, .s 22 0], [.f ⟨20, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 10, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨20, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨20, 11, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 11 4, .s 11 4]⟩]⟩,
  ⟨2, 12, 0, 1, 1, [(1, -1, 3), (0, 12, 3)], 1, -1, 3, 12, 0, 12, 3, 12,
   [⟨4, 1, 0, 6, [[.f ⟨19, 12, 0, 0, 0, 0, 0, 0, 0⟩, .s 132 0, .f ⟨19, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 132 0], [.f ⟨19, 13, 0, 0, 0, 0, 0, 0, 0⟩, .s 133 0, .f ⟨19, 13, 0, 1, 1, 0, 0, 0, 0⟩, .s 133 0], [.f ⟨6, 26, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨6, 26, 1, 0, 1, 0, 0, 0, 0⟩, .s 14 0, .s 14 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0]], [.f ⟨19, 12, 0, 0, 0, 0, 0, 0, 3⟩, .s 132 3, .f ⟨19, 12, 0, 1, 1, 0, 0, 0, 3⟩, .s 132 3]⟩,
    ⟨4, 1, 1, 8, [[.f ⟨19, 13, 0, 0, 0, 0, 0, 0, 0⟩, .s 133 0, .f ⟨19, 13, 0, 1, 1, 0, 0, 0, 0⟩, .s 133 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0]], [.f ⟨19, 13, 0, 0, 0, 0, 0, 0, 3⟩, .s 133 3, .f ⟨19, 13, 0, 1, 1, 0, 0, 0, 3⟩, .s 133 3]⟩,
    ⟨4, 1, 2, 16, [[.f ⟨19, 14, 0, 0, 0, 0, 0, 0, 0⟩, .s 134 0, .f ⟨19, 14, 0, 1, 1, 0, 0, 0, 0⟩, .s 134 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.f ⟨19, 12, 0, 0, 1, 0, 0, 0, 0⟩, .s 132 0, .f ⟨19, 12, 0, 1, 2, 0, 0, 0, 0⟩, .s 132 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0]], [.f ⟨19, 14, 0, 0, 0, 0, 0, 0, 3⟩, .s 134 3, .f ⟨19, 14, 0, 1, 1, 0, 0, 0, 3⟩, .s 134 3]⟩,
    ⟨4, 1, 3, 9, [[.f ⟨19, 15, 0, 0, 0, 0, 0, 0, 0⟩, .s 135 0, .f ⟨19, 15, 0, 1, 1, 0, 0, 0, 0⟩, .s 135 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0]], [.f ⟨19, 15, 0, 0, 0, 0, 0, 0, 3⟩, .s 135 3, .f ⟨19, 15, 0, 1, 1, 0, 0, 0, 3⟩, .s 135 3]⟩,
    ⟨4, 1, 4, 15, [[.f ⟨19, 16, 0, 0, 0, 0, 0, 0, 0⟩, .s 136 0, .f ⟨19, 16, 0, 1, 1, 0, 0, 0, 0⟩, .s 136 0], [.f ⟨19, 19, 0, 0, 0, 0, 0, 0, 0⟩, .s 139 0, .f ⟨19, 19, 0, 1, 1, 0, 0, 0, 0⟩, .s 139 0], [.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0]], [.f ⟨19, 16, 0, 0, 0, 0, 0, 0, 4⟩, .s 136 4, .f ⟨19, 16, 0, 1, 1, 0, 0, 0, 4⟩, .s 136 4]⟩,
    ⟨4, 1, 5, 10, [[.f ⟨19, 17, 0, 0, 0, 0, 0, 0, 0⟩, .s 137 0, .f ⟨19, 17, 0, 1, 1, 0, 0, 0, 0⟩, .s 137 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.f ⟨19, 17, 0, 0, 0, 0, 0, 0, 3⟩, .s 137 3, .f ⟨19, 17, 0, 1, 1, 0, 0, 0, 3⟩, .s 137 3]⟩,
    ⟨4, 1, 6, 10, [[.f ⟨19, 17, 0, 0, 0, 0, 0, 0, 0⟩, .s 137 0, .f ⟨19, 17, 0, 1, 1, 0, 0, 0, 0⟩, .s 137 0], [.f ⟨19, 18, 0, 0, 0, 0, 0, 0, 0⟩, .s 138 0, .f ⟨19, 18, 0, 1, 1, 0, 0, 0, 0⟩, .s 138 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.f ⟨19, 17, 0, 0, 0, 0, 0, 0, 4⟩, .s 137 4, .f ⟨19, 17, 0, 1, 1, 0, 0, 0, 4⟩, .s 137 4]⟩,
    ⟨4, 1, 7, 15, [[.f ⟨19, 19, 0, 0, 0, 0, 0, 0, 0⟩, .s 139 0, .f ⟨19, 19, 0, 1, 1, 0, 0, 0, 0⟩, .s 139 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0]], [.f ⟨19, 19, 0, 0, 0, 0, 0, 0, 4⟩, .s 139 4, .f ⟨19, 19, 0, 1, 1, 0, 0, 0, 4⟩, .s 139 4]⟩,
    ⟨4, 1, 8, 11, [[.f ⟨19, 20, 0, 0, 0, 0, 0, 0, 0⟩, .s 140 0, .f ⟨19, 20, 0, 1, 1, 0, 0, 0, 0⟩, .s 140 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0]], [.f ⟨19, 20, 0, 0, 0, 0, 0, 0, 3⟩, .s 140 3, .f ⟨19, 20, 0, 1, 1, 0, 0, 0, 3⟩, .s 140 3]⟩,
    ⟨4, 1, 9, 14, [[.f ⟨19, 21, 0, 0, 0, 0, 0, 0, 0⟩, .s 141 0, .f ⟨19, 21, 0, 1, 1, 0, 0, 0, 0⟩, .s 141 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0]], [.f ⟨19, 21, 0, 0, 0, 0, 0, 0, 3⟩, .s 141 3, .f ⟨19, 21, 0, 1, 1, 0, 0, 0, 3⟩, .s 141 3]⟩,
    ⟨4, 1, 10, 12, [[.f ⟨19, 22, 0, 0, 0, 0, 0, 0, 0⟩, .s 142 0, .f ⟨19, 22, 0, 1, 1, 0, 0, 0, 0⟩, .s 142 0], [.f ⟨19, 23, 0, 0, 0, 0, 0, 0, 0⟩, .s 143 0, .f ⟨19, 23, 0, 1, 1, 0, 0, 0, 0⟩, .s 143 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0]], [.f ⟨19, 22, 0, 0, 0, 0, 0, 0, 4⟩, .s 142 4, .f ⟨19, 22, 0, 1, 1, 0, 0, 0, 4⟩, .s 142 4]⟩,
    ⟨4, 1, 11, 13, [[.f ⟨19, 23, 0, 0, 0, 0, 0, 0, 0⟩, .s 143 0, .f ⟨19, 23, 0, 1, 1, 0, 0, 0, 0⟩, .s 143 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0]], [.f ⟨19, 23, 0, 0, 0, 0, 0, 0, 4⟩, .s 143 4, .f ⟨19, 23, 0, 1, 1, 0, 0, 0, 4⟩, .s 143 4]⟩,
    ⟨5, 1, 0, 7, [[.s 0 0, .s 0 0, .s 0 0, .s 0 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.f ⟨6, 38, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨6, 38, 1, 0, 1, 0, 0, 0, 0⟩, .s 26 0, .s 26 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0]], [.s 0 3, .s 0 3, .s 0 3, .s 0 3]⟩,
    ⟨5, 1, 1, 9, [[.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0]], [.s 1 3, .s 1 3, .s 1 3, .s 1 3]⟩,
    ⟨5, 1, 2, 17, [[.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 0 0, .s 0 0, .s 0 0, .s 0 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0]], [.s 2 3, .s 2 3, .s 2 3, .s 2 3]⟩,
    ⟨5, 1, 3, 10, [[.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0]], [.s 3 3, .s 3 3, .s 3 3, .s 3 3]⟩,
    ⟨5, 1, 4, 16, [[.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0]], [.s 4 4, .s 4 4, .s 4 4, .s 4 4]⟩,
    ⟨5, 1, 5, 11, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 5 3, .s 5 3, .s 5 3, .s 5 3]⟩,
    ⟨5, 1, 6, 11, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 5 4, .s 5 4, .s 5 4, .s 5 4]⟩,
    ⟨5, 1, 7, 16, [[.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0]], [.s 7 4, .s 7 4, .s 7 4, .s 7 4]⟩,
    ⟨5, 1, 8, 12, [[.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0]], [.s 8 3, .s 8 3, .s 8 3, .s 8 3]⟩,
    ⟨5, 1, 9, 15, [[.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0]], [.s 9 3, .s 9 3, .s 9 3, .s 9 3]⟩,
    ⟨5, 1, 10, 13, [[.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0]], [.s 10 4, .s 10 4, .s 10 4, .s 10 4]⟩,
    ⟨5, 1, 11, 14, [[.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0]], [.s 11 4, .s 11 4, .s 11 4, .s 11 4]⟩,
    ⟨6, 1, 0, 8, [[.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.f ⟨6, 50, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨6, 50, 1, 0, 1, 0, 0, 0, 0⟩, .s 38 0, .s 38 0], [.s 36 0, .s 36 0, .s 36 0, .s 36 0]], [.s 12 3, .s 12 3, .s 12 3, .s 12 3]⟩,
    ⟨6, 1, 1, 10, [[.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 36 0, .s 36 0, .s 36 0, .s 36 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0]], [.s 13 3, .s 13 3, .s 13 3, .s 13 3]⟩,
    ⟨6, 1, 2, 18, [[.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 38 0, .s 38 0, .s 38 0, .s 38 0]], [.s 14 3, .s 14 3, .s 14 3, .s 14 3]⟩,
    ⟨6, 1, 3, 11, [[.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0]], [.s 15 3, .s 15 3, .s 15 3, .s 15 3]⟩,
    ⟨6, 1, 4, 17, [[.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0]], [.s 16 4, .s 16 4, .s 16 4, .s 16 4]⟩,
    ⟨6, 1, 5, 12, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0]], [.s 17 3, .s 17 3, .s 17 3, .s 17 3]⟩,
    ⟨6, 1, 6, 12, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0]], [.s 17 4, .s 17 4, .s 17 4, .s 17 4]⟩,
    ⟨6, 1, 7, 17, [[.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0]], [.s 19 4, .s 19 4, .s 19 4, .s 19 4]⟩,
    ⟨6, 1, 8, 13, [[.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0]], [.s 20 3, .s 20 3, .s 20 3, .s 20 3]⟩,
    ⟨6, 1, 9, 16, [[.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0]], [.s 21 3, .s 21 3, .s 21 3, .s 21 3]⟩,
    ⟨6, 1, 10, 14, [[.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0]], [.s 22 4, .s 22 4, .s 22 4, .s 22 4]⟩,
    ⟨6, 1, 11, 15, [[.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0]], [.s 23 4, .s 23 4, .s 23 4, .s 23 4]⟩,
    ⟨7, 1, 0, 9, [[.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.f ⟨6, 62, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨6, 62, 1, 0, 1, 0, 0, 0, 0⟩, .s 50 0, .s 50 0], [.s 48 0, .s 48 0, .s 48 0, .s 48 0]], [.s 24 3, .s 24 3, .s 24 3, .s 24 3]⟩,
    ⟨7, 1, 1, 11, [[.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 48 0, .s 48 0, .s 48 0, .s 48 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0]], [.s 25 3, .s 25 3, .s 25 3, .s 25 3]⟩,
    ⟨7, 1, 2, 19, [[.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 50 0, .s 50 0, .s 50 0, .s 50 0]], [.s 26 3, .s 26 3, .s 26 3, .s 26 3]⟩,
    ⟨7, 1, 3, 12, [[.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0]], [.s 27 3, .s 27 3, .s 27 3, .s 27 3]⟩,
    ⟨7, 1, 4, 18, [[.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 38 0, .s 38 0, .s 38 0, .s 38 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0]], [.s 28 4, .s 28 4, .s 28 4, .s 28 4]⟩,
    ⟨7, 1, 5, 13, [[.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0]], [.s 29 3, .s 29 3, .s 29 3, .s 29 3]⟩,
    ⟨7, 1, 6, 13, [[.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0]], [.s 29 4, .s 29 4, .s 29 4, .s 29 4]⟩,
    ⟨7, 1, 7, 18, [[.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0]], [.s 31 4, .s 31 4, .s 31 4, .s 31 4]⟩,
    ⟨7, 1, 8, 14, [[.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0]], [.s 32 3, .s 32 3, .s 32 3, .s 32 3]⟩,
    ⟨7, 1, 9, 17, [[.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0]], [.s 33 3, .s 33 3, .s 33 3, .s 33 3]⟩,
    ⟨7, 1, 10, 15, [[.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0]], [.s 34 4, .s 34 4, .s 34 4, .s 34 4]⟩,
    ⟨7, 1, 11, 16, [[.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0]], [.s 35 4, .s 35 4, .s 35 4, .s 35 4]⟩,
    ⟨8, 1, 0, 10, [[.s 36 0, .s 36 0, .s 36 0, .s 36 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.f ⟨6, 74, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨6, 74, 1, 0, 1, 0, 0, 0, 0⟩, .s 62 0, .s 62 0], [.s 60 0, .s 60 0, .s 60 0, .s 60 0]], [.s 36 3, .s 36 3, .s 36 3, .s 36 3]⟩,
    ⟨8, 1, 1, 12, [[.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 60 0, .s 60 0, .s 60 0, .s 60 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0]], [.s 37 3, .s 37 3, .s 37 3, .s 37 3]⟩,
    ⟨8, 1, 2, 20, [[.s 38 0, .s 38 0, .s 38 0, .s 38 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 36 0, .s 36 0, .s 36 0, .s 36 0], [.s 62 0, .s 62 0, .s 62 0, .s 62 0]], [.s 38 3, .s 38 3, .s 38 3, .s 38 3]⟩,
    ⟨8, 1, 3, 13, [[.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0]], [.s 39 3, .s 39 3, .s 39 3, .s 39 3]⟩,
    ⟨8, 1, 4, 19, [[.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 50 0, .s 50 0, .s 50 0, .s 50 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0]], [.s 40 4, .s 40 4, .s 40 4, .s 40 4]⟩,
    ⟨8, 1, 5, 14, [[.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0]], [.s 41 3, .s 41 3, .s 41 3, .s 41 3]⟩,
    ⟨8, 1, 6, 14, [[.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0]], [.s 41 4, .s 41 4, .s 41 4, .s 41 4]⟩,
    ⟨8, 1, 7, 19, [[.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0]], [.s 43 4, .s 43 4, .s 43 4, .s 43 4]⟩,
    ⟨8, 1, 8, 15, [[.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0]], [.s 44 3, .s 44 3, .s 44 3, .s 44 3]⟩,
    ⟨8, 1, 9, 18, [[.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0]], [.s 45 3, .s 45 3, .s 45 3, .s 45 3]⟩,
    ⟨8, 1, 10, 16, [[.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0]], [.s 46 4, .s 46 4, .s 46 4, .s 46 4]⟩,
    ⟨8, 1, 11, 17, [[.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0]], [.s 47 4, .s 47 4, .s 47 4, .s 47 4]⟩,
    ⟨9, 1, 0, 11, [[.s 48 0, .s 48 0, .s 48 0, .s 48 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.f ⟨6, 86, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨6, 86, 1, 0, 1, 0, 0, 0, 0⟩, .s 74 0, .s 74 0], [.s 72 0, .s 72 0, .s 72 0, .s 72 0]], [.s 48 3, .s 48 3, .s 48 3, .s 48 3]⟩,
    ⟨9, 1, 1, 13, [[.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 72 0, .s 72 0, .s 72 0, .s 72 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0]], [.s 49 3, .s 49 3, .s 49 3, .s 49 3]⟩,
    ⟨9, 1, 2, 21, [[.s 50 0, .s 50 0, .s 50 0, .s 50 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 48 0, .s 48 0, .s 48 0, .s 48 0], [.s 74 0, .s 74 0, .s 74 0, .s 74 0]], [.s 50 3, .s 50 3, .s 50 3, .s 50 3]⟩,
    ⟨9, 1, 3, 14, [[.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0]], [.s 51 3, .s 51 3, .s 51 3, .s 51 3]⟩,
    ⟨9, 1, 4, 20, [[.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 62 0, .s 62 0, .s 62 0, .s 62 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0]], [.s 52 4, .s 52 4, .s 52 4, .s 52 4]⟩,
    ⟨9, 1, 5, 15, [[.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0]], [.s 53 3, .s 53 3, .s 53 3, .s 53 3]⟩,
    ⟨9, 1, 6, 15, [[.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0]], [.s 53 4, .s 53 4, .s 53 4, .s 53 4]⟩,
    ⟨9, 1, 7, 20, [[.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0]], [.s 55 4, .s 55 4, .s 55 4, .s 55 4]⟩,
    ⟨9, 1, 8, 16, [[.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0]], [.s 56 3, .s 56 3, .s 56 3, .s 56 3]⟩,
    ⟨9, 1, 9, 19, [[.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0]], [.s 57 3, .s 57 3, .s 57 3, .s 57 3]⟩,
    ⟨9, 1, 10, 17, [[.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0]], [.s 58 4, .s 58 4, .s 58 4, .s 58 4]⟩,
    ⟨9, 1, 11, 18, [[.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0]], [.s 59 4, .s 59 4, .s 59 4, .s 59 4]⟩,
    ⟨10, 1, 0, 12, [[.s 60 0, .s 60 0, .s 60 0, .s 60 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.f ⟨6, 98, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨6, 98, 1, 0, 1, 0, 0, 0, 0⟩, .s 86 0, .s 86 0], [.s 84 0, .s 84 0, .s 84 0, .s 84 0]], [.s 60 3, .s 60 3, .s 60 3, .s 60 3]⟩,
    ⟨10, 1, 1, 14, [[.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 84 0, .s 84 0, .s 84 0, .s 84 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0]], [.s 61 3, .s 61 3, .s 61 3, .s 61 3]⟩,
    ⟨10, 1, 2, 22, [[.s 62 0, .s 62 0, .s 62 0, .s 62 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 60 0, .s 60 0, .s 60 0, .s 60 0], [.s 86 0, .s 86 0, .s 86 0, .s 86 0]], [.s 62 3, .s 62 3, .s 62 3, .s 62 3]⟩,
    ⟨10, 1, 3, 15, [[.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0]], [.s 63 3, .s 63 3, .s 63 3, .s 63 3]⟩,
    ⟨10, 1, 4, 21, [[.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 74 0, .s 74 0, .s 74 0, .s 74 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0]], [.s 64 4, .s 64 4, .s 64 4, .s 64 4]⟩,
    ⟨10, 1, 5, 16, [[.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0]], [.s 65 3, .s 65 3, .s 65 3, .s 65 3]⟩,
    ⟨10, 1, 6, 16, [[.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0]], [.s 65 4, .s 65 4, .s 65 4, .s 65 4]⟩,
    ⟨10, 1, 7, 21, [[.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0]], [.s 67 4, .s 67 4, .s 67 4, .s 67 4]⟩,
    ⟨10, 1, 8, 17, [[.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0]], [.s 68 3, .s 68 3, .s 68 3, .s 68 3]⟩,
    ⟨10, 1, 9, 20, [[.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0]], [.s 69 3, .s 69 3, .s 69 3, .s 69 3]⟩,
    ⟨10, 1, 10, 18, [[.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0]], [.s 70 4, .s 70 4, .s 70 4, .s 70 4]⟩,
    ⟨10, 1, 11, 19, [[.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0]], [.s 71 4, .s 71 4, .s 71 4, .s 71 4]⟩,
    ⟨11, 1, 0, 13, [[.s 72 0, .s 72 0, .s 72 0, .s 72 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.f ⟨6, 110, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨6, 110, 1, 0, 1, 0, 0, 0, 0⟩, .s 98 0, .s 98 0], [.s 96 0, .s 96 0, .s 96 0, .s 96 0]], [.s 72 3, .s 72 3, .s 72 3, .s 72 3]⟩,
    ⟨11, 1, 1, 15, [[.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 96 0, .s 96 0, .s 96 0, .s 96 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0]], [.s 73 3, .s 73 3, .s 73 3, .s 73 3]⟩,
    ⟨11, 1, 2, 23, [[.s 74 0, .s 74 0, .s 74 0, .s 74 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 72 0, .s 72 0, .s 72 0, .s 72 0], [.s 98 0, .s 98 0, .s 98 0, .s 98 0]], [.s 74 3, .s 74 3, .s 74 3, .s 74 3]⟩,
    ⟨11, 1, 3, 16, [[.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0]], [.s 75 3, .s 75 3, .s 75 3, .s 75 3]⟩,
    ⟨11, 1, 4, 22, [[.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 86 0, .s 86 0, .s 86 0, .s 86 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0]], [.s 76 4, .s 76 4, .s 76 4, .s 76 4]⟩,
    ⟨11, 1, 5, 17, [[.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0]], [.s 77 3, .s 77 3, .s 77 3, .s 77 3]⟩,
    ⟨11, 1, 6, 17, [[.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0]], [.s 77 4, .s 77 4, .s 77 4, .s 77 4]⟩,
    ⟨11, 1, 7, 22, [[.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0]], [.s 79 4, .s 79 4, .s 79 4, .s 79 4]⟩,
    ⟨11, 1, 8, 18, [[.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0]], [.s 80 3, .s 80 3, .s 80 3, .s 80 3]⟩,
    ⟨11, 1, 9, 21, [[.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0]], [.s 81 3, .s 81 3, .s 81 3, .s 81 3]⟩,
    ⟨11, 1, 10, 19, [[.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0]], [.s 82 4, .s 82 4, .s 82 4, .s 82 4]⟩,
    ⟨11, 1, 11, 20, [[.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0]], [.s 83 4, .s 83 4, .s 83 4, .s 83 4]⟩,
    ⟨12, 1, 0, 14, [[.s 84 0, .s 84 0, .s 84 0, .s 84 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.f ⟨6, 122, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨6, 122, 1, 0, 1, 0, 0, 0, 0⟩, .s 110 0, .s 110 0], [.s 108 0, .s 108 0, .s 108 0, .s 108 0]], [.s 84 3, .s 84 3, .s 84 3, .s 84 3]⟩,
    ⟨12, 1, 1, 16, [[.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 108 0, .s 108 0, .s 108 0, .s 108 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0]], [.s 85 3, .s 85 3, .s 85 3, .s 85 3]⟩,
    ⟨12, 1, 2, 24, [[.s 86 0, .s 86 0, .s 86 0, .s 86 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 84 0, .s 84 0, .s 84 0, .s 84 0], [.s 110 0, .s 110 0, .s 110 0, .s 110 0]], [.s 86 3, .s 86 3, .s 86 3, .s 86 3]⟩,
    ⟨12, 1, 3, 17, [[.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0]], [.s 87 3, .s 87 3, .s 87 3, .s 87 3]⟩,
    ⟨12, 1, 4, 23, [[.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 98 0, .s 98 0, .s 98 0, .s 98 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0]], [.s 88 4, .s 88 4, .s 88 4, .s 88 4]⟩,
    ⟨12, 1, 5, 18, [[.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0]], [.s 89 3, .s 89 3, .s 89 3, .s 89 3]⟩,
    ⟨12, 1, 6, 18, [[.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0]], [.s 89 4, .s 89 4, .s 89 4, .s 89 4]⟩,
    ⟨12, 1, 7, 23, [[.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0]], [.s 91 4, .s 91 4, .s 91 4, .s 91 4]⟩,
    ⟨12, 1, 8, 19, [[.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0]], [.s 92 3, .s 92 3, .s 92 3, .s 92 3]⟩,
    ⟨12, 1, 9, 22, [[.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0]], [.s 93 3, .s 93 3, .s 93 3, .s 93 3]⟩,
    ⟨12, 1, 10, 20, [[.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0]], [.s 94 4, .s 94 4, .s 94 4, .s 94 4]⟩,
    ⟨12, 1, 11, 21, [[.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0]], [.s 95 4, .s 95 4, .s 95 4, .s 95 4]⟩,
    ⟨13, 1, 0, 15, [[.s 96 0, .s 96 0, .s 96 0, .s 96 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.f ⟨6, 134, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨6, 134, 1, 0, 1, 0, 0, 0, 0⟩, .s 122 0, .s 122 0], [.s 120 0, .s 120 0, .s 120 0, .s 120 0]], [.s 96 3, .s 96 3, .s 96 3, .s 96 3]⟩,
    ⟨13, 1, 1, 17, [[.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 120 0, .s 120 0, .s 120 0, .s 120 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0]], [.s 97 3, .s 97 3, .s 97 3, .s 97 3]⟩,
    ⟨13, 1, 2, 25, [[.s 98 0, .s 98 0, .s 98 0, .s 98 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 96 0, .s 96 0, .s 96 0, .s 96 0], [.s 122 0, .s 122 0, .s 122 0, .s 122 0]], [.s 98 3, .s 98 3, .s 98 3, .s 98 3]⟩,
    ⟨13, 1, 3, 18, [[.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0]], [.s 99 3, .s 99 3, .s 99 3, .s 99 3]⟩,
    ⟨13, 1, 4, 24, [[.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 110 0, .s 110 0, .s 110 0, .s 110 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0]], [.s 100 4, .s 100 4, .s 100 4, .s 100 4]⟩,
    ⟨13, 1, 5, 19, [[.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0]], [.s 101 3, .s 101 3, .s 101 3, .s 101 3]⟩,
    ⟨13, 1, 6, 19, [[.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0]], [.s 101 4, .s 101 4, .s 101 4, .s 101 4]⟩,
    ⟨13, 1, 7, 24, [[.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0]], [.s 103 4, .s 103 4, .s 103 4, .s 103 4]⟩,
    ⟨13, 1, 8, 20, [[.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0]], [.s 104 3, .s 104 3, .s 104 3, .s 104 3]⟩,
    ⟨13, 1, 9, 23, [[.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0]], [.s 105 3, .s 105 3, .s 105 3, .s 105 3]⟩,
    ⟨13, 1, 10, 21, [[.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0]], [.s 106 4, .s 106 4, .s 106 4, .s 106 4]⟩,
    ⟨13, 1, 11, 22, [[.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0]], [.s 107 4, .s 107 4, .s 107 4, .s 107 4]⟩,
    ⟨14, 1, 0, 16, [[.s 108 0, .s 108 0, .s 108 0, .s 108 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.f ⟨6, 2, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨6, 2, 1, 0, 2, 0, 0, 0, 0⟩, .s 134 0, .s 134 0], [.s 132 0, .s 132 0, .s 132 0, .s 132 0]], [.s 108 3, .s 108 3, .s 108 3, .s 108 3]⟩,
    ⟨14, 1, 1, 18, [[.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 132 0, .s 132 0, .s 132 0, .s 132 0], [.s 133 0, .s 133 0, .s 133 0, .s 133 0]], [.s 109 3, .s 109 3, .s 109 3, .s 109 3]⟩,
    ⟨14, 1, 2, 26, [[.s 110 0, .s 110 0, .s 110 0, .s 110 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 108 0, .s 108 0, .s 108 0, .s 108 0], [.s 134 0, .s 134 0, .s 134 0, .s 134 0]], [.s 110 3, .s 110 3, .s 110 3, .s 110 3]⟩,
    ⟨14, 1, 3, 19, [[.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0]], [.s 111 3, .s 111 3, .s 111 3, .s 111 3]⟩,
    ⟨14, 1, 4, 25, [[.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 122 0, .s 122 0, .s 122 0, .s 122 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0]], [.s 112 4, .s 112 4, .s 112 4, .s 112 4]⟩,
    ⟨14, 1, 5, 20, [[.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0]], [.s 113 3, .s 113 3, .s 113 3, .s 113 3]⟩,
    ⟨14, 1, 6, 20, [[.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0]], [.s 113 4, .s 113 4, .s 113 4, .s 113 4]⟩,
    ⟨14, 1, 7, 25, [[.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0]], [.s 115 4, .s 115 4, .s 115 4, .s 115 4]⟩,
    ⟨14, 1, 8, 21, [[.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0]], [.s 116 3, .s 116 3, .s 116 3, .s 116 3]⟩,
    ⟨14, 1, 9, 24, [[.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0]], [.s 117 3, .s 117 3, .s 117 3, .s 117 3]⟩,
    ⟨14, 1, 10, 22, [[.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0]], [.s 118 4, .s 118 4, .s 118 4, .s 118 4]⟩,
    ⟨14, 1, 11, 23, [[.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0]], [.s 119 4, .s 119 4, .s 119 4, .s 119 4]⟩,
    ⟨15, 1, 0, 17, [[.s 120 0, .s 120 0, .s 120 0, .s 120 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.f ⟨6, 14, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨6, 14, 1, 0, 2, 0, 0, 0, 0⟩, .s 2 0, .s 2 0], [.s 0 0, .s 0 0, .s 0 0, .s 0 0]], [.s 120 3, .s 120 3, .s 120 3, .s 120 3]⟩,
    ⟨15, 1, 1, 19, [[.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0], [.s 0 0, .s 0 0, .s 0 0, .s 0 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0]], [.s 121 3, .s 121 3, .s 121 3, .s 121 3]⟩,
    ⟨15, 1, 2, 27, [[.s 122 0, .s 122 0, .s 122 0, .s 122 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 120 0, .s 120 0, .s 120 0, .s 120 0], [.s 2 0, .s 2 0, .s 2 0, .s 2 0]], [.s 122 3, .s 122 3, .s 122 3, .s 122 3]⟩,
    ⟨15, 1, 3, 20, [[.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 133 0, .s 133 0, .s 133 0, .s 133 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0]], [.s 123 3, .s 123 3, .s 123 3, .s 123 3]⟩,
    ⟨15, 1, 4, 26, [[.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 134 0, .s 134 0, .s 134 0, .s 134 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0]], [.s 124 4, .s 124 4, .s 124 4, .s 124 4]⟩,
    ⟨15, 1, 5, 21, [[.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0]], [.s 125 3, .s 125 3, .s 125 3, .s 125 3]⟩,
    ⟨15, 1, 6, 21, [[.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0]], [.s 125 4, .s 125 4, .s 125 4, .s 125 4]⟩,
    ⟨15, 1, 7, 26, [[.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0]], [.s 127 4, .s 127 4, .s 127 4, .s 127 4]⟩,
    ⟨15, 1, 8, 22, [[.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0]], [.s 128 3, .s 128 3, .s 128 3, .s 128 3]⟩,
    ⟨15, 1, 9, 25, [[.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0]], [.s 129 3, .s 129 3, .s 129 3, .s 129 3]⟩,
    ⟨15, 1, 10, 23, [[.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0]], [.s 130 4, .s 130 4, .s 130 4, .s 130 4]⟩,
    ⟨15, 1, 11, 24, [[.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0]], [.s 131 4, .s 131 4, .s 131 4, .s 131 4]⟩]⟩,
  ⟨0, 0, 0, 0, 0, [(1, 2, 1), (-1, 1, 1), (-1, -2, -2), (1, -1, -2)], 0, 0, 0, 0, 0, 0, 0, 0,
   [⟨-1, 1, 0, 3, [[.f ⟨9, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨9, 1, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨11, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.s 12 0]], [.f ⟨11, 2, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-1, 1, 1, 3, [[.f ⟨9, 1, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 12 0], [.s 13 0]], [.s 12 1]⟩,
    ⟨-1, 1, 2, 13, [[.f ⟨9, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.f ⟨24, 12, 0, 0, 0, 0, 0, 0, 0⟩], [.s 14 0]], [.s 4 2]⟩,
    ⟨-1, 1, 3, 4, [[.f ⟨9, 3, 0, 0, 0, 0, 0, 0, 0⟩], [.s 1 0], [.s 5 0], [.s 15 0]], [.s 1 1]⟩,
    ⟨-1, 1, 4, 12, [[.f ⟨9, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨9, 7, 0, 0, 0, 0, 0, 0, 0⟩], [.s 2 0], [.s 7 0], [.s 16 0]], [.f ⟨9, 7, 0, 0, 0, 0, 0, 0, 3⟩]⟩,
    ⟨-1, 1, 5, 5, [[.f ⟨9, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.s 3 0], [.s 6 0], [.s 17 0], [.s 18 0]], [.s 3 2]⟩,
    ⟨-1, 1, 6, 6, [[.f ⟨9, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨9, 6, 0, 0, 0, 0, 0, 0, 0⟩], [.s 5 0], [.s 8 0], [.s 18 0]], [.s 5 2]⟩,
    ⟨-1, 1, 7, 11, [[.f ⟨9, 7, 0, 0, 0, 0, 0, 0, 0⟩], [.s 4 0], [.s 9 0], [.s 16 0], [.s 19 0]], [.s 9 1]⟩,
    ⟨-1, 1, 8, 7, [[.f ⟨9, 8, 0, 0, 0, 0, 0, 0, 0⟩], [.s 6 0], [.s 10 0], [.s 20 0]], [.s 6 3]⟩,
    ⟨-1, 1, 9, 10, [[.f ⟨9, 9, 0, 0, 0, 0, 0, 0, 0⟩], [.s 7 0], [.s 11 0], [.s 21 0]], [.s 11 1]⟩,
    ⟨-1, 1, 10, 8, [[.f ⟨9, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨9, 11, 0, 0, 0, 0, 0, 0, 0⟩], [.s 8 0], [.s 11 0], [.s 22 0]], [.s 8 2]⟩,
    ⟨-1, 1, 11, 9, [[.f ⟨9, 11, 0, 0, 0, 0, 0, 0, 0⟩], [.s 9 0], [.s 10 0], [.s 22 0], [.s 23 0]], [.s 10 3]⟩,
    ⟨0, 1, 0, 2, [[.s 0 0], [.s 1 0], [.f ⟨0, 2, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨7, 0, 0, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨0, 2, 0, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨0, 1, 1, 4, [[.s 1 0], [.s 15 0], [.f ⟨7, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨7, 1, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 1 3]⟩,
    ⟨0, 1, 2, 13, [[.s 2 0], [.s 16 0], [.f ⟨22, 0, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨7, 2, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 16 2]⟩,
    ⟨0, 1, 3, 5, [[.s 3 0], [.s 13 0], [.s 17 0], [.f ⟨7, 3, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 3 3]⟩,
    ⟨0, 1, 4, 12, [[.s 4 0], [.s 7 0], [.s 14 0], [.s 19 0], [.f ⟨7, 4, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 7 3]⟩,
    ⟨0, 1, 5, 6, [[.s 5 0], [.s 15 0], [.s 18 0], [.f ⟨7, 5, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨7, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 5 3]⟩,
    ⟨0, 1, 6, 6, [[.s 5 0], [.s 6 0], [.s 17 0], [.s 20 0], [.f ⟨7, 6, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 5 4]⟩,
    ⟨0, 1, 7, 11, [[.s 7 0], [.s 16 0], [.s 21 0], [.f ⟨7, 4, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨7, 7, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 21 1]⟩,
    ⟨0, 1, 8, 7, [[.s 8 0], [.s 18 0], [.s 22 0], [.f ⟨7, 8, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 18 3]⟩,
    ⟨0, 1, 9, 10, [[.s 9 0], [.s 19 0], [.s 23 0], [.f ⟨7, 9, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 23 1]⟩,
    ⟨0, 1, 10, 8, [[.s 10 0], [.s 11 0], [.s 20 0], [.s 23 0], [.f ⟨7, 10, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 20 2]⟩,
    ⟨0, 1, 11, 9, [[.s 11 0], [.s 21 0], [.s 22 0], [.f ⟨7, 10, 0, 0, 0, 0, 0, 0, 0⟩], [.f ⟨7, 11, 0, 0, 0, 0, 0, 0, 0⟩]], [.s 22 3]⟩]⟩,
  ⟨1, 1, 1, 0, 0, [(1, 2, 3), (-1, 1, 1), (1, -1, -2)], 1, 2, 3, 3, 0, 0, 0, 0,
   [⟨0, 2, 0, 14, [[.f ⟨24, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 12, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨24, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨21, 14, 0, 0, 0, 0, 0, 0, 0⟩, .s 14 0], [.s 12 0, .s 12 0]], [.f ⟨21, 14, 0, 0, 0, 0, 0, 0, 2⟩, .s 14 2]⟩,
    ⟨0, 2, 1, 15, [[.f ⟨24, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 13, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 12 0, .s 12 0], [.s 13 0, .s 13 0]], [.s 12 1, .s 12 1]⟩,
    ⟨0, 2, 2, 25, [[.f ⟨24, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.f ⟨24, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨24, 12, 1, 0, 2, 0, 0, 0, 0⟩], [.s 14 0, .s 14 0]], [.s 4 2, .s 4 2]⟩,
    ⟨0, 2, 3, 16, [[.f ⟨24, 15, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 15, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.s 15 0, .s 15 0]], [.s 1 1, .s 1 1]⟩,
    ⟨0, 2, 4, 24, [[.f ⟨24, 16, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 16, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨24, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.s 16 0, .s 16 0]], [.f ⟨24, 19, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨24, 19, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨0, 2, 5, 17, [[.f ⟨24, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 18 0, .s 18 0]], [.s 3 2, .s 3 2]⟩,
    ⟨0, 2, 6, 18, [[.f ⟨24, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 17, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨24, 18, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 18, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.s 18 0, .s 18 0]], [.f ⟨24, 17, 0, 0, 0, 0, 0, 0, 4⟩, .f ⟨24, 17, 1, 0, 1, 0, 0, 0, 4⟩]⟩,
    ⟨0, 2, 7, 23, [[.f ⟨24, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 19, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.s 16 0, .s 16 0], [.s 19 0, .s 19 0]], [.s 9 1, .s 9 1]⟩,
    ⟨0, 2, 8, 19, [[.f ⟨24, 20, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 20, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.s 20 0, .s 20 0]], [.s 6 3, .s 6 3]⟩,
    ⟨0, 2, 9, 22, [[.f ⟨24, 21, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 21, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.s 21 0, .s 21 0]], [.s 11 1, .s 11 1]⟩,
    ⟨0, 2, 10, 20, [[.f ⟨24, 22, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 22, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨24, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.s 22 0, .s 22 0]], [.s 8 2, .s 8 2]⟩,
    ⟨0, 2, 11, 21, [[.f ⟨24, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 23, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.s 22 0, .s 22 0], [.s 23 0, .s 23 0]], [.s 10 3, .s 10 3]⟩,
    ⟨1, 2, 0, 14, [[.s 0 0, .s 0 0], [.s 1 0, .s 1 0], [.f ⟨7, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨8, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 0, 1, 0, 1, 0, 0, 0, 0⟩]], [.f ⟨7, 2, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨8, 2, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨1, 2, 1, 16, [[.s 1 0, .s 1 0], [.s 15 0, .s 15 0], [.f ⟨8, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨8, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 1, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 1 3, .s 1 3]⟩,
    ⟨1, 2, 2, 25, [[.s 2 0, .s 2 0], [.s 16 0, .s 16 0], [.s 0 0, .s 0 0], [.f ⟨8, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 2, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 16 2, .s 16 2]⟩,
    ⟨1, 2, 3, 17, [[.s 3 0, .s 3 0], [.s 13 0, .s 13 0], [.s 17 0, .s 17 0], [.f ⟨8, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 3, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 3 3, .s 3 3]⟩,
    ⟨1, 2, 4, 24, [[.s 4 0, .s 4 0], [.s 7 0, .s 7 0], [.s 14 0, .s 14 0], [.s 19 0, .s 19 0], [.f ⟨8, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 4, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 7 3, .s 7 3]⟩,
    ⟨1, 2, 5, 18, [[.s 5 0, .s 5 0], [.s 15 0, .s 15 0], [.s 18 0, .s 18 0], [.f ⟨8, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨8, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 3, .s 5 3]⟩,
    ⟨1, 2, 6, 18, [[.s 5 0, .s 5 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 20 0, .s 20 0], [.f ⟨8, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 6, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 5 4, .s 5 4]⟩,
    ⟨1, 2, 7, 23, [[.s 7 0, .s 7 0], [.s 16 0, .s 16 0], [.s 21 0, .s 21 0], [.f ⟨8, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨8, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 7, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 21 1, .s 21 1]⟩,
    ⟨1, 2, 8, 19, [[.s 8 0, .s 8 0], [.s 18 0, .s 18 0], [.s 22 0, .s 22 0], [.f ⟨8, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 8, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 18 3, .s 18 3]⟩,
    ⟨1, 2, 9, 22, [[.s 9 0, .s 9 0], [.s 19 0, .s 19 0], [.s 23 0, .s 23 0], [.f ⟨8, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 9, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 23 1, .s 23 1]⟩,
    ⟨1, 2, 10, 20, [[.s 10 0, .s 10 0], [.s 11 0, .s 11 0], [.s 20 0, .s 20 0], [.s 23 0, .s 23 0], [.f ⟨8, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 10, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 20 2, .s 20 2]⟩,
    ⟨1, 2, 11, 21, [[.s 11 0, .s 11 0], [.s 21 0, .s 21 0], [.s 22 0, .s 22 0], [.f ⟨8, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨8, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨8, 11, 1, 0, 1, 0, 0, 0, 0⟩]], [.s 22 3, .s 22 3]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(-1, 1, 3), (1, 2, 1), (-1, -2, -2)], -1, 1, 3, 3, 0, 0, 0, 0,
   [⟨-3, 2, 0, 15, [[.f ⟨10, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨10, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨25, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 14, 1, 0, 1, 0, 0, 0, 0⟩], [.s 12 0, .s 12 0]], [.f ⟨25, 14, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨25, 14, 1, 0, 1, 0, 0, 0, 2⟩]⟩,
    ⟨-3, 2, 1, 15, [[.f ⟨10, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 1, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 12 0, .s 12 0], [.s 13 0, .s 13 0]], [.s 12 1, .s 12 1]⟩,
    ⟨-3, 2, 2, 25, [[.f ⟨10, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.f ⟨24, 12, 0, 0, 0, 0, 0, 1, 0⟩, .f ⟨24, 12, 0, 0, 0, 1, 0, 2, 0⟩], [.s 14 0, .s 14 0]], [.s 4 2, .s 4 2]⟩,
    ⟨-3, 2, 3, 16, [[.f ⟨10, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 3, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.s 15 0, .s 15 0]], [.s 1 1, .s 1 1]⟩,
    ⟨-3, 2, 4, 24, [[.f ⟨10, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 4, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨10, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.s 16 0, .s 16 0]], [.f ⟨10, 7, 0, 0, 0, 0, 0, 0, 3⟩, .f ⟨10, 7, 1, 0, 1, 0, 0, 0, 3⟩]⟩,
    ⟨-3, 2, 5, 17, [[.f ⟨10, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 18 0, .s 18 0]], [.s 3 2, .s 3 2]⟩,
    ⟨-3, 2, 6, 18, [[.f ⟨10, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 5, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨10, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 6, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.s 18 0, .s 18 0]], [.s 5 2, .s 5 2]⟩,
    ⟨-3, 2, 7, 23, [[.f ⟨10, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 7, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.s 16 0, .s 16 0], [.s 19 0, .s 19 0]], [.s 9 1, .s 9 1]⟩,
    ⟨-3, 2, 8, 19, [[.f ⟨10, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 8, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.s 20 0, .s 20 0]], [.s 6 3, .s 6 3]⟩,
    ⟨-3, 2, 9, 22, [[.f ⟨10, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 9, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.s 21 0, .s 21 0]], [.s 11 1, .s 11 1]⟩,
    ⟨-3, 2, 10, 20, [[.f ⟨10, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 10, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨10, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.s 22 0, .s 22 0]], [.s 8 2, .s 8 2]⟩,
    ⟨-3, 2, 11, 21, [[.f ⟨10, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 11, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.s 22 0, .s 22 0], [.s 23 0, .s 23 0]], [.s 10 3, .s 10 3]⟩,
    ⟨-2, 2, 0, 14, [[.s 0 0, .s 0 0], [.s 1 0, .s 1 0], [.f ⟨9, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 2, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨24, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 12, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨9, 2, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨10, 2, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-2, 2, 1, 15, [[.s 1 0, .s 1 0], [.s 15 0, .s 15 0], [.f ⟨24, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 12, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨24, 13, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 13, 0, 0, 0, 1, 0, 1, 0⟩]], [.f ⟨24, 12, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨24, 12, 0, 0, 0, 1, 0, 1, 1⟩]⟩,
    ⟨-2, 2, 2, 25, [[.s 2 0, .s 2 0], [.s 16 0, .s 16 0], [.f ⟨24, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 0, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨24, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 14, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 16 2, .s 16 2]⟩,
    ⟨-2, 2, 3, 16, [[.s 3 0, .s 3 0], [.s 13 0, .s 13 0], [.s 17 0, .s 17 0], [.f ⟨24, 15, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 15, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 13 1, .s 13 1]⟩,
    ⟨-2, 2, 4, 24, [[.s 4 0, .s 4 0], [.s 7 0, .s 7 0], [.s 14 0, .s 14 0], [.s 19 0, .s 19 0], [.f ⟨24, 16, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 16, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 7 3, .s 7 3]⟩,
    ⟨-2, 2, 5, 17, [[.s 5 0, .s 5 0], [.s 15 0, .s 15 0], [.s 18 0, .s 18 0], [.f ⟨24, 17, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 17, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨24, 18, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 18, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 15 2, .s 15 2]⟩,
    ⟨-2, 2, 6, 18, [[.s 5 0, .s 5 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 20 0, .s 20 0], [.f ⟨24, 18, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 18, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 5 4, .s 5 4]⟩,
    ⟨-2, 2, 7, 23, [[.s 7 0, .s 7 0], [.s 16 0, .s 16 0], [.s 21 0, .s 21 0], [.f ⟨24, 16, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 16, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨24, 19, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 19, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 21 1, .s 21 1]⟩,
    ⟨-2, 2, 8, 19, [[.s 8 0, .s 8 0], [.s 18 0, .s 18 0], [.s 22 0, .s 22 0], [.f ⟨24, 20, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 20, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 18 3, .s 18 3]⟩,
    ⟨-2, 2, 9, 22, [[.s 9 0, .s 9 0], [.s 19 0, .s 19 0], [.s 23 0, .s 23 0], [.f ⟨24, 21, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 21, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 23 1, .s 23 1]⟩,
    ⟨-2, 2, 10, 20, [[.s 10 0, .s 10 0], [.s 11 0, .s 11 0], [.s 20 0, .s 20 0], [.s 23 0, .s 23 0], [.f ⟨24, 22, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 22, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 20 2, .s 20 2]⟩,
    ⟨-2, 2, 11, 21, [[.s 11 0, .s 11 0], [.s 21 0, .s 21 0], [.s 22 0, .s 22 0], [.f ⟨24, 22, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 22, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨24, 23, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨24, 23, 0, 0, 0, 1, 0, 1, 0⟩]], [.s 22 3, .s 22 3]⟩]⟩,
  ⟨2, 1, 1, -2, 1, [(1, 2, 3), (-1, 1, 3)], 1, 2, 3, 3, -1, 1, 3, 3,
   [⟨-2, 3, 0, 26, [[.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.f ⟨23, 14, 0, 0, 0, 0, 0, 0, 0⟩, .s 26 0, .f ⟨23, 14, 0, 1, 1, 0, 0, 0, 0⟩, .s 26 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0]], [.f ⟨23, 14, 0, 0, 0, 0, 0, 0, 2⟩, .s 26 2, .f ⟨23, 14, 0, 1, 1, 0, 0, 0, 2⟩, .s 26 2]⟩,
    ⟨-2, 3, 1, 27, [[.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0]], [.s 24 1, .s 24 1, .s 24 1, .s 24 1]⟩,
    ⟨-2, 3, 2, 37, [[.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0]], [.s 4 2, .s 4 2, .s 4 2, .s 4 2]⟩,
    ⟨-2, 3, 3, 28, [[.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0]], [.s 1 1, .s 1 1, .s 1 1, .s 1 1]⟩,
    ⟨-2, 3, 4, 36, [[.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0]], [.s 19 3, .s 19 3, .s 19 3, .s 19 3]⟩,
    ⟨-2, 3, 5, 29, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 3 2, .s 3 2, .s 3 2, .s 3 2]⟩,
    ⟨-2, 3, 6, 30, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 17 4, .s 17 4, .s 17 4, .s 17 4]⟩,
    ⟨-2, 3, 7, 35, [[.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0]], [.s 9 1, .s 9 1, .s 9 1, .s 9 1]⟩,
    ⟨-2, 3, 8, 31, [[.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0]], [.s 6 3, .s 6 3, .s 6 3, .s 6 3]⟩,
    ⟨-2, 3, 9, 34, [[.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0]], [.s 11 1, .s 11 1, .s 11 1, .s 11 1]⟩,
    ⟨-2, 3, 10, 32, [[.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0]], [.s 8 2, .s 8 2, .s 8 2, .s 8 2]⟩,
    ⟨-2, 3, 11, 33, [[.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0]], [.s 10 3, .s 10 3, .s 10 3, .s 10 3]⟩,
    ⟨-1, 2, 0, 14, [[.f ⟨23, 12, 0, 0, 0, 0, 0, 0, 0⟩, .s 24 0, .f ⟨23, 12, 0, 1, 1, 0, 0, 0, 0⟩, .s 24 0], [.f ⟨23, 13, 0, 0, 0, 0, 0, 0, 0⟩, .s 25 0, .f ⟨23, 13, 0, 1, 1, 0, 0, 0, 0⟩, .s 25 0], [.f ⟨21, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 2, 1, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 2, 0, 1, 0, 0, 0, 0, 0⟩, .s 2 0], [.f ⟨22, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 0 0, .s 0 0]], [.f ⟨21, 2, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨22, 2, 1, 0, 0, 0, 0, 0, 2⟩, .f ⟨23, 2, 0, 1, 0, 0, 0, 0, 2⟩, .s 2 2]⟩,
    ⟨-1, 2, 1, 15, [[.f ⟨23, 13, 0, 0, 0, 0, 0, 0, 0⟩, .s 25 0, .f ⟨23, 13, 0, 1, 1, 0, 0, 0, 0⟩, .s 25 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.f ⟨22, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 0 0, .s 0 0], [.f ⟨22, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 1, 1, 0, 1, 0, 0, 0, 0⟩, .s 1 0, .s 1 0]], [.f ⟨22, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨22, 0, 1, 0, 1, 0, 0, 0, 1⟩, .s 0 1, .s 0 1]⟩,
    ⟨-1, 2, 2, 25, [[.f ⟨23, 14, 0, 0, 0, 0, 0, 0, 0⟩, .s 26 0, .f ⟨23, 14, 0, 1, 1, 0, 0, 0, 0⟩, .s 26 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.f ⟨22, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 2, 1, 0, 1, 0, 0, 0, 0⟩, .s 2 0, .s 2 0]], [.s 16 2, .s 16 2, .s 16 2, .s 16 2]⟩,
    ⟨-1, 2, 3, 16, [[.f ⟨23, 15, 0, 0, 0, 0, 0, 0, 0⟩, .s 27 0, .f ⟨23, 15, 0, 1, 1, 0, 0, 0, 0⟩, .s 27 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.f ⟨22, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 3, 1, 0, 1, 0, 0, 0, 0⟩, .s 3 0, .s 3 0]], [.s 13 1, .s 13 1, .s 13 1, .s 13 1]⟩,
    ⟨-1, 2, 4, 24, [[.f ⟨23, 16, 0, 0, 0, 0, 0, 0, 0⟩, .s 28 0, .f ⟨23, 16, 0, 1, 1, 0, 0, 0, 0⟩, .s 28 0], [.f ⟨23, 19, 0, 0, 0, 0, 0, 0, 0⟩, .s 31 0, .f ⟨23, 19, 0, 1, 1, 0, 0, 0, 0⟩, .s 31 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.f ⟨22, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 4 0, .s 4 0]], [.f ⟨23, 19, 0, 0, 0, 0, 0, 0, 3⟩, .s 31 3, .f ⟨23, 19, 0, 1, 1, 0, 0, 0, 3⟩, .s 31 3]⟩,
    ⟨-1, 2, 5, 17, [[.f ⟨23, 17, 0, 0, 0, 0, 0, 0, 0⟩, .s 29 0, .f ⟨23, 17, 0, 1, 1, 0, 0, 0, 0⟩, .s 29 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.f ⟨22, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 5, 1, 0, 1, 0, 0, 0, 0⟩, .s 5 0, .s 5 0], [.f ⟨22, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 6 0, .s 6 0]], [.s 15 2, .s 15 2, .s 15 2, .s 15 2]⟩,
    ⟨-1, 2, 6, 18, [[.f ⟨23, 17, 0, 0, 0, 0, 0, 0, 0⟩, .s 29 0, .f ⟨23, 17, 0, 1, 1, 0, 0, 0, 0⟩, .s 29 0], [.f ⟨23, 18, 0, 0, 0, 0, 0, 0, 0⟩, .s 30 0, .f ⟨23, 18, 0, 1, 1, 0, 0, 0, 0⟩, .s 30 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.f ⟨22, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 6 0, .s 6 0]], [.f ⟨23, 17, 0, 0, 0, 0, 0, 0, 4⟩, .s 29 4, .f ⟨23, 17, 0, 1, 1, 0, 0, 0, 4⟩, .s 29 4]⟩,
    ⟨-1, 2, 7, 23, [[.f ⟨23, 19, 0, 0, 0, 0, 0, 0, 0⟩, .s 31 0, .f ⟨23, 19, 0, 1, 1, 0, 0, 0, 0⟩, .s 31 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.f ⟨22, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 4 0, .s 4 0], [.f ⟨22, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 7 0, .s 7 0]], [.s 21 1, .s 21 1, .s 21 1, .s 21 1]⟩,
    ⟨-1, 2, 8, 19, [[.f ⟨23, 20, 0, 0, 0, 0, 0, 0, 0⟩, .s 32 0, .f ⟨23, 20, 0, 1, 1, 0, 0, 0, 0⟩, .s 32 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.f ⟨22, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 8, 1, 0, 1, 0, 0, 0, 0⟩, .s 8 0, .s 8 0]], [.s 18 3, .s 18 3, .s 18 3, .s 18 3]⟩,
    ⟨-1, 2, 9, 22, [[.f ⟨23, 21, 0, 0, 0, 0, 0, 0, 0⟩, .s 33 0, .f ⟨23, 21, 0, 1, 1, 0, 0, 0, 0⟩, .s 33 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.f ⟨22, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 9, 1, 0, 1, 0, 0, 0, 0⟩, .s 9 0, .s 9 0]], [.s 23 1, .s 23 1, .s 23 1, .s 23 1]⟩,
    ⟨-1, 2, 10, 20, [[.f ⟨23, 22, 0, 0, 0, 0, 0, 0, 0⟩, .s 34 0, .f ⟨23, 22, 0, 1, 1, 0, 0, 0, 0⟩, .s 34 0], [.f ⟨23, 23, 0, 0, 0, 0, 0, 0, 0⟩, .s 35 0, .f ⟨23, 23, 0, 1, 1, 0, 0, 0, 0⟩, .s 35 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.f ⟨22, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 10 0, .s 10 0]], [.s 20 2, .s 20 2, .s 20 2, .s 20 2]⟩,
    ⟨-1, 2, 11, 21, [[.f ⟨23, 23, 0, 0, 0, 0, 0, 0, 0⟩, .s 35 0, .f ⟨23, 23, 0, 1, 1, 0, 0, 0, 0⟩, .s 35 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.f ⟨22, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 10 0, .s 10 0], [.f ⟨22, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨22, 11, 1, 0, 1, 0, 0, 0, 0⟩, .s 11 0, .s 11 0]], [.s 22 3, .s 22 3, .s 22 3, .s 22 3]⟩,
    ⟨-1, 3, 0, 26, [[.s 0 0, .s 0 0, .s 0 0, .s 0 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0]], [.s 14 2, .s 14 2, .s 14 2, .s 14 2]⟩,
    ⟨-1, 3, 1, 27, [[.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0]], [.s 12 1, .s 12 1, .s 12 1, .s 12 1]⟩,
    ⟨-1, 3, 2, 37, [[.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 0 0, .s 0 0, .s 0 0, .s 0 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0]], [.s 28 2, .s 28 2, .s 28 2, .s 28 2]⟩,
    ⟨-1, 3, 3, 28, [[.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0]], [.s 25 1, .s 25 1, .s 25 1, .s 25 1]⟩,
    ⟨-1, 3, 4, 36, [[.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0]], [.s 7 3, .s 7 3, .s 7 3, .s 7 3]⟩,
    ⟨-1, 3, 5, 29, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.s 27 2, .s 27 2, .s 27 2, .s 27 2]⟩,
    ⟨-1, 3, 6, 30, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.s 5 4, .s 5 4, .s 5 4, .s 5 4]⟩,
    ⟨-1, 3, 7, 35, [[.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0]], [.s 33 1, .s 33 1, .s 33 1, .s 33 1]⟩,
    ⟨-1, 3, 8, 31, [[.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0]], [.s 30 3, .s 30 3, .s 30 3, .s 30 3]⟩,
    ⟨-1, 3, 9, 34, [[.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0]], [.s 35 1, .s 35 1, .s 35 1, .s 35 1]⟩,
    ⟨-1, 3, 10, 32, [[.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0]], [.s 32 2, .s 32 2, .s 32 2, .s 32 2]⟩,
    ⟨-1, 3, 11, 33, [[.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0]], [.s 34 3, .s 34 3, .s 34 3, .s 34 3]⟩]⟩,
  ⟨1, -2, 1, 0, 0, [(0, 12, 3), (-1, -2, 1), (1, 2, -2)], 0, 12, 3, 12, 0, 0, 0, 0,
   [⟨-4, 1, 0, 6, [[.f ⟨26, 132, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 132, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨26, 133, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 133, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨12, 26, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 122, 1, 0, 0, 0, 0, 0, 0⟩], [.s 12 0, .s 12 0]], [.f ⟨12, 26, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨26, 122, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-4, 1, 1, 6, [[.f ⟨26, 133, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 133, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 12 0, .s 12 0], [.s 13 0, .s 13 0]], [.s 12 1, .s 12 1]⟩,
    ⟨-4, 1, 2, 15, [[.f ⟨26, 134, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 134, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.f ⟨10, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.s 14 0, .s 14 0]], [.s 4 2, .s 4 2]⟩,
    ⟨-4, 1, 3, 7, [[.f ⟨26, 135, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 135, 1, 0, 1, 0, 0, 0, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.s 15 0, .s 15 0]], [.s 1 1, .s 1 1]⟩,
    ⟨-4, 1, 4, 14, [[.f ⟨26, 136, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 136, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨26, 139, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 139, 1, 0, 1, 0, 0, 0, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.s 16 0, .s 16 0]], [.s 7 1, .s 7 1]⟩,
    ⟨-4, 1, 5, 8, [[.f ⟨26, 137, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 137, 1, 0, 1, 0, 0, 0, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 18 0, .s 18 0]], [.s 3 2, .s 3 2]⟩,
    ⟨-4, 1, 6, 9, [[.f ⟨26, 137, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 137, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨26, 138, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 138, 1, 0, 1, 0, 0, 0, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.s 18 0, .s 18 0]], [.s 5 2, .s 5 2]⟩,
    ⟨-4, 1, 7, 13, [[.f ⟨26, 139, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 139, 1, 0, 1, 0, 0, 0, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.s 16 0, .s 16 0], [.s 19 0, .s 19 0]], [.s 9 1, .s 9 1]⟩,
    ⟨-4, 1, 8, 10, [[.f ⟨26, 140, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 140, 1, 0, 1, 0, 0, 0, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.s 20 0, .s 20 0]], [.s 6 3, .s 6 3]⟩,
    ⟨-4, 1, 9, 12, [[.f ⟨26, 141, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 141, 1, 0, 1, 0, 0, 0, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.s 21 0, .s 21 0]], [.s 11 1, .s 11 1]⟩,
    ⟨-4, 1, 10, 11, [[.f ⟨26, 142, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 142, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨26, 143, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 143, 1, 0, 1, 0, 0, 0, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.s 22 0, .s 22 0]], [.s 8 2, .s 8 2]⟩,
    ⟨-4, 1, 11, 11, [[.f ⟨26, 143, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 143, 1, 0, 1, 0, 0, 0, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.s 22 0, .s 22 0], [.s 23 0, .s 23 0]], [.s 22 1, .s 22 1]⟩,
    ⟨-3, 1, 0, 5, [[.s 0 0, .s 0 0], [.s 1 0, .s 1 0], [.f ⟨12, 14, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨26, 134, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨9, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 0, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨12, 14, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨26, 134, 1, 0, 0, 0, 0, 0, 2⟩]⟩,
    ⟨-3, 1, 1, 5, [[.s 1 0, .s 1 0], [.s 15 0, .s 15 0], [.f ⟨9, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨9, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 1, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨9, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨10, 0, 1, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-3, 1, 2, 14, [[.s 2 0, .s 2 0], [.s 16 0, .s 16 0], [.f ⟨23, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨23, 0, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨9, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 2, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 16 2, .s 16 2]⟩,
    ⟨-3, 1, 3, 6, [[.s 3 0, .s 3 0], [.s 13 0, .s 13 0], [.s 17 0, .s 17 0], [.f ⟨9, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 3, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 13 1, .s 13 1]⟩,
    ⟨-3, 1, 4, 13, [[.s 4 0, .s 4 0], [.s 7 0, .s 7 0], [.s 14 0, .s 14 0], [.s 19 0, .s 19 0], [.f ⟨9, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 4, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 19 1, .s 19 1]⟩,
    ⟨-3, 1, 5, 7, [[.s 5 0, .s 5 0], [.s 15 0, .s 15 0], [.s 18 0, .s 18 0], [.f ⟨9, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨9, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 15 2, .s 15 2]⟩,
    ⟨-3, 1, 6, 8, [[.s 5 0, .s 5 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 20 0, .s 20 0], [.f ⟨9, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 17 2, .s 17 2]⟩,
    ⟨-3, 1, 7, 12, [[.s 7 0, .s 7 0], [.s 16 0, .s 16 0], [.s 21 0, .s 21 0], [.f ⟨9, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨9, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 7, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 21 1, .s 21 1]⟩,
    ⟨-3, 1, 8, 9, [[.s 8 0, .s 8 0], [.s 18 0, .s 18 0], [.s 22 0, .s 22 0], [.f ⟨9, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 8, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 18 3, .s 18 3]⟩,
    ⟨-3, 1, 9, 11, [[.s 9 0, .s 9 0], [.s 19 0, .s 19 0], [.s 23 0, .s 23 0], [.f ⟨9, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 9, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 23 1, .s 23 1]⟩,
    ⟨-3, 1, 10, 10, [[.s 10 0, .s 10 0], [.s 11 0, .s 11 0], [.s 20 0, .s 20 0], [.s 23 0, .s 23 0], [.f ⟨9, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 10, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 20 2, .s 20 2]⟩,
    ⟨-3, 1, 11, 10, [[.s 11 0, .s 11 0], [.s 21 0, .s 21 0], [.s 22 0, .s 22 0], [.f ⟨9, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 10, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨9, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨10, 11, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨9, 10, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨10, 10, 1, 0, 0, 0, 0, 0, 1⟩]⟩]⟩,
  ⟨2, -2, 1, -12, 0, [(0, 12, 3), (-1, -2, 3)], 0, 12, 3, 12, -1, -2, 3, 12,
   [⟨-16, 1, 0, 18, [[.s 132 0, .s 132 0, .s 132 0, .s 132 0], [.s 133 0, .s 133 0, .s 133 0, .s 133 0], [.f ⟨12, 26, 0, 0, 1, 0, 0, 0, 0⟩, .s 122 0, .f ⟨12, 26, 0, 1, 2, 0, 0, 0, 0⟩, .s 122 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0]], [.f ⟨12, 26, 0, 0, 1, 0, 0, 0, 2⟩, .s 122 2, .f ⟨12, 26, 0, 1, 2, 0, 0, 0, 2⟩, .s 122 2]⟩,
    ⟨-16, 1, 1, 18, [[.s 133 0, .s 133 0, .s 133 0, .s 133 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0]], [.s 12 1, .s 12 1, .s 12 1, .s 12 1]⟩,
    ⟨-16, 1, 2, 27, [[.s 134 0, .s 134 0, .s 134 0, .s 134 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0]], [.s 4 2, .s 4 2, .s 4 2, .s 4 2]⟩,
    ⟨-16, 1, 3, 19, [[.s 135 0, .s 135 0, .s 135 0, .s 135 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0]], [.s 1 1, .s 1 1, .s 1 1, .s 1 1]⟩,
    ⟨-16, 1, 4, 26, [[.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0]], [.s 7 1, .s 7 1, .s 7 1, .s 7 1]⟩,
    ⟨-16, 1, 5, 20, [[.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.s 3 2, .s 3 2, .s 3 2, .s 3 2]⟩,
    ⟨-16, 1, 6, 21, [[.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.s 5 2, .s 5 2, .s 5 2, .s 5 2]⟩,
    ⟨-16, 1, 7, 25, [[.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0]], [.s 9 1, .s 9 1, .s 9 1, .s 9 1]⟩,
    ⟨-16, 1, 8, 22, [[.s 140 0, .s 140 0, .s 140 0, .s 140 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0]], [.s 6 3, .s 6 3, .s 6 3, .s 6 3]⟩,
    ⟨-16, 1, 9, 24, [[.s 141 0, .s 141 0, .s 141 0, .s 141 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0]], [.s 11 1, .s 11 1, .s 11 1, .s 11 1]⟩,
    ⟨-16, 1, 10, 23, [[.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0]], [.s 8 2, .s 8 2, .s 8 2, .s 8 2]⟩,
    ⟨-16, 1, 11, 23, [[.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0]], [.s 22 1, .s 22 1, .s 22 1, .s 22 1]⟩,
    ⟨-15, 1, 0, 17, [[.s 0 0, .s 0 0, .s 0 0, .s 0 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.f ⟨12, 14, 0, 0, 1, 0, 0, 0, 0⟩, .s 134 0, .f ⟨12, 14, 0, 1, 2, 0, 0, 0, 0⟩, .s 134 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0]], [.f ⟨12, 14, 0, 0, 1, 0, 0, 0, 2⟩, .s 134 2, .f ⟨12, 14, 0, 1, 2, 0, 0, 0, 2⟩, .s 134 2]⟩,
    ⟨-15, 1, 1, 17, [[.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0]], [.s 24 1, .s 24 1, .s 24 1, .s 24 1]⟩,
    ⟨-15, 1, 2, 26, [[.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 36 0, .s 36 0, .s 36 0, .s 36 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0]], [.s 16 2, .s 16 2, .s 16 2, .s 16 2]⟩,
    ⟨-15, 1, 3, 18, [[.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0]], [.s 13 1, .s 13 1, .s 13 1, .s 13 1]⟩,
    ⟨-15, 1, 4, 25, [[.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0]], [.s 19 1, .s 19 1, .s 19 1, .s 19 1]⟩,
    ⟨-15, 1, 5, 19, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 15 2, .s 15 2, .s 15 2, .s 15 2]⟩,
    ⟨-15, 1, 6, 20, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 17 2, .s 17 2, .s 17 2, .s 17 2]⟩,
    ⟨-15, 1, 7, 24, [[.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0]], [.s 21 1, .s 21 1, .s 21 1, .s 21 1]⟩,
    ⟨-15, 1, 8, 21, [[.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0]], [.s 18 3, .s 18 3, .s 18 3, .s 18 3]⟩,
    ⟨-15, 1, 9, 23, [[.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0]], [.s 23 1, .s 23 1, .s 23 1, .s 23 1]⟩,
    ⟨-15, 1, 10, 22, [[.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0]], [.s 20 2, .s 20 2, .s 20 2, .s 20 2]⟩,
    ⟨-15, 1, 11, 22, [[.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0]], [.s 34 1, .s 34 1, .s 34 1, .s 34 1]⟩,
    ⟨-14, 1, 0, 16, [[.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.f ⟨12, 2, 0, 0, 1, 0, 0, 0, 0⟩, .s 2 0, .f ⟨12, 2, 0, 1, 2, 0, 0, 0, 0⟩, .s 2 0], [.s 36 0, .s 36 0, .s 36 0, .s 36 0]], [.f ⟨12, 2, 0, 0, 1, 0, 0, 0, 2⟩, .s 2 2, .f ⟨12, 2, 0, 1, 2, 0, 0, 0, 2⟩, .s 2 2]⟩,
    ⟨-14, 1, 1, 16, [[.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 36 0, .s 36 0, .s 36 0, .s 36 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0]], [.s 36 1, .s 36 1, .s 36 1, .s 36 1]⟩,
    ⟨-14, 1, 2, 25, [[.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 48 0, .s 48 0, .s 48 0, .s 48 0], [.s 38 0, .s 38 0, .s 38 0, .s 38 0]], [.s 28 2, .s 28 2, .s 28 2, .s 28 2]⟩,
    ⟨-14, 1, 3, 17, [[.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0]], [.s 25 1, .s 25 1, .s 25 1, .s 25 1]⟩,
    ⟨-14, 1, 4, 24, [[.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0]], [.s 31 1, .s 31 1, .s 31 1, .s 31 1]⟩,
    ⟨-14, 1, 5, 18, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0]], [.s 27 2, .s 27 2, .s 27 2, .s 27 2]⟩,
    ⟨-14, 1, 6, 19, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0]], [.s 29 2, .s 29 2, .s 29 2, .s 29 2]⟩,
    ⟨-14, 1, 7, 23, [[.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0]], [.s 33 1, .s 33 1, .s 33 1, .s 33 1]⟩,
    ⟨-14, 1, 8, 20, [[.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0]], [.s 30 3, .s 30 3, .s 30 3, .s 30 3]⟩,
    ⟨-14, 1, 9, 22, [[.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0]], [.s 35 1, .s 35 1, .s 35 1, .s 35 1]⟩,
    ⟨-14, 1, 10, 21, [[.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0]], [.s 32 2, .s 32 2, .s 32 2, .s 32 2]⟩,
    ⟨-14, 1, 11, 21, [[.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0]], [.s 46 1, .s 46 1, .s 46 1, .s 46 1]⟩,
    ⟨-13, 1, 0, 15, [[.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.f ⟨12, 134, 0, 0, 0, 0, 0, 0, 0⟩, .s 14 0, .f ⟨12, 134, 0, 1, 1, 0, 0, 0, 0⟩, .s 14 0], [.s 48 0, .s 48 0, .s 48 0, .s 48 0]], [.f ⟨12, 134, 0, 0, 0, 0, 0, 0, 2⟩, .s 14 2, .f ⟨12, 134, 0, 1, 1, 0, 0, 0, 2⟩, .s 14 2]⟩,
    ⟨-13, 1, 1, 15, [[.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 48 0, .s 48 0, .s 48 0, .s 48 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0]], [.s 48 1, .s 48 1, .s 48 1, .s 48 1]⟩,
    ⟨-13, 1, 2, 24, [[.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 60 0, .s 60 0, .s 60 0, .s 60 0], [.s 50 0, .s 50 0, .s 50 0, .s 50 0]], [.s 40 2, .s 40 2, .s 40 2, .s 40 2]⟩,
    ⟨-13, 1, 3, 16, [[.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0]], [.s 37 1, .s 37 1, .s 37 1, .s 37 1]⟩,
    ⟨-13, 1, 4, 23, [[.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 38 0, .s 38 0, .s 38 0, .s 38 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0]], [.s 43 1, .s 43 1, .s 43 1, .s 43 1]⟩,
    ⟨-13, 1, 5, 17, [[.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0]], [.s 39 2, .s 39 2, .s 39 2, .s 39 2]⟩,
    ⟨-13, 1, 6, 18, [[.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0]], [.s 41 2, .s 41 2, .s 41 2, .s 41 2]⟩,
    ⟨-13, 1, 7, 22, [[.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0]], [.s 45 1, .s 45 1, .s 45 1, .s 45 1]⟩,
    ⟨-13, 1, 8, 19, [[.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0]], [.s 42 3, .s 42 3, .s 42 3, .s 42 3]⟩,
    ⟨-13, 1, 9, 21, [[.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0]], [.s 47 1, .s 47 1, .s 47 1, .s 47 1]⟩,
    ⟨-13, 1, 10, 20, [[.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0]], [.s 44 2, .s 44 2, .s 44 2, .s 44 2]⟩,
    ⟨-13, 1, 11, 20, [[.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0]], [.s 58 1, .s 58 1, .s 58 1, .s 58 1]⟩,
    ⟨-12, 1, 0, 14, [[.s 36 0, .s 36 0, .s 36 0, .s 36 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.f ⟨12, 122, 0, 0, 0, 0, 0, 0, 0⟩, .s 26 0, .f ⟨12, 122, 0, 1, 1, 0, 0, 0, 0⟩, .s 26 0], [.s 60 0, .s 60 0, .s 60 0, .s 60 0]], [.f ⟨12, 122, 0, 0, 0, 0, 0, 0, 2⟩, .s 26 2, .f ⟨12, 122, 0, 1, 1, 0, 0, 0, 2⟩, .s 26 2]⟩,
    ⟨-12, 1, 1, 14, [[.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 60 0, .s 60 0, .s 60 0, .s 60 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0]], [.s 60 1, .s 60 1, .s 60 1, .s 60 1]⟩,
    ⟨-12, 1, 2, 23, [[.s 38 0, .s 38 0, .s 38 0, .s 38 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 72 0, .s 72 0, .s 72 0, .s 72 0], [.s 62 0, .s 62 0, .s 62 0, .s 62 0]], [.s 52 2, .s 52 2, .s 52 2, .s 52 2]⟩,
    ⟨-12, 1, 3, 15, [[.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0]], [.s 49 1, .s 49 1, .s 49 1, .s 49 1]⟩,
    ⟨-12, 1, 4, 22, [[.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 50 0, .s 50 0, .s 50 0, .s 50 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0]], [.s 55 1, .s 55 1, .s 55 1, .s 55 1]⟩,
    ⟨-12, 1, 5, 16, [[.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0]], [.s 51 2, .s 51 2, .s 51 2, .s 51 2]⟩,
    ⟨-12, 1, 6, 17, [[.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0]], [.s 53 2, .s 53 2, .s 53 2, .s 53 2]⟩,
    ⟨-12, 1, 7, 21, [[.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0]], [.s 57 1, .s 57 1, .s 57 1, .s 57 1]⟩,
    ⟨-12, 1, 8, 18, [[.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0]], [.s 54 3, .s 54 3, .s 54 3, .s 54 3]⟩,
    ⟨-12, 1, 9, 20, [[.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0]], [.s 59 1, .s 59 1, .s 59 1, .s 59 1]⟩,
    ⟨-12, 1, 10, 19, [[.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0]], [.s 56 2, .s 56 2, .s 56 2, .s 56 2]⟩,
    ⟨-12, 1, 11, 19, [[.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0]], [.s 70 1, .s 70 1, .s 70 1, .s 70 1]⟩,
    ⟨-11, 1, 0, 13, [[.s 48 0, .s 48 0, .s 48 0, .s 48 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.f ⟨12, 110, 0, 0, 0, 0, 0, 0, 0⟩, .s 38 0, .f ⟨12, 110, 0, 1, 1, 0, 0, 0, 0⟩, .s 38 0], [.s 72 0, .s 72 0, .s 72 0, .s 72 0]], [.f ⟨12, 110, 0, 0, 0, 0, 0, 0, 2⟩, .s 38 2, .f ⟨12, 110, 0, 1, 1, 0, 0, 0, 2⟩, .s 38 2]⟩,
    ⟨-11, 1, 1, 13, [[.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 72 0, .s 72 0, .s 72 0, .s 72 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0]], [.s 72 1, .s 72 1, .s 72 1, .s 72 1]⟩,
    ⟨-11, 1, 2, 22, [[.s 50 0, .s 50 0, .s 50 0, .s 50 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 84 0, .s 84 0, .s 84 0, .s 84 0], [.s 74 0, .s 74 0, .s 74 0, .s 74 0]], [.s 64 2, .s 64 2, .s 64 2, .s 64 2]⟩,
    ⟨-11, 1, 3, 14, [[.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0]], [.s 61 1, .s 61 1, .s 61 1, .s 61 1]⟩,
    ⟨-11, 1, 4, 21, [[.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 62 0, .s 62 0, .s 62 0, .s 62 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0]], [.s 67 1, .s 67 1, .s 67 1, .s 67 1]⟩,
    ⟨-11, 1, 5, 15, [[.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0]], [.s 63 2, .s 63 2, .s 63 2, .s 63 2]⟩,
    ⟨-11, 1, 6, 16, [[.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0]], [.s 65 2, .s 65 2, .s 65 2, .s 65 2]⟩,
    ⟨-11, 1, 7, 20, [[.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0]], [.s 69 1, .s 69 1, .s 69 1, .s 69 1]⟩,
    ⟨-11, 1, 8, 17, [[.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0]], [.s 66 3, .s 66 3, .s 66 3, .s 66 3]⟩,
    ⟨-11, 1, 9, 19, [[.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0]], [.s 71 1, .s 71 1, .s 71 1, .s 71 1]⟩,
    ⟨-11, 1, 10, 18, [[.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0]], [.s 68 2, .s 68 2, .s 68 2, .s 68 2]⟩,
    ⟨-11, 1, 11, 18, [[.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0]], [.s 82 1, .s 82 1, .s 82 1, .s 82 1]⟩,
    ⟨-10, 1, 0, 12, [[.s 60 0, .s 60 0, .s 60 0, .s 60 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.f ⟨12, 98, 0, 0, 0, 0, 0, 0, 0⟩, .s 50 0, .f ⟨12, 98, 0, 1, 1, 0, 0, 0, 0⟩, .s 50 0], [.s 84 0, .s 84 0, .s 84 0, .s 84 0]], [.f ⟨12, 98, 0, 0, 0, 0, 0, 0, 2⟩, .s 50 2, .f ⟨12, 98, 0, 1, 1, 0, 0, 0, 2⟩, .s 50 2]⟩,
    ⟨-10, 1, 1, 12, [[.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 84 0, .s 84 0, .s 84 0, .s 84 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0]], [.s 84 1, .s 84 1, .s 84 1, .s 84 1]⟩,
    ⟨-10, 1, 2, 21, [[.s 62 0, .s 62 0, .s 62 0, .s 62 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 96 0, .s 96 0, .s 96 0, .s 96 0], [.s 86 0, .s 86 0, .s 86 0, .s 86 0]], [.s 76 2, .s 76 2, .s 76 2, .s 76 2]⟩,
    ⟨-10, 1, 3, 13, [[.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0]], [.s 73 1, .s 73 1, .s 73 1, .s 73 1]⟩,
    ⟨-10, 1, 4, 20, [[.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 74 0, .s 74 0, .s 74 0, .s 74 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0]], [.s 79 1, .s 79 1, .s 79 1, .s 79 1]⟩,
    ⟨-10, 1, 5, 14, [[.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0]], [.s 75 2, .s 75 2, .s 75 2, .s 75 2]⟩,
    ⟨-10, 1, 6, 15, [[.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0]], [.s 77 2, .s 77 2, .s 77 2, .s 77 2]⟩,
    ⟨-10, 1, 7, 19, [[.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0]], [.s 81 1, .s 81 1, .s 81 1, .s 81 1]⟩,
    ⟨-10, 1, 8, 16, [[.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0]], [.s 78 3, .s 78 3, .s 78 3, .s 78 3]⟩,
    ⟨-10, 1, 9, 18, [[.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0]], [.s 83 1, .s 83 1, .s 83 1, .s 83 1]⟩,
    ⟨-10, 1, 10, 17, [[.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0]], [.s 80 2, .s 80 2, .s 80 2, .s 80 2]⟩,
    ⟨-10, 1, 11, 17, [[.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0]], [.s 94 1, .s 94 1, .s 94 1, .s 94 1]⟩,
    ⟨-9, 1, 0, 11, [[.s 72 0, .s 72 0, .s 72 0, .s 72 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.f ⟨12, 86, 0, 0, 0, 0, 0, 0, 0⟩, .s 62 0, .f ⟨12, 86, 0, 1, 1, 0, 0, 0, 0⟩, .s 62 0], [.s 96 0, .s 96 0, .s 96 0, .s 96 0]], [.f ⟨12, 86, 0, 0, 0, 0, 0, 0, 2⟩, .s 62 2, .f ⟨12, 86, 0, 1, 1, 0, 0, 0, 2⟩, .s 62 2]⟩,
    ⟨-9, 1, 1, 11, [[.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 96 0, .s 96 0, .s 96 0, .s 96 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0]], [.s 96 1, .s 96 1, .s 96 1, .s 96 1]⟩,
    ⟨-9, 1, 2, 20, [[.s 74 0, .s 74 0, .s 74 0, .s 74 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 108 0, .s 108 0, .s 108 0, .s 108 0], [.s 98 0, .s 98 0, .s 98 0, .s 98 0]], [.s 88 2, .s 88 2, .s 88 2, .s 88 2]⟩,
    ⟨-9, 1, 3, 12, [[.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0]], [.s 85 1, .s 85 1, .s 85 1, .s 85 1]⟩,
    ⟨-9, 1, 4, 19, [[.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 86 0, .s 86 0, .s 86 0, .s 86 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0]], [.s 91 1, .s 91 1, .s 91 1, .s 91 1]⟩,
    ⟨-9, 1, 5, 13, [[.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0]], [.s 87 2, .s 87 2, .s 87 2, .s 87 2]⟩,
    ⟨-9, 1, 6, 14, [[.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0]], [.s 89 2, .s 89 2, .s 89 2, .s 89 2]⟩,
    ⟨-9, 1, 7, 18, [[.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0]], [.s 93 1, .s 93 1, .s 93 1, .s 93 1]⟩,
    ⟨-9, 1, 8, 15, [[.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0]], [.s 90 3, .s 90 3, .s 90 3, .s 90 3]⟩,
    ⟨-9, 1, 9, 17, [[.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0]], [.s 95 1, .s 95 1, .s 95 1, .s 95 1]⟩,
    ⟨-9, 1, 10, 16, [[.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0]], [.s 92 2, .s 92 2, .s 92 2, .s 92 2]⟩,
    ⟨-9, 1, 11, 16, [[.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0]], [.s 106 1, .s 106 1, .s 106 1, .s 106 1]⟩,
    ⟨-8, 1, 0, 10, [[.s 84 0, .s 84 0, .s 84 0, .s 84 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.f ⟨12, 74, 0, 0, 0, 0, 0, 0, 0⟩, .s 74 0, .f ⟨12, 74, 0, 1, 1, 0, 0, 0, 0⟩, .s 74 0], [.s 108 0, .s 108 0, .s 108 0, .s 108 0]], [.f ⟨12, 74, 0, 0, 0, 0, 0, 0, 2⟩, .s 74 2, .f ⟨12, 74, 0, 1, 1, 0, 0, 0, 2⟩, .s 74 2]⟩,
    ⟨-8, 1, 1, 10, [[.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 108 0, .s 108 0, .s 108 0, .s 108 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0]], [.s 108 1, .s 108 1, .s 108 1, .s 108 1]⟩,
    ⟨-8, 1, 2, 19, [[.s 86 0, .s 86 0, .s 86 0, .s 86 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 120 0, .s 120 0, .s 120 0, .s 120 0], [.s 110 0, .s 110 0, .s 110 0, .s 110 0]], [.s 100 2, .s 100 2, .s 100 2, .s 100 2]⟩,
    ⟨-8, 1, 3, 11, [[.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0]], [.s 97 1, .s 97 1, .s 97 1, .s 97 1]⟩,
    ⟨-8, 1, 4, 18, [[.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 98 0, .s 98 0, .s 98 0, .s 98 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0]], [.s 103 1, .s 103 1, .s 103 1, .s 103 1]⟩,
    ⟨-8, 1, 5, 12, [[.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0]], [.s 99 2, .s 99 2, .s 99 2, .s 99 2]⟩,
    ⟨-8, 1, 6, 13, [[.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0]], [.s 101 2, .s 101 2, .s 101 2, .s 101 2]⟩,
    ⟨-8, 1, 7, 17, [[.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0]], [.s 105 1, .s 105 1, .s 105 1, .s 105 1]⟩,
    ⟨-8, 1, 8, 14, [[.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0]], [.s 102 3, .s 102 3, .s 102 3, .s 102 3]⟩,
    ⟨-8, 1, 9, 16, [[.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0]], [.s 107 1, .s 107 1, .s 107 1, .s 107 1]⟩,
    ⟨-8, 1, 10, 15, [[.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0]], [.s 104 2, .s 104 2, .s 104 2, .s 104 2]⟩,
    ⟨-8, 1, 11, 15, [[.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0]], [.s 118 1, .s 118 1, .s 118 1, .s 118 1]⟩,
    ⟨-7, 1, 0, 9, [[.s 96 0, .s 96 0, .s 96 0, .s 96 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.f ⟨12, 62, 0, 0, 0, 0, 0, 0, 0⟩, .s 86 0, .f ⟨12, 62, 0, 1, 1, 0, 0, 0, 0⟩, .s 86 0], [.s 120 0, .s 120 0, .s 120 0, .s 120 0]], [.f ⟨12, 62, 0, 0, 0, 0, 0, 0, 2⟩, .s 86 2, .f ⟨12, 62, 0, 1, 1, 0, 0, 0, 2⟩, .s 86 2]⟩,
    ⟨-7, 1, 1, 9, [[.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 120 0, .s 120 0, .s 120 0, .s 120 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0]], [.s 120 1, .s 120 1, .s 120 1, .s 120 1]⟩,
    ⟨-7, 1, 2, 18, [[.s 98 0, .s 98 0, .s 98 0, .s 98 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 132 0, .s 132 0, .s 132 0, .s 132 0], [.s 122 0, .s 122 0, .s 122 0, .s 122 0]], [.s 112 2, .s 112 2, .s 112 2, .s 112 2]⟩,
    ⟨-7, 1, 3, 10, [[.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0]], [.s 109 1, .s 109 1, .s 109 1, .s 109 1]⟩,
    ⟨-7, 1, 4, 17, [[.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 110 0, .s 110 0, .s 110 0, .s 110 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0]], [.s 115 1, .s 115 1, .s 115 1, .s 115 1]⟩,
    ⟨-7, 1, 5, 11, [[.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0]], [.s 111 2, .s 111 2, .s 111 2, .s 111 2]⟩,
    ⟨-7, 1, 6, 12, [[.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0]], [.s 113 2, .s 113 2, .s 113 2, .s 113 2]⟩,
    ⟨-7, 1, 7, 16, [[.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0]], [.s 117 1, .s 117 1, .s 117 1, .s 117 1]⟩,
    ⟨-7, 1, 8, 13, [[.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0]], [.s 114 3, .s 114 3, .s 114 3, .s 114 3]⟩,
    ⟨-7, 1, 9, 15, [[.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0]], [.s 119 1, .s 119 1, .s 119 1, .s 119 1]⟩,
    ⟨-7, 1, 10, 14, [[.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0]], [.s 116 2, .s 116 2, .s 116 2, .s 116 2]⟩,
    ⟨-7, 1, 11, 14, [[.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0]], [.s 130 1, .s 130 1, .s 130 1, .s 130 1]⟩,
    ⟨-6, 1, 0, 8, [[.s 108 0, .s 108 0, .s 108 0, .s 108 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.f ⟨12, 50, 0, 0, 0, 0, 0, 0, 0⟩, .s 98 0, .f ⟨12, 50, 0, 1, 1, 0, 0, 0, 0⟩, .s 98 0], [.s 132 0, .s 132 0, .s 132 0, .s 132 0]], [.f ⟨12, 50, 0, 0, 0, 0, 0, 0, 2⟩, .s 98 2, .f ⟨12, 50, 0, 1, 1, 0, 0, 0, 2⟩, .s 98 2]⟩,
    ⟨-6, 1, 1, 8, [[.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 132 0, .s 132 0, .s 132 0, .s 132 0], [.s 133 0, .s 133 0, .s 133 0, .s 133 0]], [.s 132 1, .s 132 1, .s 132 1, .s 132 1]⟩,
    ⟨-6, 1, 2, 17, [[.s 110 0, .s 110 0, .s 110 0, .s 110 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.f ⟨25, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 0, 1, 0, 2, 0, 0, 0, 0⟩, .s 0 0, .s 0 0], [.s 134 0, .s 134 0, .s 134 0, .s 134 0]], [.s 124 2, .s 124 2, .s 124 2, .s 124 2]⟩,
    ⟨-6, 1, 3, 9, [[.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0]], [.s 121 1, .s 121 1, .s 121 1, .s 121 1]⟩,
    ⟨-6, 1, 4, 16, [[.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 122 0, .s 122 0, .s 122 0, .s 122 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0]], [.s 127 1, .s 127 1, .s 127 1, .s 127 1]⟩,
    ⟨-6, 1, 5, 10, [[.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0]], [.s 123 2, .s 123 2, .s 123 2, .s 123 2]⟩,
    ⟨-6, 1, 6, 11, [[.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0]], [.s 125 2, .s 125 2, .s 125 2, .s 125 2]⟩,
    ⟨-6, 1, 7, 15, [[.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0]], [.s 129 1, .s 129 1, .s 129 1, .s 129 1]⟩,
    ⟨-6, 1, 8, 12, [[.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0]], [.s 126 3, .s 126 3, .s 126 3, .s 126 3]⟩,
    ⟨-6, 1, 9, 14, [[.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0]], [.s 131 1, .s 131 1, .s 131 1, .s 131 1]⟩,
    ⟨-6, 1, 10, 13, [[.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0]], [.s 128 2, .s 128 2, .s 128 2, .s 128 2]⟩,
    ⟨-6, 1, 11, 13, [[.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0]], [.s 142 1, .s 142 1, .s 142 1, .s 142 1]⟩,
    ⟨-5, 1, 0, 7, [[.s 120 0, .s 120 0, .s 120 0, .s 120 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.f ⟨12, 38, 0, 0, 0, 0, 0, 0, 0⟩, .s 110 0, .f ⟨12, 38, 0, 1, 1, 0, 0, 0, 0⟩, .s 110 0], [.f ⟨25, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 0 0, .s 0 0]], [.f ⟨12, 38, 0, 0, 0, 0, 0, 0, 2⟩, .s 110 2, .f ⟨12, 38, 0, 1, 1, 0, 0, 0, 2⟩, .s 110 2]⟩,
    ⟨-5, 1, 1, 7, [[.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0], [.f ⟨25, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 0, 1, 0, 1, 0, 0, 0, 0⟩, .s 0 0, .s 0 0], [.f ⟨25, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 1, 1, 0, 1, 0, 0, 0, 0⟩, .s 1 0, .s 1 0]], [.f ⟨25, 0, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨25, 0, 1, 0, 1, 0, 0, 0, 1⟩, .s 0 1, .s 0 1]⟩,
    ⟨-5, 1, 2, 16, [[.s 122 0, .s 122 0, .s 122 0, .s 122 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.f ⟨25, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨25, 12, 1, 0, 2, 0, 0, 0, 0⟩, .s 12 0, .s 12 0], [.f ⟨25, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 2, 1, 0, 1, 0, 0, 0, 0⟩, .s 2 0, .s 2 0]], [.s 136 2, .s 136 2, .s 136 2, .s 136 2]⟩,
    ⟨-5, 1, 3, 8, [[.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 133 0, .s 133 0, .s 133 0, .s 133 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.f ⟨25, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 3, 1, 0, 1, 0, 0, 0, 0⟩, .s 3 0, .s 3 0]], [.s 133 1, .s 133 1, .s 133 1, .s 133 1]⟩,
    ⟨-5, 1, 4, 15, [[.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 134 0, .s 134 0, .s 134 0, .s 134 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.f ⟨25, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 4 0, .s 4 0]], [.s 139 1, .s 139 1, .s 139 1, .s 139 1]⟩,
    ⟨-5, 1, 5, 9, [[.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0], [.f ⟨25, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 5, 1, 0, 1, 0, 0, 0, 0⟩, .s 5 0, .s 5 0], [.f ⟨25, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 6 0, .s 6 0]], [.s 135 2, .s 135 2, .s 135 2, .s 135 2]⟩,
    ⟨-5, 1, 6, 10, [[.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0], [.f ⟨25, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 6, 1, 0, 1, 0, 0, 0, 0⟩, .s 6 0, .s 6 0]], [.s 137 2, .s 137 2, .s 137 2, .s 137 2]⟩,
    ⟨-5, 1, 7, 14, [[.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0], [.f ⟨25, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 4, 1, 0, 1, 0, 0, 0, 0⟩, .s 4 0, .s 4 0], [.f ⟨25, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 7, 1, 0, 1, 0, 0, 0, 0⟩, .s 7 0, .s 7 0]], [.s 141 1, .s 141 1, .s 141 1, .s 141 1]⟩,
    ⟨-5, 1, 8, 11, [[.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.f ⟨25, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 8, 1, 0, 1, 0, 0, 0, 0⟩, .s 8 0, .s 8 0]], [.s 138 3, .s 138 3, .s 138 3, .s 138 3]⟩,
    ⟨-5, 1, 9, 13, [[.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.f ⟨25, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 9, 1, 0, 1, 0, 0, 0, 0⟩, .s 9 0, .s 9 0]], [.s 143 1, .s 143 1, .s 143 1, .s 143 1]⟩,
    ⟨-5, 1, 10, 12, [[.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.f ⟨25, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 10 0, .s 10 0]], [.s 140 2, .s 140 2, .s 140 2, .s 140 2]⟩,
    ⟨-5, 1, 11, 12, [[.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.f ⟨25, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 10, 1, 0, 1, 0, 0, 0, 0⟩, .s 10 0, .s 10 0], [.f ⟨25, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨25, 11, 1, 0, 1, 0, 0, 0, 0⟩, .s 11 0, .s 11 0]], [.f ⟨25, 10, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨25, 10, 1, 0, 1, 0, 0, 0, 1⟩, .s 10 1, .s 10 1]⟩]⟩,
  ⟨1, -1, -1, 0, 0, [(0, -12, 3), (-1, 1, 1), (1, -1, -2)], 0, -12, 3, 12, 0, 0, 0, 0,
   [⟨-3, -1, 0, 23, [[.f ⟨28, 132, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 132, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨28, 133, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 133, 0, 0, 0, 1, 0, 1, 0⟩], [.s 14 0, .s 14 0], [.s 12 0, .s 12 0]], [.f ⟨28, 133, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨28, 133, 0, 0, 0, 1, 0, 1, 2⟩]⟩,
    ⟨-3, -1, 1, 21, [[.f ⟨28, 133, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 133, 0, 0, 0, 1, 0, 1, 0⟩], [.s 3 0, .s 3 0], [.s 12 0, .s 12 0], [.s 13 0, .s 13 0]], [.s 3 1, .s 3 1]⟩,
    ⟨-3, -1, 2, 13, [[.f ⟨28, 134, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 134, 0, 0, 0, 1, 0, 1, 0⟩], [.s 4 0, .s 4 0], [.f ⟨12, 12, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 132, 0, 0, 0, 1, 0, 0, 0⟩], [.s 14 0, .s 14 0]], [.f ⟨12, 12, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨28, 132, 0, 0, 0, 1, 0, 0, 2⟩]⟩,
    ⟨-3, -1, 3, 20, [[.f ⟨28, 135, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 135, 0, 0, 0, 1, 0, 1, 0⟩], [.s 1 0, .s 1 0], [.s 5 0, .s 5 0], [.s 15 0, .s 15 0]], [.s 5 1, .s 5 1]⟩,
    ⟨-3, -1, 4, 14, [[.f ⟨28, 136, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 136, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨28, 139, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 139, 0, 0, 0, 1, 0, 1, 0⟩], [.s 2 0, .s 2 0], [.s 7 0, .s 7 0], [.s 16 0, .s 16 0]], [.s 2 1, .s 2 1]⟩,
    ⟨-3, -1, 5, 19, [[.f ⟨28, 137, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 137, 0, 0, 0, 1, 0, 1, 0⟩], [.s 3 0, .s 3 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 18 0, .s 18 0]], [.s 18 0, .s 18 0]⟩,
    ⟨-3, -1, 6, 19, [[.f ⟨28, 137, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 137, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨28, 138, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 138, 0, 0, 0, 1, 0, 1, 0⟩], [.s 5 0, .s 5 0], [.s 8 0, .s 8 0], [.s 18 0, .s 18 0]], [.s 8 1, .s 8 1]⟩,
    ⟨-3, -1, 7, 14, [[.f ⟨28, 139, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 139, 0, 0, 0, 1, 0, 1, 0⟩], [.s 4 0, .s 4 0], [.s 9 0, .s 9 0], [.s 16 0, .s 16 0], [.s 19 0, .s 19 0]], [.s 16 1, .s 16 1]⟩,
    ⟨-3, -1, 8, 18, [[.f ⟨28, 140, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 140, 0, 0, 0, 1, 0, 1, 0⟩], [.s 6 0, .s 6 0], [.s 10 0, .s 10 0], [.s 20 0, .s 20 0]], [.s 10 2, .s 10 2]⟩,
    ⟨-3, -1, 9, 15, [[.f ⟨28, 141, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 141, 0, 0, 0, 1, 0, 1, 0⟩], [.s 7 0, .s 7 0], [.s 11 0, .s 11 0], [.s 21 0, .s 21 0]], [.s 7 2, .s 7 2]⟩,
    ⟨-3, -1, 10, 17, [[.f ⟨28, 142, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 142, 0, 0, 0, 1, 0, 1, 0⟩], [.f ⟨28, 143, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 143, 0, 0, 0, 1, 0, 1, 0⟩], [.s 8 0, .s 8 0], [.s 11 0, .s 11 0], [.s 22 0, .s 22 0]], [.s 11 2, .s 11 2]⟩,
    ⟨-3, -1, 11, 16, [[.f ⟨28, 143, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨28, 143, 0, 0, 0, 1, 0, 1, 0⟩], [.s 9 0, .s 9 0], [.s 10 0, .s 10 0], [.s 22 0, .s 22 0], [.s 23 0, .s 23 0]], [.s 9 2, .s 9 2]⟩,
    ⟨-2, -1, 0, 22, [[.s 0 0, .s 0 0], [.s 1 0, .s 1 0], [.f ⟨2, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 2, 1, 0, 1, 0, 0, 0, 0⟩], [.f ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 1 2, .s 1 2]⟩,
    ⟨-2, -1, 1, 21, [[.s 1 0, .s 1 0], [.s 15 0, .s 15 0], [.f ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 0, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨1, 1, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 1, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 15 1, .s 15 1]⟩,
    ⟨-2, -1, 2, 12, [[.s 2 0, .s 2 0], [.s 16 0, .s 16 0], [.f ⟨12, 0, 0, 0, 0, 0, 0, 0, 0⟩, .s 0 0], [.f ⟨1, 2, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 2, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨12, 0, 0, 0, 0, 0, 0, 0, 2⟩, .s 0 2]⟩,
    ⟨-2, -1, 3, 20, [[.s 3 0, .s 3 0], [.s 13 0, .s 13 0], [.s 17 0, .s 17 0], [.f ⟨1, 3, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 3, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 17 1, .s 17 1]⟩,
    ⟨-2, -1, 4, 13, [[.s 4 0, .s 4 0], [.s 7 0, .s 7 0], [.s 14 0, .s 14 0], [.s 19 0, .s 19 0], [.f ⟨1, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 4, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 14 1, .s 14 1]⟩,
    ⟨-2, -1, 5, 19, [[.s 5 0, .s 5 0], [.s 15 0, .s 15 0], [.s 18 0, .s 18 0], [.f ⟨1, 5, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 5, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨1, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 18 2, .s 18 2]⟩,
    ⟨-2, -1, 6, 18, [[.s 5 0, .s 5 0], [.s 6 0, .s 6 0], [.s 17 0, .s 17 0], [.s 20 0, .s 20 0], [.f ⟨1, 6, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 6, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 20 1, .s 20 1]⟩,
    ⟨-2, -1, 7, 13, [[.s 7 0, .s 7 0], [.s 16 0, .s 16 0], [.s 21 0, .s 21 0], [.f ⟨1, 4, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 4, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨1, 7, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 7, 1, 0, 0, 0, 0, 0, 0⟩]], [.f ⟨1, 4, 0, 0, 0, 0, 0, 0, 1⟩, .f ⟨2, 4, 1, 0, 0, 0, 0, 0, 1⟩]⟩,
    ⟨-2, -1, 8, 17, [[.s 8 0, .s 8 0], [.s 18 0, .s 18 0], [.s 22 0, .s 22 0], [.f ⟨1, 8, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 8, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 22 2, .s 22 2]⟩,
    ⟨-2, -1, 9, 14, [[.s 9 0, .s 9 0], [.s 19 0, .s 19 0], [.s 23 0, .s 23 0], [.f ⟨1, 9, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 9, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 19 2, .s 19 2]⟩,
    ⟨-2, -1, 10, 16, [[.s 10 0, .s 10 0], [.s 11 0, .s 11 0], [.s 20 0, .s 20 0], [.s 23 0, .s 23 0], [.f ⟨1, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 10, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 23 2, .s 23 2]⟩,
    ⟨-2, -1, 11, 15, [[.s 11 0, .s 11 0], [.s 21 0, .s 21 0], [.s 22 0, .s 22 0], [.f ⟨1, 10, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 10, 1, 0, 0, 0, 0, 0, 0⟩], [.f ⟨1, 11, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨2, 11, 1, 0, 0, 0, 0, 0, 0⟩]], [.s 21 2, .s 21 2]⟩]⟩,
  ⟨2, -12, 0, -1, -1, [(-1, 1, 3), (0, -12, 3)], -1, 1, 3, 12, 0, -12, 3, 12,
   [⟨-15, -1, 0, 35, [[.s 132 0, .s 132 0, .s 132 0, .s 132 0], [.s 133 0, .s 133 0, .s 133 0, .s 133 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0]], [.s 133 2, .s 133 2, .s 133 2, .s 133 2]⟩,
    ⟨-15, -1, 1, 33, [[.s 133 0, .s 133 0, .s 133 0, .s 133 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0]], [.s 3 1, .s 3 1, .s 3 1, .s 3 1]⟩,
    ⟨-15, -1, 2, 25, [[.s 134 0, .s 134 0, .s 134 0, .s 134 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.f ⟨12, 12, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 12, 1, 0, 2, 0, 0, 0, 0⟩, .s 132 0, .s 132 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0]], [.f ⟨12, 12, 0, 0, 1, 0, 0, 0, 2⟩, .f ⟨12, 12, 1, 0, 2, 0, 0, 0, 2⟩, .s 132 2, .s 132 2]⟩,
    ⟨-15, -1, 3, 32, [[.s 135 0, .s 135 0, .s 135 0, .s 135 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0]], [.s 5 1, .s 5 1, .s 5 1, .s 5 1]⟩,
    ⟨-15, -1, 4, 26, [[.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0]], [.s 2 1, .s 2 1, .s 2 1, .s 2 1]⟩,
    ⟨-15, -1, 5, 31, [[.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.s 17 0, .s 17 0, .s 17 0, .s 17 0]⟩,
    ⟨-15, -1, 6, 31, [[.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0], [.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0]], [.s 8 1, .s 8 1, .s 8 1, .s 8 1]⟩,
    ⟨-15, -1, 7, 26, [[.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0]], [.s 16 1, .s 16 1, .s 16 1, .s 16 1]⟩,
    ⟨-15, -1, 8, 30, [[.s 140 0, .s 140 0, .s 140 0, .s 140 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0]], [.s 10 2, .s 10 2, .s 10 2, .s 10 2]⟩,
    ⟨-15, -1, 9, 27, [[.s 141 0, .s 141 0, .s 141 0, .s 141 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0]], [.s 7 2, .s 7 2, .s 7 2, .s 7 2]⟩,
    ⟨-15, -1, 10, 29, [[.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0]], [.s 11 2, .s 11 2, .s 11 2, .s 11 2]⟩,
    ⟨-15, -1, 11, 28, [[.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0]], [.s 9 2, .s 9 2, .s 9 2, .s 9 2]⟩,
    ⟨-14, -1, 0, 34, [[.s 0 0, .s 0 0, .s 0 0, .s 0 0], [.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0]], [.s 1 2, .s 1 2, .s 1 2, .s 1 2]⟩,
    ⟨-14, -1, 1, 32, [[.s 1 0, .s 1 0, .s 1 0, .s 1 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0]], [.s 15 1, .s 15 1, .s 15 1, .s 15 1]⟩,
    ⟨-14, -1, 2, 24, [[.s 2 0, .s 2 0, .s 2 0, .s 2 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.f ⟨12, 0, 0, 0, 1, 0, 0, 0, 0⟩, .f ⟨12, 0, 1, 0, 2, 0, 0, 0, 0⟩, .s 0 0, .s 0 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0]], [.f ⟨12, 0, 0, 0, 1, 0, 0, 0, 2⟩, .f ⟨12, 0, 1, 0, 2, 0, 0, 0, 2⟩, .s 0 2, .s 0 2]⟩,
    ⟨-14, -1, 3, 31, [[.s 3 0, .s 3 0, .s 3 0, .s 3 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0]], [.s 17 1, .s 17 1, .s 17 1, .s 17 1]⟩,
    ⟨-14, -1, 4, 25, [[.s 4 0, .s 4 0, .s 4 0, .s 4 0], [.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0]], [.s 14 1, .s 14 1, .s 14 1, .s 14 1]⟩,
    ⟨-14, -1, 5, 30, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 29 0, .s 29 0, .s 29 0, .s 29 0]⟩,
    ⟨-14, -1, 6, 30, [[.s 5 0, .s 5 0, .s 5 0, .s 5 0], [.s 6 0, .s 6 0, .s 6 0, .s 6 0], [.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0]], [.s 20 1, .s 20 1, .s 20 1, .s 20 1]⟩,
    ⟨-14, -1, 7, 25, [[.s 7 0, .s 7 0, .s 7 0, .s 7 0], [.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0]], [.s 28 1, .s 28 1, .s 28 1, .s 28 1]⟩,
    ⟨-14, -1, 8, 29, [[.s 8 0, .s 8 0, .s 8 0, .s 8 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0]], [.s 22 2, .s 22 2, .s 22 2, .s 22 2]⟩,
    ⟨-14, -1, 9, 26, [[.s 9 0, .s 9 0, .s 9 0, .s 9 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0]], [.s 19 2, .s 19 2, .s 19 2, .s 19 2]⟩,
    ⟨-14, -1, 10, 28, [[.s 10 0, .s 10 0, .s 10 0, .s 10 0], [.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0]], [.s 23 2, .s 23 2, .s 23 2, .s 23 2]⟩,
    ⟨-14, -1, 11, 27, [[.s 11 0, .s 11 0, .s 11 0, .s 11 0], [.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0]], [.s 21 2, .s 21 2, .s 21 2, .s 21 2]⟩,
    ⟨-13, -1, 0, 33, [[.s 12 0, .s 12 0, .s 12 0, .s 12 0], [.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 38 0, .s 38 0, .s 38 0, .s 38 0], [.s 36 0, .s 36 0, .s 36 0, .s 36 0]], [.s 13 2, .s 13 2, .s 13 2, .s 13 2]⟩,
    ⟨-13, -1, 1, 31, [[.s 13 0, .s 13 0, .s 13 0, .s 13 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 36 0, .s 36 0, .s 36 0, .s 36 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0]], [.s 27 1, .s 27 1, .s 27 1, .s 27 1]⟩,
    ⟨-13, -1, 2, 23, [[.s 14 0, .s 14 0, .s 14 0, .s 14 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.f ⟨12, 132, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 132, 1, 0, 1, 0, 0, 0, 0⟩, .s 12 0, .s 12 0], [.s 38 0, .s 38 0, .s 38 0, .s 38 0]], [.f ⟨12, 132, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 132, 1, 0, 1, 0, 0, 0, 2⟩, .s 12 2, .s 12 2]⟩,
    ⟨-13, -1, 3, 30, [[.s 15 0, .s 15 0, .s 15 0, .s 15 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0]], [.s 29 1, .s 29 1, .s 29 1, .s 29 1]⟩,
    ⟨-13, -1, 4, 24, [[.s 16 0, .s 16 0, .s 16 0, .s 16 0], [.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0]], [.s 26 1, .s 26 1, .s 26 1, .s 26 1]⟩,
    ⟨-13, -1, 5, 29, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0]], [.s 41 0, .s 41 0, .s 41 0, .s 41 0]⟩,
    ⟨-13, -1, 6, 29, [[.s 17 0, .s 17 0, .s 17 0, .s 17 0], [.s 18 0, .s 18 0, .s 18 0, .s 18 0], [.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0]], [.s 32 1, .s 32 1, .s 32 1, .s 32 1]⟩,
    ⟨-13, -1, 7, 24, [[.s 19 0, .s 19 0, .s 19 0, .s 19 0], [.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0]], [.s 40 1, .s 40 1, .s 40 1, .s 40 1]⟩,
    ⟨-13, -1, 8, 28, [[.s 20 0, .s 20 0, .s 20 0, .s 20 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0]], [.s 34 2, .s 34 2, .s 34 2, .s 34 2]⟩,
    ⟨-13, -1, 9, 25, [[.s 21 0, .s 21 0, .s 21 0, .s 21 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0]], [.s 31 2, .s 31 2, .s 31 2, .s 31 2]⟩,
    ⟨-13, -1, 10, 27, [[.s 22 0, .s 22 0, .s 22 0, .s 22 0], [.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0]], [.s 35 2, .s 35 2, .s 35 2, .s 35 2]⟩,
    ⟨-13, -1, 11, 26, [[.s 23 0, .s 23 0, .s 23 0, .s 23 0], [.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0]], [.s 33 2, .s 33 2, .s 33 2, .s 33 2]⟩,
    ⟨-12, -1, 0, 32, [[.s 24 0, .s 24 0, .s 24 0, .s 24 0], [.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 50 0, .s 50 0, .s 50 0, .s 50 0], [.s 48 0, .s 48 0, .s 48 0, .s 48 0]], [.s 25 2, .s 25 2, .s 25 2, .s 25 2]⟩,
    ⟨-12, -1, 1, 30, [[.s 25 0, .s 25 0, .s 25 0, .s 25 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 48 0, .s 48 0, .s 48 0, .s 48 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0]], [.s 39 1, .s 39 1, .s 39 1, .s 39 1]⟩,
    ⟨-12, -1, 2, 22, [[.s 26 0, .s 26 0, .s 26 0, .s 26 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.f ⟨12, 120, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 120, 1, 0, 1, 0, 0, 0, 0⟩, .s 24 0, .s 24 0], [.s 50 0, .s 50 0, .s 50 0, .s 50 0]], [.f ⟨12, 120, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 120, 1, 0, 1, 0, 0, 0, 2⟩, .s 24 2, .s 24 2]⟩,
    ⟨-12, -1, 3, 29, [[.s 27 0, .s 27 0, .s 27 0, .s 27 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0]], [.s 41 1, .s 41 1, .s 41 1, .s 41 1]⟩,
    ⟨-12, -1, 4, 23, [[.s 28 0, .s 28 0, .s 28 0, .s 28 0], [.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 38 0, .s 38 0, .s 38 0, .s 38 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0]], [.s 38 1, .s 38 1, .s 38 1, .s 38 1]⟩,
    ⟨-12, -1, 5, 28, [[.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0]], [.s 53 0, .s 53 0, .s 53 0, .s 53 0]⟩,
    ⟨-12, -1, 6, 28, [[.s 29 0, .s 29 0, .s 29 0, .s 29 0], [.s 30 0, .s 30 0, .s 30 0, .s 30 0], [.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0]], [.s 44 1, .s 44 1, .s 44 1, .s 44 1]⟩,
    ⟨-12, -1, 7, 23, [[.s 31 0, .s 31 0, .s 31 0, .s 31 0], [.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0]], [.s 52 1, .s 52 1, .s 52 1, .s 52 1]⟩,
    ⟨-12, -1, 8, 27, [[.s 32 0, .s 32 0, .s 32 0, .s 32 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0]], [.s 46 2, .s 46 2, .s 46 2, .s 46 2]⟩,
    ⟨-12, -1, 9, 24, [[.s 33 0, .s 33 0, .s 33 0, .s 33 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0]], [.s 43 2, .s 43 2, .s 43 2, .s 43 2]⟩,
    ⟨-12, -1, 10, 26, [[.s 34 0, .s 34 0, .s 34 0, .s 34 0], [.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0]], [.s 47 2, .s 47 2, .s 47 2, .s 47 2]⟩,
    ⟨-12, -1, 11, 25, [[.s 35 0, .s 35 0, .s 35 0, .s 35 0], [.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0]], [.s 45 2, .s 45 2, .s 45 2, .s 45 2]⟩,
    ⟨-11, -1, 0, 31, [[.s 36 0, .s 36 0, .s 36 0, .s 36 0], [.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.s 62 0, .s 62 0, .s 62 0, .s 62 0], [.s 60 0, .s 60 0, .s 60 0, .s 60 0]], [.s 37 2, .s 37 2, .s 37 2, .s 37 2]⟩,
    ⟨-11, -1, 1, 29, [[.s 37 0, .s 37 0, .s 37 0, .s 37 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 60 0, .s 60 0, .s 60 0, .s 60 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0]], [.s 51 1, .s 51 1, .s 51 1, .s 51 1]⟩,
    ⟨-11, -1, 2, 21, [[.s 38 0, .s 38 0, .s 38 0, .s 38 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.f ⟨12, 108, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 108, 1, 0, 1, 0, 0, 0, 0⟩, .s 36 0, .s 36 0], [.s 62 0, .s 62 0, .s 62 0, .s 62 0]], [.f ⟨12, 108, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 108, 1, 0, 1, 0, 0, 0, 2⟩, .s 36 2, .s 36 2]⟩,
    ⟨-11, -1, 3, 28, [[.s 39 0, .s 39 0, .s 39 0, .s 39 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0]], [.s 53 1, .s 53 1, .s 53 1, .s 53 1]⟩,
    ⟨-11, -1, 4, 22, [[.s 40 0, .s 40 0, .s 40 0, .s 40 0], [.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 50 0, .s 50 0, .s 50 0, .s 50 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0]], [.s 50 1, .s 50 1, .s 50 1, .s 50 1]⟩,
    ⟨-11, -1, 5, 27, [[.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0]], [.s 65 0, .s 65 0, .s 65 0, .s 65 0]⟩,
    ⟨-11, -1, 6, 27, [[.s 41 0, .s 41 0, .s 41 0, .s 41 0], [.s 42 0, .s 42 0, .s 42 0, .s 42 0], [.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0]], [.s 56 1, .s 56 1, .s 56 1, .s 56 1]⟩,
    ⟨-11, -1, 7, 22, [[.s 43 0, .s 43 0, .s 43 0, .s 43 0], [.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0]], [.s 64 1, .s 64 1, .s 64 1, .s 64 1]⟩,
    ⟨-11, -1, 8, 26, [[.s 44 0, .s 44 0, .s 44 0, .s 44 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0]], [.s 58 2, .s 58 2, .s 58 2, .s 58 2]⟩,
    ⟨-11, -1, 9, 23, [[.s 45 0, .s 45 0, .s 45 0, .s 45 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0]], [.s 55 2, .s 55 2, .s 55 2, .s 55 2]⟩,
    ⟨-11, -1, 10, 25, [[.s 46 0, .s 46 0, .s 46 0, .s 46 0], [.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0]], [.s 59 2, .s 59 2, .s 59 2, .s 59 2]⟩,
    ⟨-11, -1, 11, 24, [[.s 47 0, .s 47 0, .s 47 0, .s 47 0], [.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0]], [.s 57 2, .s 57 2, .s 57 2, .s 57 2]⟩,
    ⟨-10, -1, 0, 30, [[.s 48 0, .s 48 0, .s 48 0, .s 48 0], [.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.s 74 0, .s 74 0, .s 74 0, .s 74 0], [.s 72 0, .s 72 0, .s 72 0, .s 72 0]], [.s 49 2, .s 49 2, .s 49 2, .s 49 2]⟩,
    ⟨-10, -1, 1, 28, [[.s 49 0, .s 49 0, .s 49 0, .s 49 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 72 0, .s 72 0, .s 72 0, .s 72 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0]], [.s 63 1, .s 63 1, .s 63 1, .s 63 1]⟩,
    ⟨-10, -1, 2, 20, [[.s 50 0, .s 50 0, .s 50 0, .s 50 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.f ⟨12, 96, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 96, 1, 0, 1, 0, 0, 0, 0⟩, .s 48 0, .s 48 0], [.s 74 0, .s 74 0, .s 74 0, .s 74 0]], [.f ⟨12, 96, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 96, 1, 0, 1, 0, 0, 0, 2⟩, .s 48 2, .s 48 2]⟩,
    ⟨-10, -1, 3, 27, [[.s 51 0, .s 51 0, .s 51 0, .s 51 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0]], [.s 65 1, .s 65 1, .s 65 1, .s 65 1]⟩,
    ⟨-10, -1, 4, 21, [[.s 52 0, .s 52 0, .s 52 0, .s 52 0], [.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 62 0, .s 62 0, .s 62 0, .s 62 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0]], [.s 62 1, .s 62 1, .s 62 1, .s 62 1]⟩,
    ⟨-10, -1, 5, 26, [[.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0]], [.s 77 0, .s 77 0, .s 77 0, .s 77 0]⟩,
    ⟨-10, -1, 6, 26, [[.s 53 0, .s 53 0, .s 53 0, .s 53 0], [.s 54 0, .s 54 0, .s 54 0, .s 54 0], [.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0]], [.s 68 1, .s 68 1, .s 68 1, .s 68 1]⟩,
    ⟨-10, -1, 7, 21, [[.s 55 0, .s 55 0, .s 55 0, .s 55 0], [.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0]], [.s 76 1, .s 76 1, .s 76 1, .s 76 1]⟩,
    ⟨-10, -1, 8, 25, [[.s 56 0, .s 56 0, .s 56 0, .s 56 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0]], [.s 70 2, .s 70 2, .s 70 2, .s 70 2]⟩,
    ⟨-10, -1, 9, 22, [[.s 57 0, .s 57 0, .s 57 0, .s 57 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0]], [.s 67 2, .s 67 2, .s 67 2, .s 67 2]⟩,
    ⟨-10, -1, 10, 24, [[.s 58 0, .s 58 0, .s 58 0, .s 58 0], [.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0]], [.s 71 2, .s 71 2, .s 71 2, .s 71 2]⟩,
    ⟨-10, -1, 11, 23, [[.s 59 0, .s 59 0, .s 59 0, .s 59 0], [.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0]], [.s 69 2, .s 69 2, .s 69 2, .s 69 2]⟩,
    ⟨-9, -1, 0, 29, [[.s 60 0, .s 60 0, .s 60 0, .s 60 0], [.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.s 86 0, .s 86 0, .s 86 0, .s 86 0], [.s 84 0, .s 84 0, .s 84 0, .s 84 0]], [.s 61 2, .s 61 2, .s 61 2, .s 61 2]⟩,
    ⟨-9, -1, 1, 27, [[.s 61 0, .s 61 0, .s 61 0, .s 61 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 84 0, .s 84 0, .s 84 0, .s 84 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0]], [.s 75 1, .s 75 1, .s 75 1, .s 75 1]⟩,
    ⟨-9, -1, 2, 19, [[.s 62 0, .s 62 0, .s 62 0, .s 62 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.f ⟨12, 84, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 84, 1, 0, 1, 0, 0, 0, 0⟩, .s 60 0, .s 60 0], [.s 86 0, .s 86 0, .s 86 0, .s 86 0]], [.f ⟨12, 84, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 84, 1, 0, 1, 0, 0, 0, 2⟩, .s 60 2, .s 60 2]⟩,
    ⟨-9, -1, 3, 26, [[.s 63 0, .s 63 0, .s 63 0, .s 63 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0]], [.s 77 1, .s 77 1, .s 77 1, .s 77 1]⟩,
    ⟨-9, -1, 4, 20, [[.s 64 0, .s 64 0, .s 64 0, .s 64 0], [.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 74 0, .s 74 0, .s 74 0, .s 74 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0]], [.s 74 1, .s 74 1, .s 74 1, .s 74 1]⟩,
    ⟨-9, -1, 5, 25, [[.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0]], [.s 89 0, .s 89 0, .s 89 0, .s 89 0]⟩,
    ⟨-9, -1, 6, 25, [[.s 65 0, .s 65 0, .s 65 0, .s 65 0], [.s 66 0, .s 66 0, .s 66 0, .s 66 0], [.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0]], [.s 80 1, .s 80 1, .s 80 1, .s 80 1]⟩,
    ⟨-9, -1, 7, 20, [[.s 67 0, .s 67 0, .s 67 0, .s 67 0], [.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0]], [.s 88 1, .s 88 1, .s 88 1, .s 88 1]⟩,
    ⟨-9, -1, 8, 24, [[.s 68 0, .s 68 0, .s 68 0, .s 68 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0]], [.s 82 2, .s 82 2, .s 82 2, .s 82 2]⟩,
    ⟨-9, -1, 9, 21, [[.s 69 0, .s 69 0, .s 69 0, .s 69 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0]], [.s 79 2, .s 79 2, .s 79 2, .s 79 2]⟩,
    ⟨-9, -1, 10, 23, [[.s 70 0, .s 70 0, .s 70 0, .s 70 0], [.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0]], [.s 83 2, .s 83 2, .s 83 2, .s 83 2]⟩,
    ⟨-9, -1, 11, 22, [[.s 71 0, .s 71 0, .s 71 0, .s 71 0], [.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0]], [.s 81 2, .s 81 2, .s 81 2, .s 81 2]⟩,
    ⟨-8, -1, 0, 28, [[.s 72 0, .s 72 0, .s 72 0, .s 72 0], [.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.s 98 0, .s 98 0, .s 98 0, .s 98 0], [.s 96 0, .s 96 0, .s 96 0, .s 96 0]], [.s 73 2, .s 73 2, .s 73 2, .s 73 2]⟩,
    ⟨-8, -1, 1, 26, [[.s 73 0, .s 73 0, .s 73 0, .s 73 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 96 0, .s 96 0, .s 96 0, .s 96 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0]], [.s 87 1, .s 87 1, .s 87 1, .s 87 1]⟩,
    ⟨-8, -1, 2, 18, [[.s 74 0, .s 74 0, .s 74 0, .s 74 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.f ⟨12, 72, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 72, 1, 0, 1, 0, 0, 0, 0⟩, .s 72 0, .s 72 0], [.s 98 0, .s 98 0, .s 98 0, .s 98 0]], [.f ⟨12, 72, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 72, 1, 0, 1, 0, 0, 0, 2⟩, .s 72 2, .s 72 2]⟩,
    ⟨-8, -1, 3, 25, [[.s 75 0, .s 75 0, .s 75 0, .s 75 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0]], [.s 89 1, .s 89 1, .s 89 1, .s 89 1]⟩,
    ⟨-8, -1, 4, 19, [[.s 76 0, .s 76 0, .s 76 0, .s 76 0], [.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 86 0, .s 86 0, .s 86 0, .s 86 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0]], [.s 86 1, .s 86 1, .s 86 1, .s 86 1]⟩,
    ⟨-8, -1, 5, 24, [[.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0]], [.s 101 0, .s 101 0, .s 101 0, .s 101 0]⟩,
    ⟨-8, -1, 6, 24, [[.s 77 0, .s 77 0, .s 77 0, .s 77 0], [.s 78 0, .s 78 0, .s 78 0, .s 78 0], [.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0]], [.s 92 1, .s 92 1, .s 92 1, .s 92 1]⟩,
    ⟨-8, -1, 7, 19, [[.s 79 0, .s 79 0, .s 79 0, .s 79 0], [.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0]], [.s 100 1, .s 100 1, .s 100 1, .s 100 1]⟩,
    ⟨-8, -1, 8, 23, [[.s 80 0, .s 80 0, .s 80 0, .s 80 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0]], [.s 94 2, .s 94 2, .s 94 2, .s 94 2]⟩,
    ⟨-8, -1, 9, 20, [[.s 81 0, .s 81 0, .s 81 0, .s 81 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0]], [.s 91 2, .s 91 2, .s 91 2, .s 91 2]⟩,
    ⟨-8, -1, 10, 22, [[.s 82 0, .s 82 0, .s 82 0, .s 82 0], [.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0]], [.s 95 2, .s 95 2, .s 95 2, .s 95 2]⟩,
    ⟨-8, -1, 11, 21, [[.s 83 0, .s 83 0, .s 83 0, .s 83 0], [.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0]], [.s 93 2, .s 93 2, .s 93 2, .s 93 2]⟩,
    ⟨-7, -1, 0, 27, [[.s 84 0, .s 84 0, .s 84 0, .s 84 0], [.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.s 110 0, .s 110 0, .s 110 0, .s 110 0], [.s 108 0, .s 108 0, .s 108 0, .s 108 0]], [.s 85 2, .s 85 2, .s 85 2, .s 85 2]⟩,
    ⟨-7, -1, 1, 25, [[.s 85 0, .s 85 0, .s 85 0, .s 85 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 108 0, .s 108 0, .s 108 0, .s 108 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0]], [.s 99 1, .s 99 1, .s 99 1, .s 99 1]⟩,
    ⟨-7, -1, 2, 17, [[.s 86 0, .s 86 0, .s 86 0, .s 86 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.f ⟨12, 60, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 60, 1, 0, 1, 0, 0, 0, 0⟩, .s 84 0, .s 84 0], [.s 110 0, .s 110 0, .s 110 0, .s 110 0]], [.f ⟨12, 60, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 60, 1, 0, 1, 0, 0, 0, 2⟩, .s 84 2, .s 84 2]⟩,
    ⟨-7, -1, 3, 24, [[.s 87 0, .s 87 0, .s 87 0, .s 87 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0]], [.s 101 1, .s 101 1, .s 101 1, .s 101 1]⟩,
    ⟨-7, -1, 4, 18, [[.s 88 0, .s 88 0, .s 88 0, .s 88 0], [.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 98 0, .s 98 0, .s 98 0, .s 98 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0]], [.s 98 1, .s 98 1, .s 98 1, .s 98 1]⟩,
    ⟨-7, -1, 5, 23, [[.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0]], [.s 113 0, .s 113 0, .s 113 0, .s 113 0]⟩,
    ⟨-7, -1, 6, 23, [[.s 89 0, .s 89 0, .s 89 0, .s 89 0], [.s 90 0, .s 90 0, .s 90 0, .s 90 0], [.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0]], [.s 104 1, .s 104 1, .s 104 1, .s 104 1]⟩,
    ⟨-7, -1, 7, 18, [[.s 91 0, .s 91 0, .s 91 0, .s 91 0], [.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0]], [.s 112 1, .s 112 1, .s 112 1, .s 112 1]⟩,
    ⟨-7, -1, 8, 22, [[.s 92 0, .s 92 0, .s 92 0, .s 92 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0]], [.s 106 2, .s 106 2, .s 106 2, .s 106 2]⟩,
    ⟨-7, -1, 9, 19, [[.s 93 0, .s 93 0, .s 93 0, .s 93 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0]], [.s 103 2, .s 103 2, .s 103 2, .s 103 2]⟩,
    ⟨-7, -1, 10, 21, [[.s 94 0, .s 94 0, .s 94 0, .s 94 0], [.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0]], [.s 107 2, .s 107 2, .s 107 2, .s 107 2]⟩,
    ⟨-7, -1, 11, 20, [[.s 95 0, .s 95 0, .s 95 0, .s 95 0], [.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0]], [.s 105 2, .s 105 2, .s 105 2, .s 105 2]⟩,
    ⟨-6, -1, 0, 26, [[.s 96 0, .s 96 0, .s 96 0, .s 96 0], [.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.s 122 0, .s 122 0, .s 122 0, .s 122 0], [.s 120 0, .s 120 0, .s 120 0, .s 120 0]], [.s 97 2, .s 97 2, .s 97 2, .s 97 2]⟩,
    ⟨-6, -1, 1, 24, [[.s 97 0, .s 97 0, .s 97 0, .s 97 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 120 0, .s 120 0, .s 120 0, .s 120 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0]], [.s 111 1, .s 111 1, .s 111 1, .s 111 1]⟩,
    ⟨-6, -1, 2, 16, [[.s 98 0, .s 98 0, .s 98 0, .s 98 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.f ⟨12, 48, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 48, 1, 0, 1, 0, 0, 0, 0⟩, .s 96 0, .s 96 0], [.s 122 0, .s 122 0, .s 122 0, .s 122 0]], [.f ⟨12, 48, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 48, 1, 0, 1, 0, 0, 0, 2⟩, .s 96 2, .s 96 2]⟩,
    ⟨-6, -1, 3, 23, [[.s 99 0, .s 99 0, .s 99 0, .s 99 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0]], [.s 113 1, .s 113 1, .s 113 1, .s 113 1]⟩,
    ⟨-6, -1, 4, 17, [[.s 100 0, .s 100 0, .s 100 0, .s 100 0], [.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 110 0, .s 110 0, .s 110 0, .s 110 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0]], [.s 110 1, .s 110 1, .s 110 1, .s 110 1]⟩,
    ⟨-6, -1, 5, 22, [[.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0]], [.s 125 0, .s 125 0, .s 125 0, .s 125 0]⟩,
    ⟨-6, -1, 6, 22, [[.s 101 0, .s 101 0, .s 101 0, .s 101 0], [.s 102 0, .s 102 0, .s 102 0, .s 102 0], [.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0]], [.s 116 1, .s 116 1, .s 116 1, .s 116 1]⟩,
    ⟨-6, -1, 7, 17, [[.s 103 0, .s 103 0, .s 103 0, .s 103 0], [.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0]], [.s 124 1, .s 124 1, .s 124 1, .s 124 1]⟩,
    ⟨-6, -1, 8, 21, [[.s 104 0, .s 104 0, .s 104 0, .s 104 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0]], [.s 118 2, .s 118 2, .s 118 2, .s 118 2]⟩,
    ⟨-6, -1, 9, 18, [[.s 105 0, .s 105 0, .s 105 0, .s 105 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0]], [.s 115 2, .s 115 2, .s 115 2, .s 115 2]⟩,
    ⟨-6, -1, 10, 20, [[.s 106 0, .s 106 0, .s 106 0, .s 106 0], [.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0]], [.s 119 2, .s 119 2, .s 119 2, .s 119 2]⟩,
    ⟨-6, -1, 11, 19, [[.s 107 0, .s 107 0, .s 107 0, .s 107 0], [.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0]], [.s 117 2, .s 117 2, .s 117 2, .s 117 2]⟩,
    ⟨-5, -1, 0, 25, [[.s 108 0, .s 108 0, .s 108 0, .s 108 0], [.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.s 134 0, .s 134 0, .s 134 0, .s 134 0], [.s 132 0, .s 132 0, .s 132 0, .s 132 0]], [.s 109 2, .s 109 2, .s 109 2, .s 109 2]⟩,
    ⟨-5, -1, 1, 23, [[.s 109 0, .s 109 0, .s 109 0, .s 109 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 132 0, .s 132 0, .s 132 0, .s 132 0], [.s 133 0, .s 133 0, .s 133 0, .s 133 0]], [.s 123 1, .s 123 1, .s 123 1, .s 123 1]⟩,
    ⟨-5, -1, 2, 15, [[.s 110 0, .s 110 0, .s 110 0, .s 110 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.f ⟨12, 36, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 36, 1, 0, 1, 0, 0, 0, 0⟩, .s 108 0, .s 108 0], [.s 134 0, .s 134 0, .s 134 0, .s 134 0]], [.f ⟨12, 36, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 36, 1, 0, 1, 0, 0, 0, 2⟩, .s 108 2, .s 108 2]⟩,
    ⟨-5, -1, 3, 22, [[.s 111 0, .s 111 0, .s 111 0, .s 111 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0]], [.s 125 1, .s 125 1, .s 125 1, .s 125 1]⟩,
    ⟨-5, -1, 4, 16, [[.s 112 0, .s 112 0, .s 112 0, .s 112 0], [.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 122 0, .s 122 0, .s 122 0, .s 122 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0]], [.s 122 1, .s 122 1, .s 122 1, .s 122 1]⟩,
    ⟨-5, -1, 5, 21, [[.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0]], [.s 137 0, .s 137 0, .s 137 0, .s 137 0]⟩,
    ⟨-5, -1, 6, 21, [[.s 113 0, .s 113 0, .s 113 0, .s 113 0], [.s 114 0, .s 114 0, .s 114 0, .s 114 0], [.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0]], [.s 128 1, .s 128 1, .s 128 1, .s 128 1]⟩,
    ⟨-5, -1, 7, 16, [[.s 115 0, .s 115 0, .s 115 0, .s 115 0], [.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0]], [.s 136 1, .s 136 1, .s 136 1, .s 136 1]⟩,
    ⟨-5, -1, 8, 20, [[.s 116 0, .s 116 0, .s 116 0, .s 116 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0]], [.s 130 2, .s 130 2, .s 130 2, .s 130 2]⟩,
    ⟨-5, -1, 9, 17, [[.s 117 0, .s 117 0, .s 117 0, .s 117 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0]], [.s 127 2, .s 127 2, .s 127 2, .s 127 2]⟩,
    ⟨-5, -1, 10, 19, [[.s 118 0, .s 118 0, .s 118 0, .s 118 0], [.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0]], [.s 131 2, .s 131 2, .s 131 2, .s 131 2]⟩,
    ⟨-5, -1, 11, 18, [[.s 119 0, .s 119 0, .s 119 0, .s 119 0], [.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0]], [.s 129 2, .s 129 2, .s 129 2, .s 129 2]⟩,
    ⟨-4, -1, 0, 24, [[.s 120 0, .s 120 0, .s 120 0, .s 120 0], [.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.f ⟨27, 2, 0, 0, 1, 0, 0, 0, 0⟩, .s 2 0, .f ⟨27, 2, 0, 1, 2, 0, 0, 0, 0⟩, .s 2 0], [.f ⟨27, 0, 0, 0, 0, 0, 0, 0, 0⟩, .s 0 0, .f ⟨27, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 0 0]], [.s 121 2, .s 121 2, .s 121 2, .s 121 2]⟩,
    ⟨-4, -1, 1, 22, [[.s 121 0, .s 121 0, .s 121 0, .s 121 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0], [.f ⟨27, 0, 0, 0, 0, 0, 0, 0, 0⟩, .s 0 0, .f ⟨27, 0, 0, 1, 1, 0, 0, 0, 0⟩, .s 0 0], [.f ⟨27, 1, 0, 0, 0, 0, 0, 0, 0⟩, .s 1 0, .f ⟨27, 1, 0, 1, 1, 0, 0, 0, 0⟩, .s 1 0]], [.s 135 1, .s 135 1, .s 135 1, .s 135 1]⟩,
    ⟨-4, -1, 2, 14, [[.s 122 0, .s 122 0, .s 122 0, .s 122 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.f ⟨12, 24, 0, 0, 0, 0, 0, 0, 0⟩, .f ⟨12, 24, 1, 0, 1, 0, 0, 0, 0⟩, .s 120 0, .s 120 0], [.f ⟨27, 2, 0, 0, 0, 0, 0, 0, 0⟩, .s 2 0, .f ⟨27, 2, 0, 1, 1, 0, 0, 0, 0⟩, .s 2 0]], [.f ⟨12, 24, 0, 0, 0, 0, 0, 0, 2⟩, .f ⟨12, 24, 1, 0, 1, 0, 0, 0, 2⟩, .s 120 2, .s 120 2]⟩,
    ⟨-4, -1, 3, 21, [[.s 123 0, .s 123 0, .s 123 0, .s 123 0], [.s 133 0, .s 133 0, .s 133 0, .s 133 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.f ⟨27, 3, 0, 0, 0, 0, 0, 0, 0⟩, .s 3 0, .f ⟨27, 3, 0, 1, 1, 0, 0, 0, 0⟩, .s 3 0]], [.s 137 1, .s 137 1, .s 137 1, .s 137 1]⟩,
    ⟨-4, -1, 4, 15, [[.s 124 0, .s 124 0, .s 124 0, .s 124 0], [.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 134 0, .s 134 0, .s 134 0, .s 134 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.f ⟨27, 4, 0, 0, 0, 0, 0, 0, 0⟩, .s 4 0, .f ⟨27, 4, 0, 1, 1, 0, 0, 0, 0⟩, .s 4 0]], [.s 134 1, .s 134 1, .s 134 1, .s 134 1]⟩,
    ⟨-4, -1, 5, 20, [[.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 135 0, .s 135 0, .s 135 0, .s 135 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0], [.f ⟨27, 5, 0, 0, 0, 0, 0, 0, 0⟩, .s 5 0, .f ⟨27, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 5 0], [.f ⟨27, 6, 0, 0, 0, 0, 0, 0, 0⟩, .s 6 0, .f ⟨27, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 6 0]], [.f ⟨27, 5, 0, 0, 0, 0, 0, 0, 0⟩, .s 5 0, .f ⟨27, 5, 0, 1, 1, 0, 0, 0, 0⟩, .s 5 0]⟩,
    ⟨-4, -1, 6, 20, [[.s 125 0, .s 125 0, .s 125 0, .s 125 0], [.s 126 0, .s 126 0, .s 126 0, .s 126 0], [.s 137 0, .s 137 0, .s 137 0, .s 137 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0], [.f ⟨27, 6, 0, 0, 0, 0, 0, 0, 0⟩, .s 6 0, .f ⟨27, 6, 0, 1, 1, 0, 0, 0, 0⟩, .s 6 0]], [.s 140 1, .s 140 1, .s 140 1, .s 140 1]⟩,
    ⟨-4, -1, 7, 15, [[.s 127 0, .s 127 0, .s 127 0, .s 127 0], [.s 136 0, .s 136 0, .s 136 0, .s 136 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0], [.f ⟨27, 4, 0, 0, 0, 0, 0, 0, 0⟩, .s 4 0, .f ⟨27, 4, 0, 1, 1, 0, 0, 0, 0⟩, .s 4 0], [.f ⟨27, 7, 0, 0, 0, 0, 0, 0, 0⟩, .s 7 0, .f ⟨27, 7, 0, 1, 1, 0, 0, 0, 0⟩, .s 7 0]], [.f ⟨27, 4, 0, 0, 0, 0, 0, 0, 1⟩, .s 4 1, .f ⟨27, 4, 0, 1, 1, 0, 0, 0, 1⟩, .s 4 1]⟩,
    ⟨-4, -1, 8, 19, [[.s 128 0, .s 128 0, .s 128 0, .s 128 0], [.s 138 0, .s 138 0, .s 138 0, .s 138 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.f ⟨27, 8, 0, 0, 0, 0, 0, 0, 0⟩, .s 8 0, .f ⟨27, 8, 0, 1, 1, 0, 0, 0, 0⟩, .s 8 0]], [.s 142 2, .s 142 2, .s 142 2, .s 142 2]⟩,
    ⟨-4, -1, 9, 16, [[.s 129 0, .s 129 0, .s 129 0, .s 129 0], [.s 139 0, .s 139 0, .s 139 0, .s 139 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.f ⟨27, 9, 0, 0, 0, 0, 0, 0, 0⟩, .s 9 0, .f ⟨27, 9, 0, 1, 1, 0, 0, 0, 0⟩, .s 9 0]], [.s 139 2, .s 139 2, .s 139 2, .s 139 2]⟩,
    ⟨-4, -1, 10, 18, [[.s 130 0, .s 130 0, .s 130 0, .s 130 0], [.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 140 0, .s 140 0, .s 140 0, .s 140 0], [.s 143 0, .s 143 0, .s 143 0, .s 143 0], [.f ⟨27, 10, 0, 0, 0, 0, 0, 0, 0⟩, .s 10 0, .f ⟨27, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 10 0]], [.s 143 2, .s 143 2, .s 143 2, .s 143 2]⟩,
    ⟨-4, -1, 11, 17, [[.s 131 0, .s 131 0, .s 131 0, .s 131 0], [.s 141 0, .s 141 0, .s 141 0, .s 141 0], [.s 142 0, .s 142 0, .s 142 0, .s 142 0], [.f ⟨27, 10, 0, 0, 0, 0, 0, 0, 0⟩, .s 10 0, .f ⟨27, 10, 0, 1, 1, 0, 0, 0, 0⟩, .s 10 0], [.f ⟨27, 11, 0, 0, 0, 0, 0, 0, 0⟩, .s 11 0, .f ⟨27, 11, 0, 1, 1, 0, 0, 0, 0⟩, .s 11 0]], [.s 141 2, .s 141 2, .s 141 2, .s 141 2]⟩]⟩]

set_option maxRecDepth 100000 in
def certsData : List (List (List (Bool × ℕ × ℕ))) := [
  [[], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 1, 2), (false, 2, 1), (true, 2, 1)], [(false, 1, 2), (false, 2, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 1, 1), (false, 3, 1), (true, 2, 1)], [(false, 1, 1), (false, 3, 1), (true, 2, 1)], [(false, 0, 2), (false, 3, 1), (true, 2, 1)], [(false, 0, 2), (false, 3, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 0, 1)], [(false, 0, 1), (false, 2, 2), (true, 0, 1)], [(false, 0, 1), (false, 2, 2), (true, 1, 1)], [(false, 0, 1), (false, 2, 2), (true, 0, 1)], [(false, 2, 12), (true, 0, 1)], [(false, 2, 12), (true, 0, 1)], [(false, 3, 12), (true, 0, 1)], [(false, 3, 12), (true, 1, 1)], [(false, 0, 1), (false, 3, 1), (true, 1, 1)], [(false, 0, 1), (false, 3, 1), (true, 1, 1)], [(false, 0, 1), (false, 3, 1), (true, 0, 1)], [(false, 0, 1), (false, 3, 1), (true, 1, 1)], [(false, 3, 12), (true, 0, 1)], [(false, 3, 12), (true, 0, 1)], [(false, 2, 12), (true, 0, 1)], [(false, 2, 12), (true, 1, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 2, 2)], [], [(false, 3, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 6), (false, 2, 6), (true, 0, 1)], [(false, 0, 6), (false, 2, 6), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 2, 2)], [(false, 2, 1), (true, 3, 1)], [], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 6), (false, 2, 6), (true, 0, 1)], [(false, 0, 6), (false, 2, 6), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 2), (true, 1, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [], [(false, 3, 1), (true, 2, 1)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 24), (false, 2, 12), (true, 0, 5)], [(false, 1, 24), (false, 2, 12), (true, 1, 5)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (true, 0, 1), (true, 1, 4)], [(false, 0, 4), (true, 0, 4), (true, 1, 1)]],
  [[(false, 0, 1), (false, 2, 2), (true, 1, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [(false, 2, 1), (true, 3, 1)], [], [(false, 0, 1), (false, 2, 2), (true, 3, 5)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 24), (false, 2, 12), (true, 0, 5)], [(false, 1, 24), (false, 2, 12), (true, 1, 5)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (true, 0, 1), (true, 1, 4)], [(false, 0, 4), (true, 0, 4), (true, 1, 1)]],
  [[(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [], [(false, 3, 1), (true, 2, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 1, 12), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 0, 12), (true, 1, 1)]],
  [[(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 2, 1), (true, 3, 1)], [], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 1, 12), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 0, 12), (true, 1, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 3, 2)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [], [(false, 3, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 6), (false, 2, 6), (true, 0, 1)], [(false, 0, 6), (false, 2, 6), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 1), (true, 3, 2)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 0, 1), (false, 2, 1), (true, 1, 2)], [(false, 2, 1), (true, 3, 1)], [], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 3), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (false, 2, 1), (true, 0, 2)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 6), (false, 2, 6), (true, 0, 1)], [(false, 0, 6), (false, 2, 6), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 0, 1), (false, 2, 3), (true, 1, 2)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 2, 2), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [], [(false, 3, 1), (true, 2, 1)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (true, 0, 1), (true, 1, 4)], [(false, 0, 4), (true, 0, 4), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 24), (false, 2, 12), (true, 0, 5)], [(false, 1, 24), (false, 2, 12), (true, 1, 5)]],
  [[(false, 0, 1), (false, 2, 2), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 1, 1), (false, 2, 3), (true, 0, 5)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 1), (false, 2, 2), (true, 2, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [(false, 0, 3), (false, 2, 1), (true, 2, 5)], [(false, 2, 1), (true, 3, 1)], [], [(false, 0, 1), (false, 2, 2), (true, 3, 5)], [(false, 1, 2), (false, 2, 1), (true, 0, 5)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (true, 0, 1), (true, 1, 4)], [(false, 0, 4), (true, 0, 4), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 24), (false, 2, 12), (true, 0, 5)], [(false, 1, 24), (false, 2, 12), (true, 1, 5)]],
  [[(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [], [(false, 3, 1), (true, 2, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 0, 12), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 1, 12), (true, 1, 1)]],
  [[(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 1), (false, 2, 1), (true, 2, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 2, 1), (true, 3, 1)], [], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 1), (false, 2, 1), (true, 0, 1)], [(false, 1, 1), (false, 2, 1), (true, 1, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 0, 12), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 2), (false, 2, 1), (true, 1, 1)], [(false, 0, 2), (false, 2, 1), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 0, 12), (true, 0, 1)], [(false, 1, 12), (true, 0, 1)], [(false, 1, 12), (true, 1, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 2, 3)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [], [(false, 2, 1), (true, 0, 1)], [(false, 3, 1), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 3, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 2, 3)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 2, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 2, 3)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (true, 3, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 4), (false, 1, 4), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 2, 3)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 4), (false, 1, 4), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)]],
  [[(false, 0, 1), (true, 2, 12)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 12)], [(false, 0, 1), (true, 0, 12)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 12)], [(false, 0, 1), (true, 1, 12)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)]],
  [[(false, 0, 1), (true, 2, 12)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 12)], [(false, 0, 1), (true, 0, 12)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 12)], [(false, 0, 1), (true, 1, 12)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)]],
  [[(false, 0, 1), (true, 3, 12)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (true, 1, 12)], [(false, 0, 1), (true, 1, 12)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 0, 1), (true, 0, 12)], [(false, 0, 1), (true, 0, 12)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)]],
  [[(false, 1, 1), (true, 3, 12)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 1, 1), (true, 1, 4)], [(false, 0, 4), (false, 1, 1), (true, 1, 4)], [(false, 1, 1), (true, 1, 12)], [(false, 1, 1), (true, 1, 12)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 4), (false, 1, 1), (true, 0, 4)], [(false, 0, 4), (false, 1, 1), (true, 0, 4)], [(false, 1, 1), (true, 0, 12)], [(false, 1, 1), (true, 0, 12)], [(false, 0, 1), (true, 3, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 4), (false, 1, 1), (true, 1, 4)], [(false, 0, 4), (false, 1, 1), (true, 0, 4)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 1, 1), (true, 1, 4)], [(false, 0, 4), (false, 1, 1), (true, 1, 4)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 3, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 3, 1), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 3, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 3, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 2, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 2, 1), (true, 0, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 3, 3)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 3, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 2, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 4), (false, 1, 4), (true, 1, 1)]],
  [[(false, 0, 1), (false, 1, 1), (true, 3, 3)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 0, 1), (false, 1, 1), (true, 1, 3)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (false, 1, 1), (true, 0, 3)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 4), (false, 1, 4), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 4), (false, 1, 4), (true, 1, 1)]],
  [[(false, 0, 1), (true, 3, 12)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 12)], [(false, 0, 1), (true, 1, 12)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 12)], [(false, 0, 1), (true, 0, 12)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 2, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)]],
  [[(false, 0, 1), (true, 3, 12)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 12)], [(false, 0, 1), (true, 1, 12)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 12)], [(false, 0, 1), (true, 0, 12)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 1, 1), (true, 2, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 2, 1)], [], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)]],
  [[(false, 0, 1), (true, 2, 12)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 0, 1), (true, 0, 12)], [(false, 0, 1), (true, 0, 12)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (true, 1, 12)], [(false, 0, 1), (true, 1, 12)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (false, 1, 4), (true, 1, 4)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 0, 1), (false, 1, 4), (true, 0, 4)], [(false, 2, 1), (true, 0, 1)], [(false, 2, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [], [(false, 2, 1), (true, 0, 1)]],
  [[(false, 1, 1), (true, 2, 12)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 4), (false, 1, 1), (true, 0, 4)], [(false, 0, 4), (false, 1, 1), (true, 0, 4)], [(false, 1, 1), (true, 0, 12)], [(false, 1, 1), (true, 0, 12)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 1, 1), (true, 1, 4)], [(false, 0, 4), (false, 1, 1), (true, 1, 4)], [(false, 1, 1), (true, 1, 12)], [(false, 1, 1), (true, 1, 12)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 4), (false, 1, 1), (true, 1, 4)], [(false, 0, 4), (false, 1, 1), (true, 1, 4)], [(false, 0, 1), (true, 1, 1)], [(false, 0, 1), (true, 0, 1)], [(false, 0, 1), (true, 3, 1)], [(false, 0, 1), (true, 2, 1)], [(false, 0, 4), (false, 1, 1), (true, 1, 4)], [(false, 0, 4), (false, 1, 1), (true, 0, 4)], [(false, 1, 1), (true, 0, 1)], [(false, 1, 1), (true, 0, 1)], [(false, 0, 1), (true, 2, 1)], []]]

def cfg : GalCert.Cfg 12 := ⟨adj, (0, 0, 4), 12, regsData, certsData, 0, 4⟩

theorem hlen : cfg.regs.length = 29 := rfl

theorem hhead : cfg.header = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hcert : ∀ r < 29, cfg.certRow r = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr0 : cfg.regPart 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr1 : cfg.regPart 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr2 : cfg.regPart 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr3 : cfg.regPart 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr4 : cfg.regPart 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr5 : cfg.regPart 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr6 : cfg.regPart 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr7 : cfg.regPart 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr8 : cfg.regPart 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr9 : cfg.regPart 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr10 : cfg.regPart 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr11 : cfg.regPart 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr12 : cfg.regPart 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr13 : cfg.regPart 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr14 : cfg.regPart 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr15 : cfg.regPart 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr16 : cfg.regPart 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr17 : cfg.regPart 17 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr18 : cfg.regPart 18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr19 : cfg.regPart 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr20 : cfg.regPart 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr21 : cfg.regPart 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr22 : cfg.regPart 22 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr23 : cfg.regPart 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr24 : cfg.regPart 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr25 : cfg.regPart 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr26 : cfg.regPart 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr27 : cfg.regPart 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hr28 : cfg.regPart 28 = true := by decide +kernel

theorem hc : cfg.check = true := by
  refine GalCert.Cfg.check_of cfg hhead (fun r hr => ?_) (fun r hr => hcert r (hlen ▸ hr))
  rw [hlen] at hr
  interval_cases r
  exacts [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15, hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26, hr27, hr28]

theorem hV : cfg.vbound 46 = true := by decide +kernel

theorem hball : ∀ n, ball n = GalCert.ball cfg.adj cfg.x0 n
  | 0 => rfl
  | n + 1 => by rw [ball, GalCert.ball, hball n]; rfl

theorem ha (n : ℕ) (hn : 1 ≤ n) : a n = (cfg.A n : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, hball, hball]
  exact GalCert.Cfg.card_step hc k

def Atab : List ℕ := [1, 5, 9, 13, 18, 22, 27, 32, 36, 41, 45, 49, 54, 59, 63, 67, 72, 76, 81, 86, 90, 95, 99, 103, 108, 113, 117, 121, 126, 130, 135, 140, 144, 149, 153, 157, 162, 167, 171, 175, 180, 184, 189, 194, 198, 203, 207, 211, 216, 221, 225, 229, 234, 238, 243, 248, 252, 257, 261, 265, 270, 275, 279, 283, 288, 292, 297, 302, 306, 311, 315, 319, 324, 329, 333, 337, 342, 346, 351, 356, 360, 365, 369, 373]

set_option maxRecDepth 100000 in
theorem htab : ∀ n < Atab.length, cfg.A n = Atab.getD n 0 := by decide +kernel

theorem hrec : ∀ k, (([(1, 13), (-2, 12), (2, 11), (-2, 10), (2, 9), (-2, 8), (2, 7), (-2, 6), (2, 5), (-2, 4), (2, 3), (-2, 2), (1, 1)] : List (ℤ × ℕ)).map fun p => p.1 * (cfg.A (k + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.lin_zero hc hV _ (by decide)
    (GalCert.Cfg.win_tab Atab htab _ _ (by decide +kernel) (by decide +kernel))

theorem hgfw : ∀ n < 46 + 2 * cfg.L, ((GalCert.csOf [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] 13).map fun p => p.1 * (cfg.A (n + p.2) : ℤ)).sum = 0 :=
  GalCert.Cfg.win_tab Atab htab _ _ (by decide +kernel) (by decide +kernel)

theorem hsmall : ∀ n < 13, GalCert.conv a [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] n = ([1, 3, 1, 3, 2, 2, 3, 2, 2, 3, 1, 3, 1] : List ℤ).getD n 0 :=
  GalCert.Cfg.small_tab Atab htab a ha rfl _ _ _ (by decide) (by decide +kernel)

end P314712

open PowerSeries OMA.S_oeis_a314712 in
theorem OMA.solution : type_of% @OMA.S_oeis_a314712.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 13 := ⟨n - 13, by omega⟩
    have h := P314712.hrec k
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    rw [show k + 13 - 1 = k + 12 by omega,
      show k + 13 - 2 = k + 11 by omega,
      show k + 13 - 3 = k + 10 by omega,
      show k + 13 - 4 = k + 9 by omega,
      show k + 13 - 5 = k + 8 by omega,
      show k + 13 - 6 = k + 7 by omega,
      show k + 13 - 7 = k + 6 by omega,
      show k + 13 - 8 = k + 5 by omega,
      show k + 13 - 9 = k + 4 by omega,
      show k + 13 - 10 = k + 3 by omega,
      show k + 13 - 11 = k + 2 by omega,
      show k + 13 - 12 = k + 1 by omega,
      P314712.ha (k + 13) (by omega),
      P314712.ha (k + 12) (by omega),
      P314712.ha (k + 11) (by omega),
      P314712.ha (k + 10) (by omega),
      P314712.ha (k + 9) (by omega),
      P314712.ha (k + 8) (by omega),
      P314712.ha (k + 7) (by omega),
      P314712.ha (k + 6) (by omega),
      P314712.ha (k + 5) (by omega),
      P314712.ha (k + 4) (by omega),
      P314712.ha (k + 3) (by omega),
      P314712.ha (k + 2) (by omega),
      P314712.ha (k + 1) (by omega)]
    linarith
  · have hD : ((X - 1)^2*(X^2 + 1)*(X^2 - X + 1)*(X^2 + X + 1)*(X^4 - X^2 + 1) : PowerSeries ℤ) = GalCert.polyOf [1, -2, 2, -2, 2, -2, 2, -2, 2, -2, 2, -2, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    have hP : (X^12 + 3*X^11 + X^10 + 3*X^9 + 2*X^8 + 2*X^7 + 3*X^6 + 2*X^5 + 2*X^4 + 3*X^3 + X^2 + 3*X + 1 : PowerSeries ℤ) = GalCert.polyOf [1, 3, 1, 3, 2, 2, 3, 2, 2, 3, 1, 3, 1] := by
      simp only [GalCert.polyOf, map_neg, map_one, map_zero, map_ofNat, map_intCast]; ring
    rw [hD, hP]
    exact GalCert.Cfg.gf_from P314712.hc P314712.hV a P314712.ha _ _ 13 (by decide) (by decide) P314712.hgfw P314712.hsmall
