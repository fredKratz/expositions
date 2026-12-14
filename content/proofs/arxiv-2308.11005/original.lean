import OMAStatements.S_arxiv_2308_11005
import Mathlib

namespace OMA.S_arxiv_2308_11005

def sw (x : ℕ) : ℕ := (x % 2) * 2 + (x / 2) % 2

def op4 (a b c : Fin 4) : Fin 4 := ⟨(sw a.val ^^^ sw b.val ^^^ c.val) % 4, Nat.mod_lt _ (by norm_num)⟩
def fw4 (a b d : Fin 4) : Fin 4 := ⟨(d.val ^^^ sw a.val ^^^ sw b.val) % 4, Nat.mod_lt _ (by norm_num)⟩
def bw4 (a c d : Fin 4) : Fin 4 := ⟨sw ((d.val ^^^ sw a.val ^^^ c.val) % 4) % 4, Nat.mod_lt _ (by norm_num)⟩

theorem ent4 : ∀ a b c d e f g h i : Fin 4,
    op4 (op4 a b c) (op4 d e f) (op4 g h i) = op4 (op4 a d g) (op4 b e h) (op4 c f i) := by
  decide +kernel

def T4 : Table 4 where
  op := op4
  forward := fw4
  backward := bw4
  latin₁ := by decide
  forward_spec := by decide
  backward_spec := by decide
  reidemeister := by decide
  entropic := ent4

def wv : Word 1 := []
def ww : Word 2 := [(0,true),(0,true),(1,true),(1,true)]

theorem cv : (colorings T4 wv).card = 64 := by decide +kernel

theorem cw : (colorings T4 ww).card = 64 := by decide +kernel

theorem pv : Fintype.card {p : ↥(colorings T4 wv) × ↥(colorings T4 wv) //
    ∀ j, T4.op (p.1.1 j) (p.2.1 j) (p.2.1 j) = p.1.1 j} = 512 := by decide +kernel

theorem pw : Fintype.card {p : ↥(colorings T4 ww) × ↥(colorings T4 ww) //
    ∀ j, T4.op (p.1.1 j) (p.2.1 j) (p.2.1 j) = p.1.1 j} = 1024 := by decide +kernel

end OMA.S_arxiv_2308_11005

open OMA.S_arxiv_2308_11005 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11005.main := by
  refine ⟨4, T4, 1, 2, wv, ww, by rw [cv, cw], ?_⟩
  rintro ⟨e, he⟩
  have h : Fintype.card {p : ↥(colorings T4 wv) × ↥(colorings T4 wv) //
      ∀ j, T4.op (p.1.1 j) (p.2.1 j) (p.2.1 j) = p.1.1 j} =
      Fintype.card {p : ↥(colorings T4 ww) × ↥(colorings T4 ww) //
      ∀ j, T4.op (p.1.1 j) (p.2.1 j) (p.2.1 j) = p.1.1 j} :=
    Fintype.card_congr (Equiv.subtypeEquiv (e.prodCongr e) (fun p => he p.1 p.2 p.2 p.1))
  rw [pv, pw] at h
  omega
