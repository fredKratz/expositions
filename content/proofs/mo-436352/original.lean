import OMAStatements.S_mo_436352
import Mathlib

namespace W202

inductive X : Type
  | n : ℕ → X
  | a : X
  | b : X

def le : X → X → Prop
  | X.n m, X.n k => m ≤ k
  | X.n _, X.a => True
  | X.n _, X.b => True
  | X.a, X.a => True
  | X.b, X.b => True
  | _, _ => False

theorem le_refl' : ∀ x : X, le x x := by
  rintro (m | _ | _) <;> simp [le]

theorem le_trans' : ∀ x y z : X, le x y → le y z → le x z := by
  rintro (m | _ | _) (k | _ | _) (l | _ | _) <;> simp [le]
  omega

theorem le_antisymm' : ∀ x y : X, le x y → le y x → x = y := by
  rintro (m | _ | _) (k | _ | _) <;> simp [le]
  omega

theorem bot_le' : ∀ x : X, le (X.n 0) x := by
  rintro (m | _ | _) <;> simp [le]

theorem le_a : ∀ m : ℕ, le (X.n m) X.a := by
  intro m; simp [le]

instance : TopologicalSpace X where
  IsOpen s := ∀ x y, le x y → y ∈ s → x ∈ s
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun s t hs ht x y hxy hy => ⟨hs x y hxy hy.1, ht x y hxy hy.2⟩
  isOpen_sUnion := fun S hS x y hxy hy => by
    obtain ⟨t, htS, hyt⟩ := hy
    exact ⟨t, htS, hS t htS x y hxy hyt⟩

theorem isOpen_iff' (s : Set X) : IsOpen s ↔ ∀ x y, le x y → y ∈ s → x ∈ s := Iff.rfl

instance : CompactSpace X := by
  classical
  refine ⟨isCompact_of_finite_subcover ?_⟩
  intro ι U hU hcov
  obtain ⟨ia, ha⟩ := Set.mem_iUnion.1 (hcov (Set.mem_univ X.a))
  obtain ⟨ib, hb⟩ := Set.mem_iUnion.1 (hcov (Set.mem_univ X.b))
  refine ⟨{ia, ib}, ?_⟩
  intro x _
  rcases x with (m | _ | _)
  · refine Set.mem_iUnion₂.2 ⟨ia, by simp, ?_⟩
    exact (isOpen_iff' _).1 (hU ia) _ _ (le_a m) ha
  · exact Set.mem_iUnion₂.2 ⟨ia, by simp, ha⟩
  · exact Set.mem_iUnion₂.2 ⟨ib, by simp, hb⟩

instance : T0Space X := by
  refine ⟨fun x y h => ?_⟩
  rw [inseparable_iff_forall_isOpen] at h
  have o : ∀ z : X, IsOpen {w : X | le w z} := fun z u w huw hw => le_trans' u w z huw hw
  have h1 : le x y := (h _ (o y)).2 (le_refl' y)
  have h2 : le y x := (h _ (o x)).1 (le_refl' x)
  exact le_antisymm' x y h1 h2

def shift : X → X
  | X.n m => X.n (m + 1)
  | X.a => X.b
  | X.b => X.a

theorem shift_mono : ∀ x y : X, le x y → le (shift x) (shift y) := by
  rintro (m | _ | _) (k | _ | _) <;> simp [le, shift]

theorem shift_ne : ∀ x : X, shift x ≠ x := by
  rintro (m | _ | _) <;> simp [shift]

theorem shift_cont : Continuous shift := by
  rw [continuous_def]
  intro s hs x y hxy hy
  exact hs _ _ (shift_mono x y hxy) hy

theorem ae : OMA.S_mo_436352.IsAENormal X := by
  intro Y _ _ A hA f
  classical
  refine ⟨⟨fun y => if h : y ∈ A then f ⟨y, h⟩ else X.n 0, ?_⟩, ?_⟩
  · rw [continuous_def]
    intro s hs
    by_cases hne : s = ∅
    · subst hne; simp
    · obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
      have h0 : X.n 0 ∈ s := hs _ _ (bot_le' z) hz
      have hf : IsOpen (f ⁻¹' s) := f.continuous.isOpen_preimage s hs
      obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.1 hf
      have : (fun y => if h : y ∈ A then f ⟨y, h⟩ else X.n 0) ⁻¹' s = V ∪ Aᶜ := by
        ext y
        by_cases hy : y ∈ A
        · have := Set.ext_iff.1 hVeq ⟨y, hy⟩
          simp only [Set.mem_preimage] at this
          simp [hy, this]
        · simp [hy, h0]
      rw [this]
      exact hV.union hA.isOpen_compl
  · intro q
    simp

end W202

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436352.main) := by
  intro h
  obtain ⟨x, hx⟩ := h W202.X W202.ae ⟨W202.shift, W202.shift_cont⟩
  exact W202.shift_ne x hx

