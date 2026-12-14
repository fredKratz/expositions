import OMAStatements.S_arxiv_2608_10616

open OMA.S_arxiv_2608_10616

namespace MosaicWitness

private def rel {α : Type} (a b c : Option α) : Prop :=
  (a = none ∧ b = c) ∨ (b = none ∧ a = c) ∨ (c = none ∧ a = b)

private def weight {α Γ : Type} (w : α → Γ) : Option α → WithTop Γ
  | none => ⊤
  | some x => ↑(w x)

private def obj {α Γ : Type} [LinearOrder Γ] (w : α → Γ) : ValuedMosaic Γ where
  carrier := Option α
  zero := none
  neg := id
  addRel := rel
  invol := fun _ => rfl
  zero_add := by intro a c; unfold rel; aesop
  comm := by intro a b c; unfold rel; aesop
  rev := by intro a b c; simp only [id_eq, rel]; aesop
  val := weight w
  atTop := by intro a; cases a <;> simp [weight]
  val_neg := fun _ => rfl
  bound := by
    intro a b c h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [weight]
  unequal := by
    intro a b c h hne
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [weight]

private def hom {α β Γ : Type} [LinearOrder Γ] {v : α → Γ} {w : β → Γ}
    (f : α → β) (h : ∀ x, v x ≤ w (f x)) : LaxHom (obj v) (obj w) where
  map := Option.map f
  unit := rfl
  respects := by
    intro a b c hrel
    change rel a b c at hrel
    change rel _ _ _
    rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [rel]
  increasing := by
    intro a
    cases a with
    | none => exact le_rfl
    | some x => exact WithTop.coe_le_coe.mpr (h x)

private abbrev Γ := ℤ ×ₗ ℤ

private def low (n : ℕ) : Γ := toLex (0, (n : ℤ))
private def high (k : ℤ) : Γ := toLex (1, k)

private theorem low_le_high (n : ℕ) (k : ℤ) : low n ≤ high k :=
  Prod.Lex.toLex_le_toLex.mpr (Or.inl (by norm_num))

private theorem gap (v : WithTop Γ)
    (below : ∀ n, (low n : WithTop Γ) ≤ v)
    (above : ∀ k, v ≤ (high k : WithTop Γ)) : False := by
  induction v using WithTop.recTopCoe with
  | top => simpa using above 0
  | coe v =>
    rcases v with ⟨a,b⟩
    change ∀ n, (↑(low n) : WithTop Γ) ≤ ↑(toLex (a,b)) at below
    change ∀ k, (↑(toLex (a,b)) : WithTop Γ) ≤ ↑(high k) at above
    have h₁ := Prod.Lex.toLex_le_toLex.mp (WithTop.coe_le_coe.mp (below (b.natAbs + 1)))
    have h₂ := Prod.Lex.toLex_le_toLex.mp (WithTop.coe_le_coe.mp (above (b - 1)))
    have hb := le_abs_self b
    simp at h₁ h₂
    omega

theorem noCoeq : ¬ HasLaxCoequalizers Γ := by
  intro H
  let f := hom (v := fun _ : ℕ => low 0) (w := low) id
    (fun n => Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, by simp⟩))
  let g := hom (v := fun _ : ℕ => low 0) (w := low) (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨Q,q,eqfg,desc⟩ := H _ _ f g
  let x := q.map (some 0)
  have same (n : ℕ) : q.map (some n) = x := eqfg (some n)
  apply gap (Q.val x)
  · intro n
    rw [← same n]
    exact q.increasing (some n)
  · intro k
    let h := hom (v := low) (w := fun _ : Unit => high k) (fun _ => ()) (fun n => low_le_high n k)
    have equal : ∀ a, h.map (f.map a) = h.map (g.map a) := by
      intro a; cases a <;> rfl
    obtain ⟨u,fac,_⟩ := desc _ h equal
    have hv := u.increasing x
    change Q.val x ≤ (obj (fun _ : Unit => high k)).val (u.map (q.map (some 0))) at hv
    rw [fac (some 0)] at hv
    exact hv

end MosaicWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2608_10616.main) := by
  intro allGroups
  exact MosaicWitness.noCoeq (allGroups (ℤ ×ₗ ℤ))
