import OMAStatements.S_arxiv_2308_00850
import Mathlib

namespace D2308

open OMA.S_arxiv_2308_00850

lemma anti_app (θ : Bool) (a b : List Bool) : anti θ (a ++ b) = anti θ b ++ anti θ a := by
  cases θ <;> simp [anti]

lemma anti_anti (θ : Bool) (a : List Bool) : anti θ (anti θ a) = a := by
  cases θ <;> simp [anti, List.map_reverse, Function.comp_def]

lemma len_anti (θ : Bool) (a : List Bool) : (anti θ a).length = a.length := by
  cases θ <;> simp [anti]

def cut (θ : Bool) (u : List Bool) : ℕ :=
  ((List.range (u.length + 1)).find? fun i => anti θ (u.drop i) == u.drop i).getD u.length

def clos (θ : Bool) (u : List Bool) : List Bool := u ++ anti θ (u.take (cut θ u))

lemma clos_spec (θ : Bool) (u : List Bool) : IsClosure θ u (clos θ u) := by
  have hc : cut θ u ≤ u.length ∧ anti θ (u.drop (cut θ u)) = u.drop (cut θ u) ∧
      ∀ j < cut θ u, anti θ (u.drop j) ≠ u.drop j := by
    unfold cut
    cases hf : (List.range (u.length + 1)).find? fun i => anti θ (u.drop i) == u.drop i with
    | none =>
      have := (List.find?_range_eq_none.mp hf) u.length (by omega)
      simp [anti] at this
    | some i =>
      obtain ⟨h1, h2, h3⟩ := List.find?_range_eq_some.mp hf
      simp only [Option.getD_some]
      exact ⟨by simp at h2; omega, by simpa using h1, fun j hj => by simpa using h3 j hj⟩
  refine ⟨List.prefix_append _ _, ?_, fun q hq hqf => ?_⟩
  · have hu : anti θ u = u.drop (cut θ u) ++ anti θ (u.take (cut θ u)) := by
      conv_lhs => rw [← List.take_append_drop (cut θ u) u]
      rw [anti_app, hc.2.1]
    unfold clos
    rw [anti_app, anti_anti, hu, ← List.append_assoc, List.take_append_drop]
  · obtain ⟨s, rfl⟩ := hq
    have hlen : (clos θ u).length = u.length + cut θ u := by
      simp [clos, len_anti]; omega
    rw [hlen, List.length_append]
    by_contra! hlt
    have hs : s.length ≤ u.length := by omega
    have hu : u = u.take s.length ++ u.drop s.length := (List.take_append_drop _ _).symm
    rw [hu, anti_app, anti_app] at hqf
    simp only [List.append_assoc] at hqf
    have h1 := List.append_inj hqf (by simp [len_anti]; omega)
    exact hc.2.2 s.length (by omega) (List.append_inj h1.2 (by simp [len_anti])).1

def Δ0 (n : ℕ) : Bool := [false, false, true, true, true, false].getD n false
def Θ0 (n : ℕ) : Bool := [true, true, true, false, false, true].getD n true

def ws : ℕ → List Bool
  | 0 => []
  | n + 1 => clos (Θ0 n) (ws n ++ [Δ0 n])

abbrev pos : Fin 5 → ℕ := ![6, 11, 16, 23, 28]
abbrev len : Fin 5 → ℕ := ![5, 5, 7, 5, 5]

end D2308

open D2308 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2308_00850.main) := by
  intro h
  obtain ⟨Γ, hcard, hA⟩ := h Δ0 Θ0 ws ⟨rfl, fun n => clos_spec (Θ0 n) (ws n ++ [Δ0 n])⟩ 6
  have hW : (ws 6).length = 39 := by decide +kernel
  have huniq : ∀ (k : Fin 5) (i' : Fin 40), i'.val + len k ≤ 39 →
      ((ws 6).drop i'.val).take (len k) = ((ws 6).drop (pos k)).take (len k) →
      i'.val = pos k := by decide +kernel
  have hit (k : Fin 5) : ∃ γ ∈ Γ, pos k ≤ γ ∧ γ < pos k + len k := by
    have hp : 0 < len k ∧ pos k + len k ≤ 39 := by fin_cases k <;> decide
    obtain ⟨i', γ, hγ, h1, h2, h3, h4⟩ := hA.2 (pos k) (pos k + len k) (by omega) (by omega)
    simp only [Nat.add_sub_cancel_left] at h1 h2 h4
    have hi : i' = pos k := huniq k ⟨i', by omega⟩ (hW ▸ h1) h2
    exact ⟨γ, hγ, hi ▸ h3, hi ▸ h4⟩
  choose f hfΓ hlo hhi using hit
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin 5)) := fun a _ b _ hab => by
    have := hlo a; have := hhi a; have := hlo b; have := hhi b
    fin_cases a <;> fin_cases b <;> simp [pos, len] at * <;> omega
  have := Finset.card_le_card_of_injOn f (fun a _ => hfΓ a) hinj
  simp at this; omega
