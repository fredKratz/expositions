import OMAStatements.S_opg_infinite_uniquely_hamiltonian_graphs

-- Problem: Unique Hamiltonicity for one-ended regular graphs (Mohar Problem 2)
-- Credit: @draonbioetl
--
-- The witness is cubic.  Every u ≥ 1 lies in a 4-cycle block {4b+1, ..., 4b+4} and has one
-- further neighbour `other u`; the vertex 0 is joined to 1, 5 and 19.  Apart from 3 -- 11,
-- every edge joins an even vertex to an odd one.  Walking outwards from 0 along a spanning
-- double ray never uses 3 -- 11, after which a flow count across the layers forces every edge.

namespace OMA.UHG

open OMA.S_opg_infinite_uniquely_hamiltonian_graphs

def up (a b : ℕ) : Prop :=
  (a % 4 ≠ 0 ∧ b = a + 1) ∨ (a % 4 = 1 ∧ b = a + 3) ∨
  ((a % 4 = 0 ∨ a % 8 = 2) ∧ b = a + 5) ∨ (a % 8 = 6 ∧ b = a + 21) ∨
  (a = 0 ∧ (b = 1 ∨ b = 19)) ∨ (a = 3 ∧ b = 11)

lemma up_lt {a b : ℕ} (h : up a b) : a < b := by
  unfold up at h; omega

lemma up1 {a b : ℕ} (h : a % 4 ≠ 0) (h' : b = a + 1) : up a b := Or.inl ⟨h, h'⟩
lemma up2 {a b : ℕ} (h : a % 4 = 1) (h' : b = a + 3) : up a b := Or.inr (Or.inl ⟨h, h'⟩)
lemma up3 {a b : ℕ} (h : a % 4 = 0 ∨ a % 8 = 2) (h' : b = a + 5) : up a b :=
  Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
lemma up4 {a b : ℕ} (h : a % 8 = 6) (h' : b = a + 21) : up a b :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩)))
lemma up5 {a b : ℕ} (h : a = 0) (h' : b = 1 ∨ b = 19) : up a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h'⟩))))
lemma up6 {a b : ℕ} (h : a = 3) (h' : b = 11) : up a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, h'⟩))))

def G : SimpleGraph ℕ where
  Adj a b := up a b ∨ up b a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => absurd (h.elim up_lt up_lt) (lt_irrefl a)⟩

lemma adj_iff (a b : ℕ) : G.Adj a b ↔ up a b ∨ up b a := Iff.rfl

/-- The neighbour of `u ≥ 1` outside its block. -/
def other (u : ℕ) : ℕ :=
  if u = 3 then 11 else if u = 11 then 3 else if u = 1 ∨ u = 5 ∨ u = 19 then 0
  else if u % 4 = 0 ∨ u % 8 = 2 then u + 5 else if u % 8 = 6 then u + 21
  else if u % 8 = 3 then u - 21 else u - 5

lemma other_cases (u : ℕ) :
    (u = 3 ∧ other u = 11) ∨ (u = 11 ∧ other u = 3) ∨
    ((u = 1 ∨ u = 5 ∨ u = 19) ∧ other u = 0) ∨
    ((u % 4 = 0 ∨ u % 8 = 2) ∧ other u = u + 5) ∨ (u % 8 = 6 ∧ other u = u + 21) ∨
    (u % 8 = 3 ∧ 27 ≤ u ∧ other u = u - 21) ∨
    ((u % 4 = 1 ∨ u % 8 = 7) ∧ 7 ≤ u ∧ other u = u - 5) := by
  unfold other
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, by omega, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)))))

lemma other_add5 {u : ℕ} (hu : u % 4 = 0 ∨ u % 8 = 2) : other u = u + 5 := by
  rcases other_cases u with h | h | h | h | h | h | h <;> omega

lemma other_add21 {u : ℕ} (hu : u % 8 = 6) : other u = u + 21 := by
  rcases other_cases u with h | h | h | h | h | h | h <;> omega

lemma other_of_add5 {u : ℕ} (hu : u % 4 = 0 ∨ u % 8 = 2) : other (u + 5) = u := by
  rcases other_cases (u + 5) with h | h | h | h | h | h | h <;> omega

lemma other_of_add21 {u : ℕ} (hu : u % 8 = 6) : other (u + 21) = u := by
  rcases other_cases (u + 21) with h | h | h | h | h | h | h <;> omega

/-- The two neighbours inside the block. -/
def in1 (u : ℕ) : ℕ := if u % 4 = 1 then u + 3 else u - 1
def in2 (u : ℕ) : ℕ := if u % 4 = 0 then u - 3 else u + 1

lemma in1_cases (u : ℕ) : (u % 4 = 1 ∧ in1 u = u + 3) ∨ (u % 4 ≠ 1 ∧ in1 u = u - 1) := by
  unfold in1; split_ifs <;> omega
lemma in2_cases (u : ℕ) : (u % 4 = 0 ∧ in2 u = u - 3) ∨ (u % 4 ≠ 0 ∧ in2 u = u + 1) := by
  unfold in2; split_ifs <;> omega

lemma adj_pos {u : ℕ} (hu : u ≠ 0) (w : ℕ) :
    G.Adj u w ↔ w = in1 u ∨ w = in2 u ∨ w = other u := by
  have h1 := in1_cases u
  have h2 := in2_cases u
  have h3 := other_cases u
  rw [adj_iff]
  constructor
  · rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h))
    · right; left; omega
    · left; omega
    · right; right; rw [other_add5 h.1]; exact h.2
    · right; right; rw [other_add21 h.1]; exact h.2
    · omega
    · right; right; rw [h.1, h.2]; rfl
    · left; omega
    · right; left; omega
    · right; right; rw [h.2, other_of_add5 h.1]
    · right; right; rw [h.2, other_of_add21 h.1]
    · right; right; obtain ⟨rfl, rfl | rfl⟩ := h <;> rfl
    · right; right; rw [h.1, h.2]; rfl
  · rintro (h | h | h)
    · rcases h1 with h1 | h1
      · exact Or.inl (up2 h1.1 (by omega))
      · exact Or.inr (up1 (by omega) (by omega))
    · rcases h2 with h2 | h2
      · exact Or.inr (up2 (by omega) (by omega))
      · exact Or.inl (up1 h2.1 (by omega))
    · rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3
      · exact Or.inl (up6 h3.1 (by omega))
      · exact Or.inr (up6 (by omega) h3.1)
      · obtain ⟨rfl | rfl | rfl, h3⟩ := h3
        · exact Or.inr (up5 (by omega) (Or.inl rfl))
        · exact Or.inr (up3 (by omega) (by omega))
        · exact Or.inr (up5 (by omega) (Or.inr rfl))
      · exact Or.inl (up3 h3.1 (by omega))
      · exact Or.inl (up4 h3.1 (by omega))
      · exact Or.inr (up4 (by omega) (by omega))
      · exact Or.inr (up3 (by omega) (by omega))

lemma adj_zero (w : ℕ) : G.Adj 0 w ↔ w = 1 ∨ w = 5 ∨ w = 19 := by
  rw [adj_iff]
  constructor
  · rintro ((h | h | h | h | h | h) | h)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact absurd (up_lt h) (by omega)
  · rintro (h | h | h)
    · exact Or.inl (up5 rfl (Or.inl h))
    · exact Or.inl (up3 (Or.inl rfl) h)
    · exact Or.inl (up5 rfl (Or.inr h))

lemma distinct {u : ℕ} (hu : u ≠ 0) :
    in1 u ≠ in2 u ∧ in1 u ≠ other u ∧ in2 u ≠ other u := by
  rcases in1_cases u with h1 | h1 <;> rcases in2_cases u with h2 | h2 <;>
    rcases other_cases u with h3 | h3 | h3 | h3 | h3 | h3 | h3 <;>
    refine ⟨?_, ?_, ?_⟩ <;> omega

lemma in1_par {u : ℕ} (hu : u ≠ 0) : (in1 u + u) % 2 = 1 := by
  rcases in1_cases u with h1 | h1 <;> omega

lemma in2_par {u : ℕ} (hu : u ≠ 0) : (in2 u + u) % 2 = 1 := by
  rcases in2_cases u with h1 | h1 <;> omega

lemma other_even {u : ℕ} (h : u % 2 = 0) :
    other u % 2 = 1 ∧ other (other u) = u := by
  by_cases h6 : u % 8 = 6
  · rw [other_add21 h6, other_of_add21 h6]; omega
  · have h5 : u % 4 = 0 ∨ u % 8 = 2 := by omega
    rw [other_add5 h5, other_of_add5 h5]; omega

lemma other_in1 (u : ℕ) : u ≠ other (in1 u) := by
  rcases in1_cases u with h1 | h1 <;>
    rcases other_cases (in1 u) with h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega

lemma other_in2 (u : ℕ) : u ≠ other (in2 u) := by
  rcases in2_cases u with h1 | h1 <;>
    rcases other_cases (in2 u) with h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> omega

lemma nbrs (u : ℕ) : ∃ p q r : ℕ, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    ∀ w, G.Adj u w ↔ w = p ∨ w = q ∨ w = r := by
  by_cases hu : u = 0
  · subst hu
    exact ⟨1, 5, 19, by norm_num, by norm_num, by norm_num, adj_zero⟩
  · obtain ⟨h1, h2, h3⟩ := distinct hu
    exact ⟨_, _, _, h1, h2, h3, adj_pos hu⟩

lemma regular (u : ℕ) : (G.neighborSet u).Finite ∧ (G.neighborSet u).ncard = 3 := by
  obtain ⟨p, q, r, h1, h2, h3, h⟩ := nbrs u
  have : G.neighborSet u = {p, q, r} := by
    ext w; simpa using h w
  rw [this]
  exact ⟨Set.toFinite _, Set.ncard_eq_three.2 ⟨p, q, r, h1, h2, h3, rfl⟩⟩

/-! ### Connectedness and the single end -/

lemma tail_reach (S : Set ℕ) (N : ℕ) (hS : ∀ x, 8 * N + 1 ≤ x → x ∈ S) :
    ∀ c (hc : 8 * N + 1 ≤ c),
      (G.induce S).Reachable ⟨8 * N + 1, hS _ le_rfl⟩ ⟨c, hS _ hc⟩ := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc
    have step : ∀ a b (ha : 8 * N + 1 ≤ a) (hb : 8 * N + 1 ≤ b), G.Adj a b →
        (G.induce S).Reachable ⟨8 * N + 1, hS _ le_rfl⟩ ⟨a, hS _ ha⟩ →
        (G.induce S).Reachable ⟨8 * N + 1, hS _ le_rfl⟩ ⟨b, hS _ hb⟩ := by
      intro a b ha hb hab h
      exact h.trans (SimpleGraph.Adj.reachable (by simpa using hab))
    by_cases h0 : c = 8 * N + 1
    · subst h0; exact SimpleGraph.Reachable.refl _
    by_cases h1 : c % 8 = 1
    · exact step (c - 5) c (by omega) hc (Or.inl (up3 (by omega) (by omega)))
        (ih _ (by omega) (by omega))
    by_cases h2 : c % 8 = 2 ∨ c % 8 = 3 ∨ c % 8 = 4 ∨ c % 8 = 0
    · exact step (c - 1) c (by omega) hc (Or.inl (up1 (by omega) (by omega)))
        (ih _ (by omega) (by omega))
    by_cases h3 : c % 8 = 7
    · exact step (c - 5) c (by omega) hc (Or.inl (up3 (by omega) (by omega)))
        (ih _ (by omega) (by omega))
    by_cases h4 : c % 8 = 6
    · exact step (c + 1) c (by omega) hc (Or.inr (up1 (by omega) (by omega)))
        (step (c - 4) (c + 1) (by omega) (by omega) (Or.inl (up3 (by omega) (by omega)))
        (ih _ (by omega) (by omega)))
    · exact step (c + 1) c (by omega) hc (Or.inr (up1 (by omega) (by omega)))
        (step (c + 2) (c + 1) (by omega) (by omega) (Or.inr (up1 (by omega) (by omega)))
        (step (c - 3) (c + 2) (by omega) (by omega) (Or.inl (up3 (by omega) (by omega)))
        (ih _ (by omega) (by omega))))

lemma reach_one (c : ℕ) : G.Reachable 1 c := by
  by_cases h : c = 0
  · subst h
    exact SimpleGraph.Adj.reachable ((adj_zero 1).2 (Or.inl rfl)).symm
  · have h' := tail_reach Set.univ 0 (fun _ _ => trivial) c (by omega)
    exact h'.map (SimpleGraph.Embedding.induce Set.univ).toHom

lemma connected : G.Connected :=
  SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨1, reach_one⟩

lemma oneEnd : HasOneEnd G := by
  intro removed remaining
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ removed, x ≤ M :=
    ⟨removed.sup id, fun x hx => Finset.le_sup (f := id) hx⟩
  have hS : ∀ x, 8 * M + 1 ≤ x → x ∈ ((removed : Set ℕ)ᶜ) := by
    intro x hx hmem
    have := hM x (by simpa using hmem)
    omega
  have hr := tail_reach _ M hS
  refine ⟨remaining.connectedComponentMk ⟨8 * M + 1, hS _ le_rfl⟩, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (⟨8 * M + 1 + n, hS _ (by omega)⟩ : ((removed : Set ℕ)ᶜ : Set ℕ))) ?_ ?_
    · intro a b hab
      have := congrArg Subtype.val hab
      simp at this
      exact this
    · intro n
      exact SimpleGraph.ConnectedComponent.sound (hr _ (by omega)).symm
  · intro C hC
    by_contra hne
    apply hC
    refine Set.Finite.subset
      (Set.Finite.preimage (f := (Subtype.val : ((removed : Set ℕ)ᶜ : Set ℕ) → ℕ))
        Subtype.val_injective.injOn (Set.finite_Iio (8 * M + 1))) ?_
    intro x hx
    by_contra hlt
    have hge : 8 * M + 1 ≤ x.1 := by simpa using hlt
    apply hne
    have hx' : remaining.connectedComponentMk x = C := hx
    rw [← hx']
    exact SimpleGraph.ConnectedComponent.sound (hr _ hge).symm

/-! ### Existence of a spanning double ray -/

def rayF (n : ℤ) : ℕ :=
  if 0 < n then 8 * ((n - 1).toNat / 4) + (n - 1).toNat % 4 + 1
  else if n = 0 then 0 else 8 * ((-n - 1).toNat / 4) + (-n - 1).toNat % 4 + 5

def rayI (k : ℕ) : ℤ :=
  if k = 0 then 0
  else if (k - 1) / 4 % 2 = 0 then ((4 * ((k - 1) / 8) + (k - 1) % 4 : ℕ) : ℤ) + 1
  else -(((4 * ((k - 1) / 8) + (k - 1) % 4 : ℕ) : ℤ) + 1)

lemma rayF_pos (m : ℕ) : rayF ((m : ℤ) + 1) = 8 * (m / 4) + m % 4 + 1 := by
  unfold rayF
  rw [if_pos (by omega), show ((m : ℤ) + 1 - 1).toNat = m by omega]

lemma rayF_neg (m : ℕ) : rayF (-((m : ℤ) + 1)) = 8 * (m / 4) + m % 4 + 5 := by
  unfold rayF
  rw [if_neg (by omega), if_neg (by omega),
    show (-(-((m : ℤ) + 1)) - 1).toNat = m by omega]

def ray : ℤ ≃ ℕ where
  toFun := rayF
  invFun := rayI
  left_inv := by
    intro n
    rcases lt_trichotomy n 0 with h | h | h
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      rw [rayF_neg]
      unfold rayI
      rw [if_neg (by omega), if_neg (by omega)]
      congr 2
      congr 1
      omega
    · subst h; rfl
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
      rw [rayF_pos]
      unfold rayI
      rw [if_neg (by omega), if_pos (by omega)]
      congr 2
      omega
  right_inv := by
    intro k
    by_cases h0 : k = 0
    · subst h0; rfl
    · unfold rayI
      rw [if_neg h0]
      by_cases h1 : (k - 1) / 4 % 2 = 0
      · rw [if_pos h1, rayF_pos]; omega
      · rw [if_neg h1, rayF_neg]; omega

lemma ray_pos (m : ℕ) : ray ((m : ℤ) + 1) = 8 * (m / 4) + m % 4 + 1 := rayF_pos m

lemma ray_neg (m : ℕ) : ray (-((m : ℤ) + 1)) = 8 * (m / 4) + m % 4 + 5 := rayF_neg m

lemma ray_adj (i : ℤ) : G.Adj (ray i) (ray (i + 1)) := by
  rw [adj_iff]
  rcases lt_trichotomy i (-1) with h | h | h
  · right
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -(((m + 1 : ℕ) : ℤ) + 1) := ⟨(-i - 2).toNat, by omega⟩
    rw [ray_neg, show -(((m + 1 : ℕ) : ℤ) + 1) + 1 = -((m : ℤ) + 1) by push_cast; ring, ray_neg]
    by_cases h4 : m % 4 = 3
    · exact up3 (by omega) (by omega)
    · exact up1 (by omega) (by omega)
  · subst h
    right
    exact up3 (a := 0) (b := 5) (Or.inl rfl) rfl
  · rcases eq_or_lt_of_le (show 0 ≤ i by omega) with h0 | h0
    · subst h0
      left
      exact up5 (a := 0) (b := 1) rfl (Or.inl rfl)
    · left
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = (m : ℤ) + 1 := ⟨(i - 1).toNat, by omega⟩
      rw [ray_pos, show (m : ℤ) + 1 + 1 = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring, ray_pos]
      by_cases h4 : m % 4 = 3
      · exact up3 (by omega) (by omega)
      · exact up1 (by omega) (by omega)

/-! ### Uniqueness -/

section Uniq

variable (edges : Set (Sym2 ℕ)) (v : ℤ ≃ ℕ)

open Classical in
/-- Indicator of an edge. -/
noncomputable def E (a b : ℕ) : ℕ := if s(a, b) ∈ edges then 1 else 0

lemma E_comm (a b : ℕ) : E edges a b = E edges b a := by
  unfold E; rw [Sym2.eq_swap]

lemma E_le (a b : ℕ) : E edges a b ≤ 1 := by
  unfold E; split_ifs <;> omega

lemma E_eq_one (a b : ℕ) : E edges a b = 1 ↔ s(a, b) ∈ edges := by
  unfold E; split_ifs with h <;> simp [h]

/-- Indicator of the edge of `u` leaving its block. -/
noncomputable def X (u : ℕ) : ℕ := E edges u (other u)

lemma X_le (u : ℕ) : X edges u ≤ 1 := E_le _ _ _

variable {edges v}
variable (hadj : ∀ i : ℤ, G.Adj (v i) (v (i + 1)))
  (hedges : edges = Set.range (fun i : ℤ => s(v i, v (i + 1))))

include hedges in
lemma E_iff (a b : ℕ) :
    E edges a b = 1 ↔ v.symm b = v.symm a + 1 ∨ v.symm a = v.symm b + 1 := by
  rw [E_eq_one, hedges]
  constructor
  · rintro ⟨i, hi⟩
    simp only [Sym2.eq_iff] at hi
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro (h | h)
    · exact ⟨v.symm a, by simp only [← h, Equiv.apply_symm_apply]⟩
    · refine ⟨v.symm b, ?_⟩
      simp only [← h, Equiv.apply_symm_apply]
      exact Sym2.eq_swap

include hadj hedges in
lemma E_adj {a b : ℕ} (h : E edges a b = 1) : G.Adj a b := by
  rcases (E_iff hedges a b).1 h with h | h
  · have := hadj (v.symm a)
    rwa [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  · have := hadj (v.symm b)
    rw [← h, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.symm

include hadj hedges in
lemma deg2 {u p q r : ℕ} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : q ≠ r)
    (h : ∀ w, G.Adj u w ↔ w = p ∨ w = q ∨ w = r) :
    E edges u p + E edges u q + E edges u r = 2 := by
  have hs := hadj (v.symm u)
  have hp := (hadj (v.symm u - 1)).symm
  rw [sub_add_cancel] at hp
  rw [Equiv.apply_symm_apply, h] at hs hp
  have i1 : v.symm p ≠ v.symm q := fun e => h1 (v.symm.injective e)
  have i2 : v.symm p ≠ v.symm r := fun e => h2 (v.symm.injective e)
  have i3 : v.symm q ≠ v.symm r := fun e => h3 (v.symm.injective e)
  simp only [← Equiv.eq_symm_apply] at hs hp
  have ep := E_iff hedges u p
  have eq := E_iff hedges u q
  have er := E_iff hedges u r
  have lp := E_le edges u p
  have lq := E_le edges u q
  have lr := E_le edges u r
  generalize E edges u p = A at *
  generalize E edges u q = B at *
  generalize E edges u r = C at *
  generalize v.symm u = u' at *
  generalize v.symm p = p' at *
  generalize v.symm q = q' at *
  generalize v.symm r = r' at *
  clear h h1 h2 h3
  rcases hs with hs | hs | hs <;> rcases hp with hp | hp | hp <;> omega

include hadj hedges in
lemma deg_pos {u : ℕ} (hu : u ≠ 0) :
    E edges u (in1 u) + E edges u (in2 u) + X edges u = 2 := by
  obtain ⟨h1, h2, h3⟩ := distinct hu
  exact deg2 hadj hedges h1 h2 h3 (adj_pos hu)

include hedges in
lemma no_four {a b c d : ℕ} (hac : a ≠ c) (hbd : b ≠ d) :
    E edges a b + E edges b c + E edges c d + E edges a d ≤ 3 := by
  have i1 : v.symm a ≠ v.symm c := fun e => hac (v.symm.injective e)
  have i2 : v.symm b ≠ v.symm d := fun e => hbd (v.symm.injective e)
  have e1 := E_iff hedges a b
  have e2 := E_iff hedges b c
  have e3 := E_iff hedges c d
  have e4 := E_iff hedges a d
  have l1 := E_le edges a b
  have l2 := E_le edges b c
  have l3 := E_le edges c d
  have l4 := E_le edges a d
  by_contra hcon
  have f1 := e1.1 (by omega)
  have f2 := e2.1 (by omega)
  have f3 := e3.1 (by omega)
  have f4 := e4.1 (by omega)
  omega

/-- The local equations in the block `{4b+1, ..., 4b+4}`. -/
structure Block (edges : Set (Sym2 ℕ)) (b : ℕ) : Prop where
  d1 : E edges (4 * b + 1) (4 * b + 2) + E edges (4 * b + 1) (4 * b + 4) + X edges (4 * b + 1) = 2
  d2 : E edges (4 * b + 1) (4 * b + 2) + E edges (4 * b + 2) (4 * b + 3) + X edges (4 * b + 2) = 2
  d3 : E edges (4 * b + 2) (4 * b + 3) + E edges (4 * b + 3) (4 * b + 4) + X edges (4 * b + 3) = 2
  d4 : E edges (4 * b + 3) (4 * b + 4) + E edges (4 * b + 1) (4 * b + 4) + X edges (4 * b + 4) = 2
  nf : E edges (4 * b + 1) (4 * b + 2) + E edges (4 * b + 2) (4 * b + 3) +
    E edges (4 * b + 3) (4 * b + 4) + E edges (4 * b + 1) (4 * b + 4) ≤ 3

include hadj hedges in
lemma block (b : ℕ) : Block edges b := by
  have g1 := deg_pos hadj hedges (u := 4 * b + 1) (by omega)
  have g2 := deg_pos hadj hedges (u := 4 * b + 2) (by omega)
  have g3 := deg_pos hadj hedges (u := 4 * b + 3) (by omega)
  have g4 := deg_pos hadj hedges (u := 4 * b + 4) (by omega)
  rw [show in1 (4 * b + 1) = 4 * b + 4 by unfold in1; split_ifs <;> omega,
    show in2 (4 * b + 1) = 4 * b + 2 by unfold in2; split_ifs <;> omega] at g1
  rw [show in1 (4 * b + 2) = 4 * b + 1 by unfold in1; split_ifs <;> omega,
    show in2 (4 * b + 2) = 4 * b + 3 by unfold in2; split_ifs <;> omega,
    E_comm edges (4 * b + 2) (4 * b + 1)] at g2
  rw [show in1 (4 * b + 3) = 4 * b + 2 by unfold in1; split_ifs <;> omega,
    show in2 (4 * b + 3) = 4 * b + 4 by unfold in2; split_ifs <;> omega,
    E_comm edges (4 * b + 3) (4 * b + 2)] at g3
  rw [show in1 (4 * b + 4) = 4 * b + 3 by unfold in1; split_ifs <;> omega,
    show in2 (4 * b + 4) = 4 * b + 1 by unfold in2; split_ifs <;> omega,
    E_comm edges (4 * b + 4) (4 * b + 3), E_comm edges (4 * b + 4) (4 * b + 1)] at g4
  exact ⟨by omega, by omega, by omega, by omega,
    no_four hedges (by omega) (by omega)⟩

include hadj hedges in
/-- For a vertex `u ≥ 1` with block neighbours `x`, `z`: how the indicators interact. -/
lemma local_facts {u : ℕ} (hu : u ≠ 0) :
    E edges u (in1 u) + E edges u (in2 u) + X edges u = 2 ∧
    (X edges u = 0 → X edges (in1 u) + X edges (in2 u) = 1) := by
  refine ⟨deg_pos hadj hedges hu, ?_⟩
  obtain ⟨b, h⟩ : ∃ b, u = 4 * b + 1 ∨ u = 4 * b + 2 ∨ u = 4 * b + 3 ∨ u = 4 * b + 4 :=
    ⟨(u - 1) / 4, by omega⟩
  obtain ⟨d1, d2, d3, d4, nf⟩ := block hadj hedges b
  have x1 := X_le edges (4 * b + 1)
  have x2 := X_le edges (4 * b + 2)
  have x3 := X_le edges (4 * b + 3)
  have x4 := X_le edges (4 * b + 4)
  rcases h with rfl | rfl | rfl | rfl
  · rw [show in1 (4 * b + 1) = 4 * b + 4 by unfold in1; split_ifs <;> omega,
      show in2 (4 * b + 1) = 4 * b + 2 by unfold in2; split_ifs <;> omega]
    omega
  · rw [show in1 (4 * b + 2) = 4 * b + 1 by unfold in1; split_ifs <;> omega,
      show in2 (4 * b + 2) = 4 * b + 3 by unfold in2; split_ifs <;> omega]
    omega
  · rw [show in1 (4 * b + 3) = 4 * b + 2 by unfold in1; split_ifs <;> omega,
      show in2 (4 * b + 3) = 4 * b + 4 by unfold in2; split_ifs <;> omega]
    omega
  · rw [show in1 (4 * b + 4) = 4 * b + 3 by unfold in1; split_ifs <;> omega,
      show in2 (4 * b + 4) = 4 * b + 1 by unfold in2; split_ifs <;> omega]
    omega

/-- Orientation of the darts of the double ray. -/
def Fwd (edges : Set (Sym2 ℕ)) (x y : ℕ) : Prop :=
  (x % 2 = 0 ∧ y % 2 = 1 ∧ x = other y) ∨
  (x % 2 = 1 ∧ y % 2 = 0 ∧ x ≠ other y ∧ (X edges x = 1 ∨ X edges y = 1)) ∨
  (x % 2 = 0 ∧ y % 2 = 1 ∧ x ≠ other y ∧ X edges x = 0 ∧ X edges y = 0)

include hadj hedges in
lemma fwd_step {x y z : ℕ} (hy : y ≠ 0) (hxz : x ≠ z)
    (hx : E edges y x = 1) (hz : E edges y z = 1) (hF : Fwd edges x y) : Fwd edges y z := by
  have ax := (adj_pos hy x).1 (E_adj hadj hedges hx)
  have az := (adj_pos hy z).1 (E_adj hadj hedges hz)
  obtain ⟨hd, hl⟩ := local_facts hadj hedges hy
  obtain ⟨n1, n2, n3⟩ := distinct hy
  have lx := X_le edges y
  have k1 := X_le edges (in1 y)
  have k2 := X_le edges (in2 y)
  have p1 := in1_par hy
  have p2 := in2_par hy
  have q1 := other_in1 y
  have q2 := other_in2 y
  rcases ax with rfl | rfl | rfl
  · rcases az with rfl | rfl | rfl
    · exact absurd rfl hxz
    · rcases hF with h | h | h
      · exact absurd h.2.2 n2
      · exact Or.inr (Or.inr ⟨by omega, by omega, q2, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega, q2, by omega⟩)
    · change X edges y = 1 at hz
      rcases hF with h | h | h
      · exact absurd h.2.2 n2
      · obtain ⟨o1, o2⟩ := other_even h.2.1
        exact Or.inl ⟨h.2.1, o1, o2.symm⟩
      · omega
  · rcases az with rfl | rfl | rfl
    · rcases hF with h | h | h
      · exact absurd h.2.2 n3
      · exact Or.inr (Or.inr ⟨by omega, by omega, q1, by omega, by omega⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega, q1, by omega⟩)
    · exact absurd rfl hxz
    · change X edges y = 1 at hz
      rcases hF with h | h | h
      · exact absurd h.2.2 n3
      · obtain ⟨o1, o2⟩ := other_even h.2.1
        exact Or.inl ⟨h.2.1, o1, o2.symm⟩
      · omega
  · change X edges y = 1 at hx
    rcases hF with h | h | h
    · rcases az with rfl | rfl | rfl
      · exact Or.inr (Or.inl ⟨h.2.1, by omega, q1, Or.inl hx⟩)
      · exact Or.inr (Or.inl ⟨h.2.1, by omega, q2, Or.inl hx⟩)
      · exact absurd rfl hxz
    · exact absurd rfl h.2.2.1
    · exact absurd rfl h.2.2.1

include hadj hedges in
lemma fwd_walk (w : ℕ → ℕ) (h0 : w 0 = 0) (hinj : Function.Injective w)
    (hE : ∀ k, E edges (w k) (w (k + 1)) = 1) (k : ℕ) : Fwd edges (w k) (w (k + 1)) := by
  induction k with
  | zero =>
    have h1 := (adj_zero _).1 (h0 ▸ E_adj hadj hedges (hE 0))
    rw [h0]
    left
    rcases h1 with h1 | h1 | h1 <;> rw [h1] <;> exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    refine fwd_step hadj hedges ?_ ?_ ?_ (hE (k + 1)) ih
    · intro h; rw [← h0] at h; exact absurd (hinj h) (by omega)
    · intro h; exact absurd (hinj h) (by omega)
    · rw [E_comm]; exact hE k

include hadj hedges in
lemma fwd_three (w : ℕ → ℕ) (h0 : w 0 = 0) (hinj : Function.Injective w)
    (hE : ∀ k, E edges (w k) (w (k + 1)) = 1) (k : ℕ) (hk : w k = 3) : X edges 3 = 0 := by
  obtain _ | k := k
  · omega
  have h := fwd_walk hadj hedges w h0 hinj hE k
  rw [hk] at h
  have := X_le edges 3
  have e : other 3 = 11 := rfl
  rcases h with h | h | h
  · rw [e] at h; omega
  · omega
  · exact h.2.2.2.2

include hadj hedges in
lemma X_three : X edges 3 = 0 := by
  rcases le_total (v.symm 0) (v.symm 3) with h | h
  · refine fwd_three hadj hedges (fun k => v (v.symm 0 + k)) (by simp) ?_ ?_
      (v.symm 3 - v.symm 0).toNat ?_
    · intro a b hab
      have := v.injective hab
      omega
    · intro k
      rw [E_iff hedges]
      simp only [Equiv.symm_apply_apply]
      omega
    · rw [show v.symm 0 + ((v.symm 3 - v.symm 0).toNat : ℤ) = v.symm 3 by omega]
      simp
  · refine fwd_three hadj hedges (fun k => v (v.symm 0 - k)) (by simp) ?_ ?_
      (v.symm 0 - v.symm 3).toNat ?_
    · intro a b hab
      have := v.injective hab
      omega
    · intro k
      rw [E_iff hedges]
      simp only [Equiv.symm_apply_apply]
      omega
    · rw [show v.symm 0 - ((v.symm 0 - v.symm 3).toNat : ℤ) = v.symm 3 by omega]
      simp

lemma X_other (u w : ℕ) (h1 : other u = w) (h2 : other w = u) : X edges u = X edges w := by
  unfold X; rw [h1, h2, E_comm]

lemma X_add5 {u : ℕ} (h : u % 4 = 0 ∨ u % 8 = 2) : X edges u = X edges (u + 5) :=
  X_other _ _ (other_add5 h) (other_of_add5 h)

lemma X_add21 {u : ℕ} (h : u % 8 = 6) : X edges u = X edges (u + 21) :=
  X_other _ _ (other_add21 h) (other_of_add21 h)

lemma X4 (j : ℕ) : X edges (8 * j + 4) = X edges (8 * (j + 1) + 1) := X_add5 (by omega)
lemma X8 (j : ℕ) : X edges (8 * j + 8) = X edges (8 * (j + 1) + 5) := X_add5 (by omega)
lemma X6 (j : ℕ) : X edges (8 * j + 6) = X edges (8 * (j + 3) + 3) := X_add21 (by omega)
lemma X7 (j : ℕ) : X edges (8 * j + 7) = X edges (8 * j + 2) := (X_add5 (by omega)).symm

include hadj hedges in
/-- The two block equations of layer `j`. -/
lemma layer (j : ℕ) :
    X edges (8 * j + 1) + X edges (8 * j + 3) =
      X edges (8 * j + 2) + X edges (8 * (j + 1) + 1) ∧
    1 ≤ X edges (8 * j + 1) + X edges (8 * j + 3) ∧
    X edges (8 * j + 5) + X edges (8 * j + 2) =
      X edges (8 * (j + 3) + 3) + X edges (8 * (j + 1) + 5) ∧
    1 ≤ X edges (8 * j + 5) + X edges (8 * j + 2) := by
  have b1 := block hadj hedges (2 * j)
  have b2 := block hadj hedges (2 * j + 1)
  obtain ⟨d1, d2, d3, d4, nf⟩ := b1
  obtain ⟨d1', d2', d3', d4', nf'⟩ := b2
  have e4 := X4 (edges := edges) j
  have e8 := X8 (edges := edges) j
  have e6 := X6 (edges := edges) j
  have e7 := X7 (edges := edges) j
  have s1 : X edges (4 * (2 * j) + 1) = X edges (8 * j + 1) := congrArg _ (by omega)
  have s2 : X edges (4 * (2 * j) + 2) = X edges (8 * j + 2) := congrArg _ (by omega)
  have s3 : X edges (4 * (2 * j) + 3) = X edges (8 * j + 3) := congrArg _ (by omega)
  have s4 : X edges (4 * (2 * j) + 4) = X edges (8 * j + 4) := congrArg _ (by omega)
  have s5 : X edges (4 * (2 * j + 1) + 1) = X edges (8 * j + 5) := congrArg _ (by omega)
  have s6 : X edges (4 * (2 * j + 1) + 2) = X edges (8 * j + 6) := congrArg _ (by omega)
  have s7 : X edges (4 * (2 * j + 1) + 3) = X edges (8 * j + 7) := congrArg _ (by omega)
  have s8 : X edges (4 * (2 * j + 1) + 4) = X edges (8 * j + 8) := congrArg _ (by omega)
  rw [s1] at d1
  rw [s2] at d2
  rw [s3] at d3
  rw [s4, e4] at d4
  rw [s5] at d1'
  rw [s6, e6] at d2'
  rw [s7, e7] at d3'
  rw [s8, e8] at d4'
  refine ⟨?_, ?_, ?_, ?_⟩
  · clear nf nf' d1' d2' d3' d4'; omega
  · clear nf' d1' d2' d3' d4'; omega
  · clear nf nf' d1 d2 d3 d4; omega
  · clear nf d1 d2 d3 d4; omega

include hadj hedges in
/-- All external indicators are forced. -/
lemma forced (j : ℕ) :
    X edges (8 * j + 1) = 1 ∧ X edges (8 * j + 2) = 0 ∧ X edges (8 * j + 3) = 0 ∧
    X edges (8 * j + 5) = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ j, a j = X edges (8 * j + 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨m, hm⟩ : ∃ a : ℕ → ℕ, ∀ j, a j = X edges (8 * j + 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ a : ℕ → ℕ, ∀ j, a j = X edges (8 * j + 3) := ⟨_, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ a : ℕ → ℕ, ∀ j, a j = X edges (8 * j + 5) := ⟨_, fun _ => rfl⟩
  have L : ∀ j, a j + c j = m j + a (j + 1) ∧ 1 ≤ a j + c j ∧
      b j + m j = c (j + 3) + b (j + 1) ∧ 1 ≤ b j + m j := by
    intro j
    simp only [ha, hm, hc, hb]
    exact layer hadj hedges j
  have c0 : c 0 = 0 := by rw [hc]; exact X_three hadj hedges
  have c1 : c 1 = 0 := by
    rw [hc, ← X_three hadj hedges]; exact X_other _ _ rfl rfl
  have z : a 0 + b 0 + c 2 = 2 := by
    have := deg2 hadj hedges (u := 0) (p := 1) (q := 5) (r := 19)
      (by norm_num) (by norm_num) (by norm_num) adj_zero
    rw [E_comm edges 0 1, E_comm edges 0 5, E_comm edges 0 19] at this
    rw [ha, hb, hc]
    exact this
  have F : ∀ j, a j + b j + c j + c (j + 1) + c (j + 2) = 2 := by
    intro j
    induction j with
    | zero => simp only [Nat.zero_add]; omega
    | succ j ih =>
      obtain ⟨l1, _, l3, _⟩ := L j
      rw [show j + 1 + 1 = j + 2 from rfl, show j + 1 + 2 = j + 3 from rfl]
      omega
  have c2 : ∀ j, c (j + 2) = 0 := by
    intro j
    have f := F (j + 1)
    rw [show j + 1 + 1 = j + 2 from rfl, show j + 1 + 2 = j + 3 from rfl] at f
    obtain ⟨_, _, l3, l4⟩ := L j
    obtain ⟨_, l2, _, _⟩ := L (j + 1)
    omega
  have cz : ∀ j, c j = 0 := by
    rintro (_ | _ | j)
    · exact c0
    · exact c1
    · exact c2 j
  have ab : ∀ j, a j ≤ 1 ∧ b j ≤ 1 := fun j => by
    rw [ha, hb]; exact ⟨X_le _ _, X_le _ _⟩
  rw [← ha, ← hm, ← hc, ← hb]
  have f := F j
  have cj := cz j
  have cj1 := cz (j + 1)
  have cj2 := cz (j + 2)
  obtain ⟨l1, l2, _, _⟩ := L j
  have h1 := ab j
  have h2 := ab (j + 1)
  have l2' := (L (j + 1)).2.1
  clear L F c2 cz ab c0 c1 z ha hm hc hb
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

include hadj hedges in
lemma X_val (u : ℕ) (hu : u ≠ 0) :
    X edges u = if u % 4 = 0 ∨ u % 4 = 1 then 1 else 0 := by
  obtain ⟨j, hj⟩ : ∃ j, u = 8 * j + 1 ∨ u = 8 * j + 2 ∨ u = 8 * j + 3 ∨ u = 8 * j + 4 ∨
      u = 8 * j + 5 ∨ u = 8 * j + 6 ∨ u = 8 * j + 7 ∨ u = 8 * j + 8 := ⟨(u - 1) / 8, by omega⟩
  have f := forced hadj hedges j
  have f1 := forced hadj hedges (j + 1)
  have f3 := forced hadj hedges (j + 3)
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [f.1, if_pos (by omega)]
  · rw [f.2.1, if_neg (by omega)]
  · rw [f.2.2.1, if_neg (by omega)]
  · rw [X4, f1.1, if_pos (by omega)]
  · rw [f.2.2.2, if_pos (by omega)]
  · rw [X6, f3.2.2.1, if_neg (by omega)]
  · rw [X7, f.2.1, if_neg (by omega)]
  · rw [X8, f1.2.2.2, if_pos (by omega)]

include hadj hedges in
lemma block_val (b : ℕ) :
    E edges (4 * b + 1) (4 * b + 2) = 1 ∧ E edges (4 * b + 2) (4 * b + 3) = 1 ∧
    E edges (4 * b + 3) (4 * b + 4) = 1 ∧ E edges (4 * b + 1) (4 * b + 4) = 0 := by
  obtain ⟨d1, d2, d3, d4, nf⟩ := block hadj hedges b
  have e1 := X_val hadj hedges (4 * b + 1) (by omega)
  have e2 := X_val hadj hedges (4 * b + 2) (by omega)
  have e3 := X_val hadj hedges (4 * b + 3) (by omega)
  have e4 := X_val hadj hedges (4 * b + 4) (by omega)
  rw [if_pos (by omega)] at e1 e4
  rw [if_neg (by omega)] at e2 e3
  have l1 := E_le edges (4 * b + 1) (4 * b + 2)
  have l2 := E_le edges (4 * b + 2) (4 * b + 3)
  have l3 := E_le edges (4 * b + 3) (4 * b + 4)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The forced edges. -/
def Hup (a b : ℕ) : Prop :=
  (a % 4 ≠ 0 ∧ b = a + 1) ∨ (a % 4 = 0 ∧ b = a + 5) ∨ (a = 0 ∧ b = 1)

include hadj hedges in
lemma E_up {a b : ℕ} (h : up a b) : E edges a b = 1 ↔ Hup a b := by
  have hb : b ≠ 0 := by have := up_lt h; omega
  have key : other b = a → (E edges a b = 1 ↔ b % 4 = 0 ∨ b % 4 = 1) := by
    intro ho
    have hx := X_val hadj hedges b hb
    unfold X at hx
    rw [ho, E_comm] at hx
    rw [hx]
    split_ifs with hc <;> simp [hc]
  unfold Hup
  rcases h with h | h | h | h | h | h
  · refine ⟨fun _ => Or.inl h, fun _ => ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, a = 4 * n + 1 ∨ a = 4 * n + 2 ∨ a = 4 * n + 3 :=
      ⟨(a - 1) / 4, by omega⟩
    obtain ⟨v1, v2, v3, v4⟩ := block_val hadj hedges n
    rw [h.2]
    rcases hn with hn | hn | hn <;> rw [hn]
    · exact v1
    · exact v2
    · exact v3
  · obtain ⟨n, hn⟩ : ∃ n, a = 4 * n + 1 := ⟨(a - 1) / 4, by omega⟩
    obtain ⟨v1, v2, v3, v4⟩ := block_val hadj hedges n
    have e : E edges a b = 0 := by rw [h.2, hn]; exact v4
    rw [e]
    constructor <;> omega
  · rw [key (by rw [h.2, other_of_add5 h.1])]
    constructor <;> omega
  · rw [key (by rw [h.2, other_of_add21 h.1])]
    constructor <;> omega
  · rw [key (by obtain ⟨rfl, rfl | rfl⟩ := h <;> rfl)]
    constructor <;> omega
  · rw [key (by rw [h.1, h.2]; rfl)]
    constructor <;> omega

include hadj hedges in
lemma mem_iff (a b : ℕ) : s(a, b) ∈ edges ↔ (up a b ∧ Hup a b) ∨ (up b a ∧ Hup b a) := by
  rw [← E_eq_one]
  constructor
  · intro h
    rcases E_adj hadj hedges h with h' | h'
    · exact Or.inl ⟨h', (E_up hadj hedges h').1 h⟩
    · rw [E_comm] at h
      exact Or.inr ⟨h', (E_up hadj hedges h').1 h⟩
  · rintro (h | h)
    · exact (E_up hadj hedges h.1).2 h.2
    · rw [E_comm]
      exact (E_up hadj hedges h.1).2 h.2

end Uniq

lemma unique : ∃! edges : Set (Sym2 ℕ), IsSpanningDoubleRay G edges := by
  refine ⟨_, ⟨ray, ray_adj, rfl⟩, ?_⟩
  rintro edges ⟨v, hadj, hedges⟩
  ext e
  induction e using Sym2.ind with
  | _ a b => rw [mem_iff hadj hedges, mem_iff ray_adj rfl]

end OMA.UHG

theorem OMA.solution :
    type_of% @OMA.S_opg_infinite_uniquely_hamiltonian_graphs.main :=
  ⟨3, OMA.UHG.G, by norm_num, OMA.UHG.connected, OMA.UHG.regular, OMA.UHG.oneEnd,
    OMA.UHG.unique⟩
