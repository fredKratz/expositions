import OMAStatements.S_oeis_a339991

namespace A339991.EllipticCertificate

open WeierstrassCurve WeierstrassCurve.Affine

def curve {R : Type*} [CommRing R] (a b : R) : Affine R := ⟨0, 0, 0, a, b⟩

private theorem short_equation {F : Type*} [Field F] {a b x y : F}
    (h : (curve a b).Nonsingular x y) : y ^ 2 = x ^ 3 + a * x + b := by
  have he := ((curve a b).nonsingular_iff x y).mp h
  simpa [equation_iff, curve] using he.1

theorem points_bound {F : Type*} [Field F] [Finite F] (a b : F) :
    Finite (curve a b).Point ∧ Nat.card (curve a b).Point ≤ 2 * Nat.card F + 1 := by
  classical
  let W := curve a b
  let root (x : F) := if h : ∃ y, W.Nonsingular x y then h.choose else 0
  let encode : W.Point → Option (F × Bool)
    | .zero => none
    | .some x y _ => some (x, decide (y = root x))
  have hinj : Function.Injective encode := by
    intro p q he
    cases p with
    | zero => cases q <;> simp [encode] at he ⊢
    | some x y hy =>
      cases q with
      | zero => simp [encode] at he
      | some u v hv =>
        have he' : (x, decide (y = root x)) = (u, decide (v = root u)) := Option.some.inj he
        obtain ⟨rfl, hf⟩ := Prod.mk.inj he'
        have hIff : (y = root x) ↔ (v = root x) := by simpa using hf
        have hroot : W.Nonsingular x (root x) := by
          have hex : ∃ t, W.Nonsingular x t := ⟨y, hy⟩
          simpa only [root, dif_pos hex] using hex.choose_spec
        have hsY := (short_equation hy).trans (short_equation hroot).symm
        have hsV := (short_equation hv).trans (short_equation hroot).symm
        have hyv : y = v := by
          by_cases h : y = root x
          · exact h.trans (hIff.mp h).symm
          have hnV := mt hIff.mpr h
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsY with hY | hY
          · exact (h hY).elim
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsV with hV | hV
          · exact (hnV hV).elim
          exact hY.trans hV.symm
        subst v
        rfl
  have hcard := Nat.card_le_card_of_injective encode hinj
  letI : Fintype F := Fintype.ofFinite F
  have hoption : Nat.card (Option (F × Bool)) = 2 * Nat.card F + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
      Nat.card_eq_fintype_card, Nat.mul_comm]
  rw [hoption] at hcard
  exact ⟨Finite.of_injective encode hinj, hcard⟩

end A339991.EllipticCertificate

namespace A339991.JacobianCertificate

open WeierstrassCurve WeierstrassCurve.Jacobian
open WeierstrassCurve.Jacobian.Point (toAffine_zero toAffine_add toAffine_some toAffine_neg toAffine_of_equiv)
open A339991.EllipticCertificate (curve points_bound)

abbrev XYZ (R : Type*) := Fin 3 → R

/-- The product records each denominator whose nonzero image is needed to use a secant. -/
noncomputable def mulLoop {n : ℕ} (W : Jacobian (ZMod n)) (P : XYZ (ZMod n)) :
    ℕ → ℕ → XYZ (ZMod n) × ZMod n
  | 0, k => (![1, 1, 0], if k = 0 then 1 else 0)
  | f + 1, k =>
    if k = 0 then (![1, 1, 0], 1)
    else if k = 1 then (P, 1)
    else
      let (half, guard) := mulLoop W P f (k / 2)
      let twice := W.dblXYZ half
      if k % 2 = 0 then (twice, guard)
      else (W.addXYZ twice P, guard * addZ twice P)

theorem mul_sound {n : ℕ} {F : Type*} [Field F] [DecidableEq F]
    (φ : ZMod n →+* F) (W : Jacobian (ZMod n)) (P : XYZ (ZMod n))
    (hP : (W.map φ).Nonsingular (φ ∘ P)) :
    ∀ f k, φ (mulLoop W P f k).2 ≠ 0 →
      let Q := φ ∘ (mulLoop W P f k).1
      (W.map φ).Nonsingular Q ∧ Point.toAffine (W.map φ) Q = k • Point.toAffine (W.map φ) (φ ∘ P) := by
  intro f
  induction f with
  | zero =>
    intro k h
    by_cases hk : k = 0
    · subst k
      simp [mulLoop, comp_fin3, toAffine_zero, nonsingular_zero]
    · simp [mulLoop, hk] at h
  | succ f ih =>
    intro k hg
    by_cases h0 : k = 0
    · subst k
      simp [mulLoop, comp_fin3, toAffine_zero, nonsingular_zero]
    by_cases h1 : k = 1
    · subst k
      simpa [mulLoop] using hP
    let R := mulLoop W P f (k / 2)
    let V := W.dblXYZ R.1
    let C := W.map φ
    have hsum : k % 2 + k / 2 + k / 2 = k := by
      have := Nat.mod_add_div k 2
      omega
    have hrem := Nat.mod_lt k (by decide : 0 < 2)
    have hmap : φ ∘ V = C.add (φ ∘ R.1) (φ ∘ R.1) := by
      rw [add_self, map_dblXYZ]
    by_cases hpar : k % 2 = 0
    · have hGR : φ R.2 ≠ 0 := by simpa [R, mulLoop, h0, h1, hpar] using hg
      obtain ⟨hN, hN'⟩ := ih (k / 2) hGR
      have hN : C.Nonsingular (φ ∘ R.1) := hN
      have hN' : Point.toAffine C (φ ∘ R.1) = (k / 2) • Point.toAffine C (φ ∘ P) := hN'
      change C.Nonsingular (φ ∘ (mulLoop W P (f + 1) k).1) ∧ _
      simp only [mulLoop, if_neg h0, if_neg h1, if_pos hpar]
      change C.Nonsingular (φ ∘ V) ∧ Point.toAffine C (φ ∘ V) = _
      rw [hmap, toAffine_add hN hN, hN', ← add_nsmul, show k / 2 + k / 2 = k by omega]
      exact ⟨nonsingular_add hN hN, rfl⟩
    · have hG : φ R.2 * φ (addZ V P) ≠ 0 := by
        simpa [R, V, mulLoop, h0, h1, hpar] using hg
      obtain ⟨hGR, hGV⟩ := mul_ne_zero_iff.mp hG
      obtain ⟨hN, hN'⟩ := ih (k / 2) hGR
      have hN : C.Nonsingular (φ ∘ R.1) := hN
      have hN' : Point.toAffine C (φ ∘ R.1) = (k / 2) • Point.toAffine C (φ ∘ P) := hN'
      have hNV : C.Nonsingular (φ ∘ V) := hmap ▸ nonsingular_add hN hN
      have hneq : ¬ (φ ∘ V) ≈ (φ ∘ P) := by
        intro he
        apply hGV
        rw [← map_addZ]
        exact addZ_of_X_eq (X_eq_of_equiv he)
      have hom : φ ∘ W.addXYZ V P = C.add (φ ∘ V) (φ ∘ P) := by
        rw [add_of_not_equiv hneq, map_addXYZ]
      change C.Nonsingular (φ ∘ (mulLoop W P (f + 1) k).1) ∧ _
      simp only [mulLoop, if_neg h0, if_neg h1, if_neg hpar]
      change C.Nonsingular (φ ∘ W.addXYZ V P) ∧ Point.toAffine C (φ ∘ W.addXYZ V P) = _
      constructor
      · rw [hom]
        exact nonsingular_add hNV hP
      · rw [hom, toAffine_add hNV hP, hmap, toAffine_add hN hN, hN', ← add_nsmul]
        have hs := add_nsmul (Point.toAffine C (φ ∘ P)) (k / 2 + k / 2) 1
        rw [show k / 2 + k / 2 + 1 = k by omega, one_nsmul] at hs
        exact hs.symm

def certCurve (n a x y : ℕ) : Jacobian (ZMod n) :=
  (curve (a : ZMod n) ((y : ZMod n) ^ 2 - (x : ZMod n) ^ 3 - (a : ZMod n) * x)).toJacobian

def base (n x y : ℕ) : XYZ (ZMod n) := ![x, y, 1]

noncomputable def valid (n q a x y : ℕ) : Prop :=
  let W := certCurve n a x y
  let P := base n x y
  let (R, guard) := mulLoop W P (q - 1).size (q - 1)
  1 < n ∧ 4 * n < (q - 1) ^ 2 ∧ (W.Δ * guard * R 2).val.Coprime n ∧
    R 0 = (x : ZMod n) * (R 2) ^ 2 ∧ R 1 = -(y : ZMod n) * (R 2) ^ 3

noncomputable instance (n q a x y : ℕ) : Decidable (valid n q a x y) := by
  unfold valid
  dsimp only
  infer_instance

theorem prime_of_valid {n q a x y : ℕ} (hq : q.Prime) (h : valid n q a x y) : n.Prime := by
  obtain ⟨hn, hsize, hunits, hX, hY⟩ := h
  by_contra hnprime
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  let _ : Fact p.Prime := ⟨hp⟩
  have hpbound : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega : 0 < n) hnprime
  let φ : ZMod n →+* ZMod p := ZMod.castHom (Nat.minFac_dvd n) _
  let W := certCurve n a x y
  let P := base n x y
  let C := W.map φ
  let R := mulLoop W P (q - 1).size (q - 1)
  let Q := φ ∘ R.1
  have hu : (W.Δ * R.2 * R.1 2) * (W.Δ * R.2 * R.1 2)⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd, show (W.Δ * R.2 * R.1 2).val.gcd n = 1 from hunits, Nat.cast_one]
  have hu' : C.Δ * φ R.2 * Q 2 ≠ 0 := by
    have hm : (C.Δ * φ R.2 * Q 2) * φ (W.Δ * R.2 * R.1 2)⁻¹ = 1 := by
      simpa only [C, Q, map_Δ, map_mul, map_one, Function.comp_apply] using congrArg φ hu
    exact left_ne_zero_of_mul_eq_one hm
  obtain ⟨hΔg, hZ⟩ := mul_ne_zero_iff.mp hu'
  obtain ⟨hΔ, hg⟩ := mul_ne_zero_iff.mp hΔg
  let b := φ ((y : ZMod n) ^ 2 - (x : ZMod n) ^ 3 - (a : ZMod n) * x)
  have hc : C.toAffine = curve (φ (a : ZMod n)) b := by
    simp [C, W, certCurve, curve, b, WeierstrassCurve.map]
  have hCΔ : C.toAffine.Δ ≠ 0 := hΔ
  have hE : C.toAffine.Equation (φ (x : ZMod n)) (φ (y : ZMod n)) := by
    simp [hc, b, Affine.equation_iff, curve]
  have hAff : C.toAffine.Nonsingular (φ (x : ZMod n)) (φ (y : ZMod n)) :=
    (C.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hCΔ).mp hE
  have hBase : φ ∘ P = ![φ (x : ZMod n), φ (y : ZMod n), 1] := by simp [P, base, comp_fin3]
  have hP : C.Nonsingular (φ ∘ P) := by
    rw [hBase, nonsingular_some]
    exact hAff
  obtain ⟨hQ, hmul⟩ := mul_sound φ W P hP (q - 1).size (q - 1) hg
  let A := Point.toAffine C (φ ∘ P)
  have hA : A = .some _ _ hAff := by
    unfold A
    have hP' : C.Nonsingular ![φ (x : ZMod n), φ (y : ZMod n), 1] := hBase ▸ hP
    rw [hBase, toAffine_some hP']
  have hA0 : A ≠ 0 := hA ▸ Affine.Point.some_ne_zero hAff
  have hNeg : C.neg (φ ∘ P) = ![φ (x : ZMod n), -(φ (y : ZMod n)), 1] := by
    rw [hBase]
    ext i
    fin_cases i <;> simp [neg, negY, C, W, certCurve, curve, WeierstrassCurve.map, fin3_def_ext]
  have hEq : Q ≈ C.neg (φ ∘ P) := by
    rw [hNeg]
    apply equiv_of_X_eq_of_Y_eq hZ one_ne_zero
    · have hh := congrArg φ hX
      simpa [Q, fin3_def_ext] using hh
    · have hh := congrArg φ hY
      simpa [Q, fin3_def_ext] using hh
  have hQneg : Point.toAffine C Q = -A := (toAffine_of_equiv hEq).trans (toAffine_neg hP)
  have hkill : q • A = 0 := by
    have hq1 : q - 1 + 1 = q := by have := hq.two_le; omega
    have hs := add_nsmul A (q - 1) 1
    rw [hq1, one_nsmul, ← hmul, hQneg, neg_add_cancel] at hs
    exact hs
  have hord : addOrderOf A = q := by
    rcases (Nat.dvd_prime hq).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill) with he | he
    · have hzero := addOrderOf_nsmul_eq_zero A
      rw [he, one_nsmul] at hzero
      exact (hA0 hzero).elim
    · exact he
  have hcap : Finite C.toAffine.Point ∧ Nat.card C.toAffine.Point ≤ 2 * p + 1 := by
    rw [hc]
    simpa only [Nat.card_zmod] using points_bound (φ (a : ZMod n)) b
  let _ : Finite C.toAffine.Point := hcap.1
  have hdvd : q ∣ Nat.card C.toAffine.Point := by rw [← hord]; exact addOrderOf_dvd_natCard _
  have hpos : 0 < Nat.card C.toAffine.Point := Nat.card_pos
  have horder := Nat.le_of_dvd hpos hdvd
  have hqbound : q - 1 ≤ 2 * p := by omega
  nlinarith only [Nat.pow_le_pow_left hqbound 2, hpbound, hsize]

end A339991.JacobianCertificate

namespace A339991.IntegerJacobian

open WeierstrassCurve WeierstrassCurve.Jacobian
open JacobianCertificate (XYZ certCurve base mulLoop)

def residue (n : ℕ) (u : ℤ) : ℕ := (u % n).toNat

theorem residue_lt {n : ℕ} (hn : 0 < n) (u : ℤ) : residue n u < n := by
  have hp : (0 : ℤ) < n := by exact_mod_cast hn
  have h := Int.emod_lt_of_pos u hp
  have he := Int.toNat_of_nonneg (Int.emod_nonneg u hp.ne')
  exact_mod_cast he ▸ h

theorem cast_residue {n : ℕ} (hn : 0 < n) (u : ℤ) : (residue n u : ZMod n) = (u : ZMod n) := by
  have hp : (0 : ℤ) < n := by exact_mod_cast hn
  have he := Int.toNat_of_nonneg (Int.emod_nonneg u hp.ne')
  rw [← Int.cast_natCast, residue, he, ZMod.intCast_mod]

/-- Use bit shifts to share the three coordinates and the secant guard. -/
def pack (n x y z g : ℕ) : ℕ :=
  let k := n.size
  x + ((y + ((z + (g <<< k)) <<< k)) <<< k)

def coords (n w : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let k := n.size
  let mask := 2 ^ k - 1
  let u := w >>> k
  let v := u >>> k
  (w &&& mask, u &&& mask, v &&& mask, v >>> k)

def unpack (n w : ℕ) : XYZ (ZMod n) × ZMod n :=
  (![↑(coords n w).1, ↑(coords n w).2.1, ↑(coords n w).2.2.1], ↑(coords n w).2.2.2)

theorem unpack_coords (n w : ℕ) :
    unpack n w = (![↑(coords n w).1, ↑(coords n w).2.1, ↑(coords n w).2.2.1],
      ↑(coords n w).2.2.2) := rfl

theorem coords_pack {n x y z g : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    coords n (pack n x y z g) = (x, y, z, g) := by
  have hlimit := Nat.lt_size_self n
  have hpos : 0 < 2 ^ n.size := by positivity
  have ds (u : ℕ) (hu : u < n) (v : ℕ) : (u + (v <<< n.size)) >>> n.size = v := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm v,
      Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (hu.trans hlimit), zero_add]
  have ms (u : ℕ) (hu : u < n) (v : ℕ) : (u + (v <<< n.size)) &&& (2 ^ n.size - 1) = u := by
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.mul_comm v,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hu.trans hlimit)]
  simp only [coords, pack, ds _ hx, ds _ hy, ds _ hz, ms _ hx, ms _ hy, ms _ hz]

theorem unpack_pack {n x y z g : ℕ} (hx : x < n) (hy : y < n) (hz : z < n) :
    unpack n (pack n x y z g) = (![↑x, ↑y, ↑z], ↑g) := by
  simp [unpack, coords_pack hx hy hz]

def strict {α : Type} (f : ℕ → α) (u : ℕ) : α :=
  match u with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem strict_eq {α : Type} (f : ℕ → α) (u : ℕ) : strict f u = f u := by
  cases u <;> rfl

open Nat (add sub mul div mod shiftLeft shiftRight land)
def force {α : Type} (f : Nat → α) (x : Nat) : α :=
  Nat.casesOn x (f 0) (fun k => f (Nat.succ k))

def subResidue (n a b : Nat) : Nat :=
  if Nat.ble b a then mod (sub a b) n else
    let r := mod (sub b a) n
    if Nat.beq r 0 then 0 else sub n r


theorem force_eq {α : Type} (f : Nat → α) (x : Nat) : force f x = f x := by
  cases x <;> rfl

theorem subResidue_lt {n : Nat} (hn : 0 < n) (a b : Nat) :
    subResidue n a b < n := by
  unfold subResidue
  split
  · exact Nat.mod_lt _ hn
  · dsimp only
    split
    · exact hn
    · have hlt : (b - a) % n < n := Nat.mod_lt _ hn
      rename_i h
      have hne : (b - a) % n ≠ 0 := by
        intro he
        change ¬ Nat.beq ((b - a) % n) 0 = true at h
        simp [he] at h
      change n - (b - a) % n < n
      omega

theorem cast_subResidue {n : Nat} (hn : 0 < n) (a b : Nat) :
    (subResidue n a b : ZMod n) = (a : ZMod n) - (b : ZMod n) := by
  unfold subResidue
  split
  · rename_i h
    have hab : b ≤ a := by simpa using h
    change (((a - b) % n : ℕ) : ZMod n) = _
    rw [ZMod.natCast_mod, Nat.cast_sub hab]
  · rename_i h
    have hba : a ≤ b := by
      have : ¬ b ≤ a := by simpa using h
      omega
    let r := (b - a) % n
    have hr : (r : ZMod n) = (b : ZMod n) - (a : ZMod n) := by
      change (((b - a) % n : ℕ) : ZMod n) = _
      rw [ZMod.natCast_mod, Nat.cast_sub hba]
    have hlt : r ≤ n := (Nat.mod_lt _ hn).le
    change ((if Nat.beq r 0 then 0 else n - r : ℕ) : ZMod n) = _
    split
    · rename_i he
      have hz : r = 0 := by simpa using he
      have h : (0 : ZMod n) = (b : ZMod n) - (a : ZMod n) := by simpa [hz] using hr
      have hab := sub_eq_zero.mp h.symm
      simp [hab]
    · rw [Nat.cast_sub hlt, ZMod.natCast_self, zero_sub, hr, neg_sub]

def dbl (n a x y z : Nat) : Nat × Nat × Nat :=
  force (fun zz =>
    force (fun u =>
      let v := mul 2 y
      force (fun vv =>
        force (fun w =>
          force (fun uu =>
            let r := subResidue n uu (mul 2 w)
            (r, subResidue n (mul u (subResidue n w r)) (mul y (mul v vv)),
             mod (mul z v) n))
            (mod (mul u u) n))
          (mod (mul x vv) n))
        (mod (mul v v) n))
      (mod (add (mul 3 (mul x x)) (mul a (mul zz zz))) n))
    (mod (mul z z) n)

def secant (n a b x y x₀ y₀ z : Nat) : Nat × Nat × Nat :=
  force (fun zz =>
    force (fun t =>
      force (fun c =>
        force (fun xx =>
          force (fun yz =>
            let rPos := add (mul (mul x x₀) (add x t)) (mul c zz)
            let rNeg := mul (mul 2 yz) y₀
            let sPos := add (mul (mul (mul yz t) x₀) x₀)
              (mul y₀ (add (add (mul (mul 3 xx) t) (mul (mul 2 y) y)) (mul (mul c zz) zz)))
            let sNeg := add (mul yz (add (add (mul (mul 2 (add (mul y₀ y₀) b)) zz)
              (mul (mul (mul 3 x) x₀) x₀)) (mul a (add t x)))) (mul (mul y₀ xx) x)
            (subResidue n rPos rNeg, subResidue n sPos sNeg, subResidue n x t))
            (mod (mul y z) n))
          (mod (mul x x) n))
        (mod (add (mul a x) (mul (add (mul a x₀) (mul 2 b)) zz)) n))
      (mod (mul x₀ zz) n))
    (mod (mul z z) n)

theorem dbl_lt {n : ℕ} (hn : 0 < n) (a x y z : ℕ) :
    (dbl n a x y z).1 < n ∧ (dbl n a x y z).2.1 < n ∧ (dbl n a x y z).2.2 < n := by
  simp only [dbl, force_eq]
  exact ⟨subResidue_lt hn _ _, subResidue_lt hn _ _, Nat.mod_lt _ hn⟩

theorem secant_lt {n : ℕ} (hn : 0 < n) (a b x y x₀ y₀ z : ℕ) :
    (secant n a b x y x₀ y₀ z).1 < n ∧ (secant n a b x y x₀ y₀ z).2.1 < n ∧
      (secant n a b x y x₀ y₀ z).2.2 < n := by
  simp only [secant, force_eq]
  exact ⟨subResidue_lt hn _ _, subResidue_lt hn _ _, subResidue_lt hn _ _⟩

private theorem cast_mod_raw (a n : Nat) : (Nat.mod a n : ZMod n) = (a : ZMod n) :=
  ZMod.natCast_mod a n

private theorem cast_mul_raw (a b n : Nat) : (Nat.mul a b : ZMod n) = (a : ZMod n) * b :=
  Nat.cast_mul a b

private theorem cast_add_raw (a b n : Nat) : (Nat.add a b : ZMod n) = (a : ZMod n) + b :=
  Nat.cast_add a b

theorem cast_dbl {n : ℕ} (hn : 0 < n) (a b x y z : ℕ) :
    let d := dbl n a x y z
    ![(d.1 : ZMod n), ↑d.2.1, ↑d.2.2] =
      (EllipticCertificate.curve (a : ZMod n) (b : ZMod n)).toJacobian.dblXYZ ![↑x, ↑y, ↑z] := by
  funext i
  fin_cases i <;>
    simp [dbl, force_eq, cast_subResidue hn, cast_mod_raw, cast_mul_raw, cast_add_raw, dblXYZ, dblX, dblY, dblZ, dblU_eq, negDblY, negY_eq,
      EllipticCertificate.curve, Int.cast_natCast, Int.cast_add, Int.cast_sub, Int.cast_mul, Nat.cast_add, Nat.cast_mul] <;> ring

theorem cast_secant {n : ℕ} (hn : 0 < n) (a b x y x₀ y₀ z : ℕ) :
    let d := secant n a b x y x₀ y₀ z
    ![(d.1 : ZMod n), ↑d.2.1, ↑d.2.2] =
      (EllipticCertificate.curve (a : ZMod n) (b : ZMod n)).toJacobian.addXYZ
        ![↑x, ↑y, ↑z] (base n x₀ y₀) := by
  funext i
  fin_cases i <;>
    simp [secant, force_eq, cast_subResidue hn, cast_mod_raw, cast_mul_raw, cast_add_raw, addXYZ, addX, addY, addZ, negAddY, negY_eq,
      EllipticCertificate.curve, base, Int.cast_natCast, Int.cast_sub, Nat.cast_add, Nat.cast_mul] <;> ring

def doubleOrAdd (n a b x₀ y₀ w : ℕ) (bit : Bool) : ℕ :=
  let (x, y, z, g) := coords n w
  force (fun x => force (fun y => force (fun z =>
    let (u, v, t) := dbl n a x y z
    if bit then
      force (fun u => force (fun v => force (fun t =>
        let (r, s, o) := secant n a b u v x₀ y₀ t
        pack n r s o (Nat.mod (Nat.mul g o) n)) t) v) u
    else pack n u v t g) z) y) x

theorem unpack_doubleOrAdd {n : ℕ} (hn : 0 < n) (a b x₀ y₀ w : ℕ) (bit : Bool) :
    let R := unpack n w
    let W := (EllipticCertificate.curve (a : ZMod n) (b : ZMod n)).toJacobian
    let P := base n x₀ y₀
    let V := W.dblXYZ R.1
    unpack n (doubleOrAdd n a b x₀ y₀ w bit) =
      if bit then (W.addXYZ V P, R.2 * addZ V P) else (V, R.2) := by
  dsimp only
  rw [unpack_coords n w]
  simp only [doubleOrAdd, force_eq]
  generalize coords n w = C
  obtain ⟨x, y, z, g⟩ := C
  have hd := cast_dbl hn a b x y z
  have hdlt := dbl_lt hn a x y z
  dsimp only at *
  generalize dbl n a x y z = D at hd hdlt ⊢
  obtain ⟨u, v, t⟩ := D
  dsimp only at *
  rw [← hd]
  cases bit
  · simp only [Bool.false_eq_true, if_false]
    exact unpack_pack hdlt.1 hdlt.2.1 hdlt.2.2
  · simp only [if_true]
    have hs := cast_secant hn a b u v x₀ y₀ t
    have hslt := secant_lt hn a b u v x₀ y₀ t
    generalize secant n a b u v x₀ y₀ t = S at hs hslt ⊢
    obtain ⟨u', v', t'⟩ := S
    dsimp only at *
    rw [unpack_pack hslt.1 hslt.2.1 hslt.2.2, hs, cast_mod_raw, cast_mul_raw]
    have he := congrFun hs (2 : Fin 3)
    simp only [Matrix.cons_val_two, addXYZ_Z] at he
    change (↑t' : ZMod n) = _ at he
    rw [he]

def coeffB (n a x y : ℕ) : ℕ := residue n ((y : ℤ) ^ 2 - (x : ℤ) ^ 3 - a * x)

def mulInteger (n a b x y : ℕ) : ℕ → ℕ → ℕ
  | 0, k => pack n 1 1 0 (if k = 0 then 1 else 0)
  | f + 1, k =>
    if k = 0 then pack n 1 1 0 1
    else if k = 1 then pack n (x % n) (y % n) 1 1
    else strict (fun w => doubleOrAdd n a b x y w (k % 2 != 0))
      (strict (mulInteger n a b x y f) (k / 2))

theorem unpack_mulInteger {n : ℕ} (hn : 1 < n) (a b x y f k : ℕ) :
    unpack n (mulInteger n a b x y f k) =
      mulLoop (EllipticCertificate.curve (a : ZMod n) (b : ZMod n)).toJacobian (base n x y) f k := by
  have hp : 0 < n := by omega
  have pack_zero (g : ℕ) :
      unpack n (pack n 1 1 0 g) = (![1, 1, 0], ↑g) := by
    simpa using unpack_pack hn hn hp (g := g)
  induction f generalizing k with
  | zero =>
    by_cases h : k = 0 <;> simp [mulInteger, mulLoop, pack_zero, h]
  | succ f ih =>
    by_cases h0 : k = 0
    · simp [mulInteger, mulLoop, h0, pack_zero]
    by_cases h1 : k = 1
    · simp [mulInteger, mulLoop, h1, base, unpack_pack (Nat.mod_lt x hp) (Nat.mod_lt y hp) hn,
        ZMod.natCast_mod]
    by_cases h : k % 2 = 0 <;>
      simp [mulInteger, strict_eq, mulLoop, h0, h1, unpack_doubleOrAdd hp, ih, h]


def put (l x y z g : Nat) : Nat :=
  add x (shiftLeft (add y (shiftLeft (add z (shiftLeft g l)) l)) l)

def fastStep (n a b x₀ y₀ l mask w : Nat) (bit : Bool) : Nat :=
  let wy := shiftRight w l
  let wz := shiftRight wy l
  force (fun x => force (fun y => force (fun z =>
    let (u,v,t) := dbl n a x y z
    let g := shiftRight wz l
    if bit then
      force (fun u => force (fun v => force (fun t =>
        let (r,s,o) := secant n a b u v x₀ y₀ t
        put l r s o (mod (mul g o) n)) t) v) u
    else put l u v t g)
    (land wz mask)) (land wy mask)) (land w mask)


private theorem fastStep_eq (n a b x y w : ℕ) (bit : Bool) :
    fastStep n a b x y n.size (2 ^ n.size - 1) w bit = doubleOrAdd n a b x y w bit := by
  simp only [fastStep, doubleOrAdd, coords, pack, put, force_eq]
  rfl

def finishRaw (n a b x y l mask k : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun w => w) fun i go w =>
    force go (fastStep n a b x y l mask w (k.testBit i))

def finish (n a b x y k : ℕ) : ℕ → ℕ → ℕ :=
  force (fun l => force (fun mask => finishRaw n a b x y l mask k)
    (Nat.sub (Nat.pow 2 l) 1)) n.size

private theorem finish_step (n a b x y k f w : ℕ) :
    finish n a b x y k (f + 1) w =
      finish n a b x y k f (doubleOrAdd n a b x y w (k.testBit f)) := by
  simp only [finish, force_eq]
  change force _ (fastStep n a b x y n.size (2 ^ n.size - 1) w (k.testBit f)) = _
  rw [force_eq, fastStep_eq]
  rfl

private theorem finish_succ (n a b x y k f w : ℕ) :
    finish n a b x y k (f + 1) w =
      doubleOrAdd n a b x y (finish n a b x y (k / 2) f w) (k.testBit 0) := by
  induction f generalizing w with
  | zero => simp [finish, finishRaw, force_eq, fastStep_eq]
  | succ f ih =>
    rw [finish_step, ih, ← Nat.testBit_div_two, ← finish_step]

private theorem mulInteger_finish (n a b x y f k : ℕ)
    (lo : 2 ^ f ≤ k) (hi : k < 2 ^ (f + 1)) :
    mulInteger n a b x y (f + 1) k =
      finish n a b x y k f (pack n (x % n) (y % n) 1 1) := by
  induction f generalizing k with
  | zero =>
    have hk : k = 1 := by norm_num at lo hi; omega
    subst k
    simp [mulInteger, finish, finishRaw, force_eq]
  | succ f ih =>
    have hlo : 2 ^ f ≤ k / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [pow_succ] using lo)
    have hhi : k / 2 < 2 ^ (f + 1) := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hi)
    have hpos : 0 < 2 ^ f := by positivity
    have hk : 1 < k := by rw [pow_succ] at lo; omega
    have hk₀ : k ≠ 0 := by omega
    have hk₁ : k ≠ 1 := by omega
    rw [mulInteger]
    simp only [hk₀, hk₁, if_false, strict_eq]
    rw [finish_succ, ih _ hlo hhi, Nat.testBit_zero]
    have hrem := Nat.mod_lt k (by decide : 0 < 2)
    by_cases h : k % 2 = 0
    · simp [h]
    · have h' : k % 2 = 1 := by omega
      simp [h']

def evaluate (n a b x y k : ℕ) : ℕ :=
  finish n a b x y k (k.size - 1) (pack n (x % n) (y % n) 1 1)

theorem evaluate_eq (n a b x y k : ℕ) (hk : 0 < k) :
    evaluate n a b x y k = mulInteger n a b x y k.size k := by
  have hpos := Nat.size_pos.mpr hk
  have hf : k.size - 1 + 1 = k.size := by omega
  have hlo : 2 ^ (k.size - 1) ≤ k := Nat.lt_size.mp (by omega)
  have hhi : k < 2 ^ (k.size - 1 + 1) := by rw [hf]; exact Nat.lt_size_self _
  have h := mulInteger_finish n a b x y (k.size - 1) k hlo hhi
  simpa only [evaluate, hf] using h.symm

def discriminant (n a b : ℕ) := residue n (-16 * (4 * (a : ℤ) ^ 3 + 27 * (b : ℤ) ^ 2))

theorem discriminant_cast {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    (discriminant n a b : ZMod n) = (EllipticCertificate.curve (a : ZMod n) (b : ZMod n)).Δ := by
  simp [discriminant, cast_residue hn, EllipticCertificate.curve, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

def finalCheck (n q a x y w : ℕ) : Prop :=
  let b := coeffB n a x y
  let ⟨rx, ry, rz, g⟩ := coords n w
  1 < n ∧ 4 * n < (q - 1) ^ 2 ∧ ((discriminant n a b * g * rz) % n).Coprime n ∧
    rx = (x * rz ^ 2) % n ∧ ry = residue n (-(y : ℤ) * (rz : ℤ) ^ 3)

instance (n q a x y w : ℕ) : Decidable (finalCheck n q a x y w) := by
  unfold finalCheck
  dsimp only
  infer_instance

def check (n q a x y : ℕ) : Bool :=
  strict (fun b =>
    strict (fun w => decide (finalCheck n q a x y w))
      (evaluate n a b x y (q - 1))) (coeffB n a x y)

def valid (n q a x y : ℕ) : Prop := check n q a x y = true

instance (n q a x y : ℕ) : Decidable (valid n q a x y) :=
  inferInstanceAs (Decidable (check n q a x y = true))

theorem prime_of_valid {n q a x y : ℕ} (hq : q.Prime) (h : valid n q a x y) : n.Prime := by
  have hcheck : finalCheck n q a x y (mulInteger n a (coeffB n a x y) x y (q - 1).size (q-1)) := by
    unfold valid check at h
    have hqpos : 0 < q - 1 := by have := hq.two_le; omega
    simpa only [strict_eq, decide_eq_true_eq, evaluate_eq _ _ _ _ _ _ hqpos] using h
  obtain ⟨hn, hsize, hg, hx, hy⟩ := hcheck
  have hp : 0 < n := by omega
  let _ : NeZero n := ⟨hp.ne'⟩
  let b := coeffB n a x y
  let w := mulInteger n a b x y (q - 1).size (q - 1)
  let W := (EllipticCertificate.curve (a : ZMod n) (b : ZMod n)).toJacobian
  have hb : (b : ZMod n) = (y : ZMod n) ^ 2 - (x : ZMod n) ^ 3 - (a : ZMod n) * x := by
    simp [b, coeffB, cast_residue hp]
  have hW : W = certCurve n a x y := by simp [W, certCurve, hb]
  have hw : mulLoop (certCurve n a x y) (base n x y) (q - 1).size (q - 1) = unpack n w := by
    rw [← hW, unpack_mulInteger hn]
  apply JacobianCertificate.prime_of_valid (a := a) (x := x) (y := y) hq
  unfold JacobianCertificate.valid
  dsimp only
  rw [hw, unpack_coords, ← hW]
  dsimp only
  change ((discriminant n a b * (coords n w).2.2.2 * (coords n w).2.2.1) % n).Coprime n at hg
  change (coords n w).1 = (x * (coords n w).2.2.1 ^ 2) % n at hx
  change (coords n w).2.1 = residue n (-(y : ℤ) * ((coords n w).2.2.1 : ℤ) ^ 3) at hy
  generalize coords n w = C at hg hx hy ⊢
  obtain ⟨rx, ry, rz, g⟩ := C
  dsimp only at *
  refine ⟨hn, hsize, ?_, ?_, ?_⟩
  · have hh : W.Δ * (g : ZMod n) * rz = ((discriminant n a b * g * rz : ℕ) : ZMod n) := by
      rw [Nat.cast_mul, Nat.cast_mul, discriminant_cast hp]
    change (W.Δ * (g : ZMod n) * (rz : ZMod n)).val.Coprime n
    rwa [hh, ZMod.val_natCast]
  · have hh := congrArg (fun u : ℕ => (u : ZMod n)) hx
    simpa [ZMod.natCast_mod] using hh
  · have hh := congrArg (fun u : ℕ => (u : ZMod n)) hy
    simpa [cast_residue hp] using hh

theorem certify {n q : ℕ} (a u : ℕ) (hq : q.Prime) (h : valid n q a u u) : n.Prime :=
  prime_of_valid hq h

end A339991.IntegerJacobian

namespace A339991.PrefixCertificate

def powRadix (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, k =>
    Nat.mod (Nat.mul (Nat.pow (powRadix n a f (Nat.div k 2)) 2)
      (Nat.pow a (Nat.mod k 2))) n

private theorem powRadix_eq (n a f k : ℕ) (h : k < 2 ^ f) :
    (powRadix n a f k : ZMod n) = (a : ZMod n) ^ k := by
  induction f generalizing k with
  | zero =>
    have : k = 0 := by simpa using h
    simp [powRadix, this]
  | succ f ih =>
    have hdiv : k / 2 < 2 ^ f := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    rw [powRadix]
    change (((powRadix n a f (k / 2) ^ 2 * a ^ (k % 2)) % n : ℕ) : ZMod n) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hdiv, ← pow_mul,
      Nat.cast_pow, ← pow_add]
    congr 1
    have he := Nat.mod_add_div k 2
    change (k / 2) * 2 + k % 2 = k
    omega

def powFast (n a k : ℕ) : ZMod n := powRadix n a (k.size) k

theorem powFast_eq (n a k : ℕ) : powFast n a k = (a : ZMod n) ^ k := by
  exact powRadix_eq _ _ _ _ (Nat.lt_size_self k)

def witness (m : ℕ) (c : ℕ × ℕ) : Bool :=
  match c with
  | (0, _) => decide (m % 2 = 0)
  | (1, d) => decide (1 < d ∧ d < m ∧ m % d = 0)
  | (2, a) => decide (a % m ≠ 0 ∧ powFast m a (m - 1) ≠ 1)
  | _ => false

theorem witness_sound {m : ℕ} {c : ℕ × ℕ} (h : witness m c = true) : ¬ (m.Prime ∧ Odd m) := by
  rintro ⟨hp, ho⟩
  obtain ⟨i, a⟩ := c
  rcases i with _ | _ | _ | i
  · have hm : m % 2 = 0 := of_decide_eq_true h
    have hh := Nat.odd_iff.mp ho
    omega
  · obtain ⟨ha, ham, hd⟩ : 1 < a ∧ a < m ∧ m % a = 0 := of_decide_eq_true h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with he | he <;> omega
  · obtain ⟨h0, hw⟩ : a % m ≠ 0 ∧ powFast m a (m-1) ≠ 1 := of_decide_eq_true h
    let _ : Fact m.Prime := ⟨hp⟩
    have ha : (a : ZMod m) ≠ 0 := fun hzero => h0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff a m).mp hzero))
    exact hw ((powFast_eq _ _ _).trans (ZMod.pow_card_sub_one_eq_one ha))
  · contradiction

def block : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | m, c :: cs => witness m c && block (m / 2) cs

theorem block_sound {m : ℕ} {cs : List (ℕ × ℕ)} (h : block m cs = true) :
    ∀ j < cs.length, ¬ ((m / 2 ^ j).Prime ∧ Odd (m / 2 ^ j)) := by
  induction cs generalizing m with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hc, ht⟩ := Bool.and_eq_true_iff.mp h
    intro j hj
    cases j with
    | zero => simpa using witness_sound hc
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih ht j (by simpa using hj)

def decode (w : ℕ) : ℕ × ℕ :=
  if w = 0 then (0, 0) else (1 + w % 2, w / 2)

theorem compact_block {m : ℕ} {ws : List ℕ} (h : block m (ws.map decode) = true) :
    ∀ j < ws.length, ¬ ((m / 2 ^ j).Prime ∧ Odd (m / 2 ^ j)) := by
  have h' := block_sound h
  rwa [List.length_map] at h'

theorem extend_skip (m start count : ℕ)
    (hprev : ∀ j < start, ¬ ((m / 2 ^ j).Prime ∧ Odd (m / 2 ^ j)))
    (hblock : ∀ j < count, ¬ (((m / 2 ^ start) / 2 ^ j).Prime ∧ Odd ((m / 2 ^ start) / 2 ^ j))) :
    ∀ j < start + count, ¬ ((m / 2 ^ j).Prime ∧ Odd (m / 2 ^ j)) := by
  intro j hj
  by_cases h : j < start
  · exact hprev j h
  · have he : j = start + (j - start) := by omega
    have ht := hblock (j - start) (by omega)
    rw [Nat.div_div_eq_div_mul, ← pow_add, ← he] at ht
    exact ht

private theorem mem_of_prime_dvd_product {q : ℕ} (hq : q.Prime) :
    ∀ fs : List (ℕ × ℕ), (∀ t ∈ fs, t.1.Prime) → q ∣ (fs.map (fun t => t.1 ^ t.2)).prod →
      ∃ t ∈ fs, q = t.1 := by
  intro fs
  induction fs with
  | nil => simp [hq.not_dvd_one]
  | cons f fs ih =>
    intro hfs hdiv
    rw [List.map_cons, List.prod_cons] at hdiv
    rcases hq.dvd_mul.mp hdiv with hleft | hright
    · have hfac := hfs f (by simp)
      have h := (Nat.prime_dvd_prime_iff_eq hq hfac).mp (hq.dvd_of_dvd_pow hleft)
      exact ⟨f, by simp, h⟩
    · obtain ⟨t, ht, he⟩ := ih (fun t ht => hfs t (by simp [ht])) hright
      exact ⟨t, by simp [ht], he⟩

theorem pratt (n base : ℕ) (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun t => t.1 ^ t.2)).prod = n - 1)
    (hp : ∀ t ∈ fs, t.1.Prime)
    (hpw : powFast n base (n - 1) = 1)
    (hsub : ∀ t ∈ fs, powFast n base ((n-1) / t.1) ≠ 1) : n.Prime := by
  apply lucas_primality n (base : ZMod n) ((powFast_eq _ _ _).symm.trans hpw)
  intro q hq hdiv
  obtain ⟨t, ht, rfl⟩ := mem_of_prime_dvd_product hq fs hp (by simpa only [hprod] using hdiv)
  simpa only [powFast_eq] using hsub t ht

end A339991.PrefixCertificate

namespace A339991.Cycle

theorem prime_2 : Nat.Prime 2 := Nat.prime_two

theorem prime_3 : Nat.Prime 3 := by
  refine PrefixCertificate.pratt 3 2 [(2, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    exact prime_2
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    decide +kernel

theorem prime_5 : Nat.Prime 5 := by
  refine PrefixCertificate.pratt 5 2 [(2, 2)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    exact prime_2
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    subst t
    decide +kernel

theorem prime_7 : Nat.Prime 7 := by
  refine PrefixCertificate.pratt 7 3 [(2, 1), (3, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact prime_2
    · exact prime_3
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    all_goals decide +kernel

theorem prime_11 : Nat.Prime 11 := by
  refine PrefixCertificate.pratt 11 2 [(2, 1), (5, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact prime_2
    · exact prime_5
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    all_goals decide +kernel

theorem prime_2311 : Nat.Prime 2311 := by
  refine PrefixCertificate.pratt 2311 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_11
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_37 : Nat.Prime 37 := by
  refine PrefixCertificate.pratt 37 2 [(2, 2), (3, 2)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact prime_2
    · exact prime_3
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    all_goals decide +kernel

theorem prime_23 : Nat.Prime 23 := by
  refine PrefixCertificate.pratt 23 5 [(2, 1), (11, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact prime_2
    · exact prime_11
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    all_goals decide +kernel

theorem prime_47 : Nat.Prime 47 := by
  refine PrefixCertificate.pratt 47 5 [(2, 1), (23, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact prime_2
    · exact prime_23
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    all_goals decide +kernel

theorem prime_3004993 : Nat.Prime 3004993 := by
  refine PrefixCertificate.pratt 3004993 5 [(2, 6), (3, 3), (37, 1), (47, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_47
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_18000244629217 : Nat.Prime 18000244629217 := by
  refine PrefixCertificate.pratt 18000244629217 5 [(2, 5), (3, 4), (2311, 1), (3004993, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2311
    · exact prime_3004993
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_19 : Nat.Prime 19 := by
  refine PrefixCertificate.pratt 19 2 [(2, 1), (3, 2)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact prime_2
    · exact prime_3
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    all_goals decide +kernel

theorem prime_673 : Nat.Prime 673 := by
  refine PrefixCertificate.pratt 673 5 [(2, 5), (3, 1), (7, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_29 : Nat.Prime 29 := by
  refine PrefixCertificate.pratt 29 2 [(2, 2), (7, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact prime_2
    · exact prime_7
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    all_goals decide +kernel

theorem prime_829 : Nat.Prime 829 := by
  refine PrefixCertificate.pratt 829 2 [(2, 2), (3, 2), (23, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_3029167 : Nat.Prime 3029167 := by
  refine PrefixCertificate.pratt 3029167 5 [(2, 1), (3, 2), (7, 1), (29, 1), (829, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_29
    · exact prime_829
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_73 : Nat.Prime 73 := by
  refine PrefixCertificate.pratt 73 5 [(2, 3), (3, 2)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact prime_2
    · exact prime_3
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    all_goals decide +kernel

theorem prime_11243 : Nat.Prime 11243 := by
  refine PrefixCertificate.pratt 11243 5 [(2, 1), (7, 1), (11, 1), (73, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_73
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_831983 : Nat.Prime 831983 := by
  refine PrefixCertificate.pratt 831983 5 [(2, 1), (37, 1), (11243, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_11243
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_19967593 : Nat.Prime 19967593 := by
  refine PrefixCertificate.pratt 19967593 5 [(2, 3), (3, 1), (831983, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_831983
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    all_goals decide +kernel

theorem prime_18562174012540593529 : Nat.Prime 18562174012540593529 := by
  refine PrefixCertificate.pratt 18562174012540593529 7 [(2, 3), (3, 1), (19, 1), (673, 1), (3029167, 1), (19967593, 1)] (by decide) ?_ (by decide +kernel) ?_
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_673
    · exact prime_3029167
    · exact prime_19967593
  ·
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel

end A339991.Cycle

namespace A339991.Cycle

def p : ℕ := 61027232731356796839202633835082907364474014093387103018839811807107984662630436945621531899396801737730088322955609331351609261374533691777591713802330349419126656650443412866708681442570348170250016932673860095550371709678780618681284711524120183767854419592736736862994992074655521943507775135780385135897609237510072911321245938489840089053138087034836016853641259575243974459286222781141419459439147424399768267574003267820258607361337455252974852588000950257494812876893385598592054409107237479756558835469278388795241156230917586709555165141177167041379050570192117099426392411880972174266414078826462842009020387211328772686159952774619889630608564859822569015719746797114352187175807005167019703841837210574602261597650302641570625339656347059138304697373264082805956671063562773825343672676216834912112697183880452633153977835755600692214552300335571227270117161492340889728366998189767402407

def q : ℕ := 419253213167026268001663992554264183647838403632659344660456672252196453248937915558233220564513991072382753869484090751173711650745506991752233679250620834818645068407099210430625342531568475073547033294379403137828318938942065432503219464415468774570738009346936929972144779577527616962951463086838696211030003505612102221874199296195180614477943920298336397486437363168361537861155942757851226976338018986159976690347741207845742772055510486217397716538823798002171890367098563562555655574410975444495451761677149478526901814687767411776112399603953408727191072892781314906532800052871682068806568123698081274030427559603523379710683448499454792584457466780932974237735261865096023172189649690963489355356706765159021596151944059192936098816213305837145163517884376980673245967422562292110844419862863101877436272757898962748501740347250965704348315416962234309111313431954982341211546566140226707338242972971145887830894652622369671417599343650546982565963700517452812655981163397699477158327233420257483268492485975305858237434350278511775004732982763587134192445899860894429101644519627478394297669381262346173756350598483280264562958485544572376608535515991873208743427

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime00 : Nat.Prime 0x920024f4391b4ce13d0cd18f41e53b6af5cc9ba572e5f7a54e51183d4d53bf := by
  have h0 : Nat.Prime 0x1613124f62291c98c20d := certify 0x0 0x14f9ed2df90cbcb96c29 prime_18000244629217 (by decide +kernel)
  have h1 : Nat.Prime 0x25402ee5f578fa881e3c5 := certify 0x0 0x36f4a75fa0b40c72deb6 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x9500bb97d5dab694ec629 := certify 0x0 0x74681ca06ee4921c3d3ef h1 (by decide +kernel)
  have h3 : Nat.Prime 0x12293ce1d7c40c1d775047d55f5e5cf7 := certify 0x0 0x427a52f37282699ad2ff7e5d5f60ea0 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x450f3c532f86ed7ce9c62521bcaf6a2b04807 := certify 0x0 0x1fac20513de3f921422c398d45cf4671f5fe7 h3 (by decide +kernel)
  have h5 : Nat.Prime 0xcbf50d839a722993e5676e38a556cba395a04595111fb := certify 0x0 0xc842a3e4c33556dc12b19e8804ff31c524aa768600ff6 h4 (by decide +kernel)
  have h6 : Nat.Prime 0xc56810f6d859c7aff201173cb88bccdef98f58434d2e1de9851846b := certify 0x0 0x988f4d4ed58aa27a5149423d1d2b89396d2f7215a77dc0f80077c74 h5 (by decide +kernel)
  exact certify 0x0 0x3e0a61471fb5e913e7b5ef2c554487c1d4d86ee8ef4b96a8dbff773b3ad454 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime01 : Nat.Prime 0x63d804a5f06a2a12a1493e7b7d54f36e17f80173e6a6ad8c0a1315f4f9896cc0774a048093e5f07f750a527b9dbeeda11764260238da75 := by
  have h0 : Nat.Prime 0x13880b6520400971f6316b0fbb8685fa53b51e744d08e3f2a0a4b41c2aaea887f47f6d1 := certify 0x0 0xaa60e30d10c1d9e78aea7247909c8c07d624074c9c0f91e0c400794cfc64ecd6ce29b4 pPrime00 (by decide +kernel)
  have h1 : Nat.Prime 0xa5fce712b76b85482c9452dd341e3eb2c54f8bb9d9497d5244266bb39b068ef46800b3562676f1e7 := certify 0x0 0x93f578f618a044eb7739973ba752eee25fff3d773b494530a52d73f7c7cc84e709faa3eea475d446 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x251f40cace61a9a84f99ca2df0dfd75a45baf1a6000b4d3fe321c33da1f70033117673fca6a276c4d1381 := certify 0x0 0x1aa6dec02b1bd445339d348027b9043047ded82acfdac29e319d8533e151570ca619ba3923bf17ec7ba33 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x1c2bd5a567da7145f0584f4419197e674b86bc3ddf6c914d4093a5fe2da6a40db496d010e257055d5991554c3 := certify 0xc46044c1f299e71904a7dccdb63a72ca8d1ee8ccd17a4bd3ae2dbff79a3bd9022725b3e60b7aa49769bc59ad 0x3da54abb33f1bfef8f5156401909ba4618df91aab5a51bd3a7fe9616346fc9693c8587e6eb532ac9af990376 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x4a244fc6aac163e827fd44425a5a982ae84d6a0b0cd9c54d83d3b2b087a1662b7ff8a6f84c85e73317b2fc611a96c25 := certify 0x47efdf7aea32b365e465d151d995984970121c0d1c9b48e96b8e7ee3ad43998aa55c2de8d8db2488ed8f5cfa3bc7cd5 0x4034f135e779ad3e8d670943a60d4c9e39adf672a386360b632dacd49356c8c9fdd48f1b6a9c9acfa3b12fd096e4b78 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x29b46cdfc00cc832967e766552d2f59822ab8ba6373a7efb894c9abea648063cdf773218c98ce065f762743e391b90843 := certify 0x1eadf192c889c43663dbe419ceab2a758c56fc313cff4d14fa351ff9affb076022a10a1073d5dfd729c9499f93189688e 0x11f0518aff28dcaeab08d1d53dae2dc8f1ad872b6f906ebdcd79fdd9e4099763846412086755c8204ed1a81aad082c182 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x32006e22f3483bda0e4f766ec7a1cecafe407e75f926c3bc76ca78df101c9870b75175ebf2d84270ce52ef05b38ac80e0c83bf9d := certify 0x0 0x14fe25a728a19fc411b8f8a4351df7893dd4eec3c6e0e3b416a0affa6e6f081b995d6c8d4452ae959f77a2663f3c4c17520c03b1 h5 (by decide +kernel)
  exact certify 0x0 0x4c478432efea4e80a27084d72f1c9e42c287dc1c15b856ce44c53f5cbfc8ce60487ff0edcfb5c4414b2b81a3b8fe51d5d8e97aa53aced6 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime02 : Nat.Prime 0x294d5f69d65467c24be23f89e0463f8d8a0cc409c3b4e02121e48b23419a7afd5b8080bd0eae0e6f2d5994b69162836e8b902dce2e0fb4525239a869df8001796a3feba70db96ea752faa2f := by
  have h0 : Nat.Prime 0x5117041157242644225564ab5cc659cd5b904bddb7f7493764dca979de5425145a848cc1cc8b24ab46d3cb838ffc3aa9314af65bfecbead05cc231 := certify 0x1a1d3961ea9f313198a18294808f9e49f2b83b96d9e098edebb575e5ecc168b36bbde60ad387a2f257fcc84e75a23c485497d537fd67df93ff126b 0x366044a4cf2863ef1b44826eb6cff1de9fd68ef5dc2fb411d38ba75f301d10e17a4a8764236e55c4329b54e3cde087b1c1a5cc5df722879b462af4 pPrime01 (by decide +kernel)
  have h1 : Nat.Prime 0x49cfaba0ee6e30a8935233504ad4503270a2f6ed68f5a9f408ea0aafc4e13bd89363ae3332aee253f6e977525def55577dc60c9872ef69a3bc4497d052b := certify 0x4159bad45ec84164e0981cd03308856f0efb887188ad02323ef779d8fb06a86379b9d6f73eb71263437a769150e6dc537a629e0338d8ac0ac308b5eca6d 0x456d7d34c695de0f77bcaa2fb012b0ee0e5ab9428468eb986a2995fdc6cf19ff649bb2066dcc28dc22808c8863154200da44fabfd8898e3cca392360155 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x939f5741dcdc615126a466a095a8a064e145eddad1eb53e811d4155f89c275c40ee00fe30eadb5a498148f762b67d6491a89fef34469afc06096e600e97 := certify 0x65f013ac0dc684fa8e7be4d4545dc8bc28a9c77ee81ba714999927f69c9b2f50cc1cddee8bf356542abcf360552b5d89f9021a3aa99025714ed35c399f3 0x2ad120d0299f84eaaf92e435c81ba7ba69fc4eb6027b1f576e34e246b0dedf81fa1dbea6287c3b738f1c3c9f1654c1da7186aeefbaae5ae848f8b42a04c h1 (by decide +kernel)
  have h3 : Nat.Prime 0x1d5898f493cbbf4885d28676c44039828dd84abc93e2ebfa0e2b4d0fb1feac3274a7e4032b4a9ceba67856bbf632f7332c41a25cfb3b63de653131d8969370d := certify 0x10b8ccfe461ff4971c094b2c1ea4c65678dffb3fc14406e41a9cb60cedee73ab170353ed94474b15beef689f443dd3c1e6eb4cf8e89208ee67f502b057a0855 0xda5268f941840167ec4ddc5cb20a9c2d26516c145d7856f519f49a60b5feb6c1c253f22bd9f8a208462ff48ac1187fd2652fc36a76885e75bb6418b62c30dc h2 (by decide +kernel)
  have h4 : Nat.Prime 0x8a5898b3a270da3808c0c65f0e97361e746ad5f49abe1aaec9a42a3e2a02b611a77f615857934fde43e28d6cd6d0dd5b98f0272919f5d4a6e28f8a333f54a77b8ed := certify 0x1032373bf9da14d2e6e63d8db8c8db89000dd4ddac02372a6fd96fca64218748525c8ab144d4781d49294036a27e839513b2f1bb88014df8194746cf3ca40d85ec2 0x461bdab5c7547eb4aa4cd684f0e05f5a15f1c439d502c21c3b5daff7a9fc7e02fa3cdd998c38ee1c75e90ceb548b6c1d5209f27e9c4b627c175e833ab307e5121fd h3 (by decide +kernel)
  have h5 : Nat.Prime 0x492a5d8950b10bddea3fed7c0c25a1e4278b73111c0710b0fd03fa52b96a30387084b381bccd2b08ffe6b7caa3a380c35cf090388527bc8cdb4be208ab24afc9b2d5727ab1 := certify 0x450fa68af5f6e349c4de5b227dbc3674bbf10c7528127dbe64140894a052927af8526d2ef5dd5ac31aca7067aecb17945d304d61ebf924655a17f710d514605ab39e3ea289 0x176041aabe1ec4e9c250f9eca951093912973a40b9e9319b0cc75764a4c0ee44eebf6ab77254064c5e50bf3caa9fc80bcd00bbcdb42258e95ed61c4704dcb629d4b532b172 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1b6fe3137e42647337d7f90e848e1cb58ed44b266a82a6425ee17ddf0587d2152a31c3f09e939c44354211ab459bc6c579df8ea81e01b494f1f5621f94007200eb03781671ad := certify 0x195fe41fe79ee35970e345cfba84fe9825d2823f7dd8778c0760a8efc53688b2ec712f6693fdf81eef0b9b243105c999600f8a7d0a645b26d337d29874de888d79a1156d3e3 0xabb191d19d2421a78acd0a0af658501f632a9d70b2a0f6df3758bf85e5b17ee7392b7f2c099d55644f154848a3ca510ab4b33a2185e83eea0b0fe92f4eac4162394f18fa427 h5 (by decide +kernel)
  exact certify 0x14bedae2eb60ab04280854b2ff524d7a8b188f13f331783760b238560fc331fce0f584f07631bbb17f72d999ce4cd7eeae8483db57fc99f74ffbef2571122c2fd512f5f7d5fde3e1f079687 0x21f90b5c7af34363bef9a814b13a9f58370ea4665bee7c71d6aab111899cd2b7834065479b22236163bb1b7ee58cab664aadfeec55ee2329584d1d8206fa9237e9e9b929fe2947612c7293e h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime03 : Nat.Prime 0x1d5f94f81a98b4c36f6a312e4f90ab75b0ec2ac66f2257c1481e348b9d880b8b3f7cab82f54402d35ad9032a7a0bef498ebb1ac98f7a02353d3eabf44dffff15f59bf990449901fa9935bf362a4310666582ef5dc00bf88b74e04f3afb84178bf3f2b2c70c19 := by
  have h0 : Nat.Prime 0x374c577ef3b581eb63192a91d9060d96c094977812c66b145c20bd497415942ab6424c5d1f6782eb5d51fbd9f851b211594854634e537cd6e095db0b058af734350590b697340a951d353f36cb := certify 0x0 0x198856352441a37e79bb4bd27a56cfdefb0b20218a6831b95477ea14250273a7b4c0842579f6ef6913f2ad2b4f729c19368e9bd59fe91e7c0ed35937d558d976ac8d950ff05558edf8ec6e6900 pPrime02 (by decide +kernel)
  have h1 : Nat.Prime 0x14204044d6e5f7b947b8a203c630ba2cfb8984872c7daf69695745e1e4a8fe470602d6970f10874211974ae3147ebe74d7f6ff2d682fd36ac1026e07f451f5c8f947e2f95873b9fe039b5e041c4dee1bd907ad1 := certify 0x11ae5319e72ec516f6cd6128fb7aa455b518059548c7f4e8c3a9b972e48a1314720fcf775440e49d5abab36a4f0c3b4208d132aca2f1e68284d2578c0b39cbc1cf40e02ad7edc6d7d8e6f1c353a3f5d423de81e 0xde95bd5c419a95325d1738deff8d68b972aafa33157add3a046acc8bdfb57d3f5f1460d64883c007eb544251ab1ce1ce73923ac1c93a8ebe2ab65b0e643fe9e09cacd5ee35d1eda26ad4af27e537991c89bd2e h0 (by decide +kernel)
  have h2 : Nat.Prime 0x450ba47c2a3e711b624d29d172acaab4d1f086e8bc622f0761a3a77e36b4c257285f3cafbb6e740668d94c18400473205123a995bb15718f57d04884bcbc487969e5e62b674abd53e99b8fcdd1f0b1cc22626593831 := certify 0x406e07ceee0f7beaf90b99d27c1106f1841e28b5b9aac3360b1d948fd427e160ec15762d7293533d5ca256c4c3d4979bbc7aa01d098803970d0fa74dba31c072c5b16e1c7db42c3caa47ba504acb6783e23ca8716a2 0x9cd70d495bf80f31a4815cf52532b0907c28c382aa4c144203395ee451c433e70754605c4203561bae199d74fc5b0c7dacc3b108d362ef90129d0ba1ec38d81b655b6a70b613de1f0ccdd15672350f9a74cfd49c64 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x2fa3285c2aa554c984b27cfa21be61470158931452f93db277bd896f747e7695623ab53ebeb114ccec16ec1abf2b9d169fb787cb84cc43eed4a2109c22ceb7804726eecee919e0e90aea0db966709fad438aef355f34ab := certify 0x2e182db7a6f9037127825b636f508aae4d8cb6f8e5e46331679d8a5374dba0e56bb78a1d73b82226b81a53c2730226ad4289686f70826a6644f750edc10c9966f522f15e7076c315211c8830cc20f54742b829b1517779 0x1e1d48a8c1f8e96fe04f1f9faacc34e75d6ba8baa64a2b055477d51392e6d4ba205d5eacf14e34692e40ec0e06c970202d9d84b38ae5371e400076a801765e7b08e41fa69cf98be488a3f603a269502b401577b1e6f4a8 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x839e151fe2994fe54bb2645fddd7601055479f25219e5d331b1913556a6e77df7c6e614037f8019874526ee8435998674a2e32d5ae0cde0db4761c46eb1caf9bcf8e5c9e5eb478147e2d0eaa180ad929389abe4b78f5172f6945bbb := certify 0x274ba2eba33ccd12aa9ba3d56d9c7fbfc689fe6717bc8c9a2c6f3f6c9fc9e12b3bad3a97e0059600ab66ae4a6708340e2cedcc33687468f756e39256130e2e10552d07212a7e404e6fb8b6e6769b1768193337086a09767e113242b 0x4db13ede881a8e3d58c7f86c296738d4ad21c9627502516c74904437dad36626d3e669549278f11b555e460da78d31abd6c1632fccd5a80849cc11dcaace7b0802db2a9fe370c1a3752438dbe6f12ec9f04b98083b7fa1a8f85336 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x11f1b99b105a6c6d56828ab3151106e57cefddc874da93808a5b75039ed51c2ee4c9bfdbad806c3cd988766bd26ab8704d1de9129c485ffdd4885594b7bf101dc0310c90804aa18a64e05cf3b2338a04ec8a9ee3215562554b4802dbce43bd1 := certify 0x2b6772f82333498fa68c8b7cc09758c484f49f67971f23536003d85e1d9051f19b125f052f065c3e5d1ce5fc21ba27caf55fd36526d0caa1d085ddc7aa4448bcfb73c34598f26e4b96d61d19def2929f1a5ac45ff8f87ed225466f533610c 0x503c0a6f085464fff88904d2d804b7fc6f8925138b12ff616fc9fa267fc5f1c9c7283e299c4bc00ca65dbf066e80be5e3d1885305685f0adc30551b610499ef6d98a986ef5ca6682f5aa6ed269e647af631184d35338732f45277523344bdf h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1a1c12a3a5dd1274d4d02bb7632b431347ee5ee946576a72eac5840a5323987bc6a7b4e62f58e611344f1f423398d4b32989deb13a889baa83bdc81f270bfc58e8122ab6dda515a8425b5f85378c9dc5221f54d9f89afd50cef9704179ab56edeae991e7f95 := certify 0x2acac4519508b91008035882331d188f77e7e3a10f227acd262ea6f84daf32b3397a93d607a2053fde5e99e2b5a3b9eaaf9afe69160c8f0a3a5dd32205581630d09ed9866409326e73351246982354670a06a52b9932eae244249ed3136ba1d6aaa07e2121 0x164dfb0ee415c1de918160797d56a218238ae958b6ccb12ff2f2edfb6cd438553f456061ed837c10675fc5dedb57ce7d0ce1b08a5cf215bdafde407eaac688d07e59a02073e976c24c658368e26f1373543bfe1562ac45d586bed9bcfa62e4123d67c12c1b8 h5 (by decide +kernel)
  exact certify 0x8c25a47fa4da46670215d374532684468f1ffcc4c3e750b0dbb3b8e9f6b968e68065ff82ae0f079910a3aba8f43e619d9bf0e6e787ec4cad2a315eea3d4aa49c406a8776c005c0b2eecf79a27298081a7e127ae3bdfa7783b4e7570cfdfcfb8fef5c4fdb907 0x183497f228032c9503f12e7a4a42c296b8c739c616f1fb5e1fbbce17c1e794e3eafa1cd0607d24eeb2fab5dfc7f097b9e0796b6196aeac18bce66696f736485ebd0b8c11466c92b1f73ade0307494ee53a9a49035455d6f2af701243b1c4934e1606671c86d8 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime04 : Nat.Prime 0x72f36c51778b9e3fce5fce2f324789791dd866b3670e4ea748ba5d2cc61ce4b299fc9d6e1ae9f6badea482e675af794be421fadfd1ae553735db2f42be6568ad595563b7e2096fd1fe6be3114267831730cdc87ee0e05dcc11c48bd735db8fa2a40c51693c5dcefa7fad6fa28f044a8ee8922a164c07d17b23b64b2786ed := by
  have h0 : Nat.Prime 0x930d4b63bf6cf70d16d1b68417dfa098d99d03a85b3d74ef98ee08e30f88c7f1a3b23518783071b393ae343e6431e369bd65aee39f1d0819217b5af5b66b16ae86cc1d26aaeffae4daa19120da37b28d6d7e26b454a87ccf98e6b8970af3018111c2d52aa5142d37a5be9 := certify 0x708b30e56eb97d35c5d8b9073b157c4a93df0a0d237cb722631b00120933d3ec6f8a75639a0509363c2515b9fcd994ce0ae02b0f92d0297b7d252ffc799a352bb69a813eca9528aa57307ca1b50be3fd52f75bdc51ef3237c67814884405cc4b041f5a3468f4014ca9c18 0x7268a3020f3ac8296156be9c8f6b547f977777c52e7d3567c0c20d9d339f20cc6a4efd0a3e0c8d918aca63a94e42483007b3d7f6a4e29874b3576ed43b7f46866e4bdcc94dadca4f08dbe1024aaf143d6aae1644a40aab5a8d8c10f194a9837ac83f5b33055d1cb6f0315 pPrime03 (by decide +kernel)
  have h1 : Nat.Prime 0x667b6eb45e85759898314fedd4da632a3adefe5736b1538e1d06d25b73fcceba1a313133cefda0a2e6776a78b3d422aae25040e0c1bcacc181e86adf1c2f7fcd12586401aa2779a8da4072dc173c9a50b6d71d464846a92349f9d69b52c4247b9528643fefa7abc99e4503aacc3 := certify 0xdc14efc4ec7d4a80e257f48f97aba76e1c4ae57d9c172845a6b0800b90aa175898ca2cee56a3f356cef404eed29106190091898842ca221c244b76fcb13f3afb84fe2468c1e0998b1d8432271190e2066275715412dbcd5110237f0a837f35f48e26890c9c96460595e450c6a1 0x78ef594371073ad22394c0a3a8dc9dab3aa6cb5b977c24ea5873d1c36ae08a350b2b18f5ba9b7cf5af9f6684ac594e8fc0e7199e23e1f91d28791ee9fd3b8a59872191a72f5ed1cb6b40317933f5367f3c2892c7d4c9cc87e4e992f52cf67682945978ef3a5eb93c10df065d12 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x7752e38bbeb60045e5e41a82787f2eca217fb7bf67cc43bb4dc7fb593f72706b2b931abbc497cad2ebbb3655fdd195455b75552a3153405b6e77c4ba8dde77ce6b9abae213b58b1a48c8f27d6ebb4a36a6110aa9199552bf47583b4b5e3edb5ae1f288a2835d51c952234f58c89c08b := certify 0x42246e62417aa09ed3f0b7bd406ac776f761210fd1bf19c8c60fb70636d6b8b8da9fdc54f0c676b9c705d7bddcfdbcad5b5fd2e49424ea434e07fcd934e848cccc1519e8c04a24c6b5090e4eaa7ea30fadd3aa53ba368361e1c33fa41b18685bcffe3f4c5a79e0c72457822d940d5be 0x4477dd5b613cbac9a32e1dd91fbd464ccefe5aa93e79707df9082d4750e5f81cda7fb0f031a9623930d6f50cd4c5fc0d989cb5b2953e3b2103159b9496957137ad24f020aed4a5d2beaa1280edc618193d3a835f0e765dd3f5f25dc0b0f26c39094e82689e1304cb2bd7040898bf80a h1 (by decide +kernel)
  have h3 : Nat.Prime 0xe2b208a4dac9067fa5fab981bce560223205c45119ae380f86e519f98e447566dbface2224b5a69b3f8dc008cb631fcd1f7862176d9f507d8f132fc0f09cd5c1ef96f15a856c6e91181354a60f7d47cb0ee5151a797111b186ced573805083c37ff1178769a8e05a4a6a43abad7ac8a0d2e41e731 := certify 0x96fd1cfde7d2d14d48e7b15e9f9b3cb350424f656a8edd4f3e3469bb9be5d63ad20c3b292a9210ff0085467e50c9ccaf8cf0e23506360a2ad98d54ddfb1735c43393dbe42f268a14a40c6d7daf7b715c052d17094160236745d9deca7d52bd3c3d99b65c6244cc9f5e013042ea7f8255b472dab4c 0x359428d3531c8489259752cc0cbe8c6f3b0a2e7de2d7a2530e692e328006ebce9c46e0028916b8831d72f543f67a84bf30605b8c57b5b1c5b0528f62170c5830ae57b52c50199c6601d703d54b905261eb0b920ca26c008e228bcbe6960184c07ab52ec2a6f4d4b86b48a62e2504a663baaf28737 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x2acdd045731ab51ef008a8e0fef9021c62e89260f568a31030071ffd1ca09d781e7d11a606c50fbbd822717c7519a8d21ebf3eaaf71404de5e28e6152e852aded164c5df0db07ed8781ee582ff24c1541155c9712fae29ab16c9a763818164b7244b9e30a092003ee9023459276a7537f067afe1d7fcf7 := certify 0x284d912c134df07f4c905fb260677626cd50f7b18c56e2b9197fb3fc4a26023ad1d49bcf7446e7aaf3c1ee9c774b215809369d7795730554b710f11efaf9346f3e0bafa4bc4e373de41cf40a6ddc9ddf7e018329d7dd44495c910c4d9c98d0d6e43b3ab8cdb42e0c61361968464d4ebef1e191a9ad99fd 0xd57e59d8efae0d11a18bdac1ca0cb17ea00845bfe140c34ecd63f5236ea6ace83bfdadb6b1bcd8455a89bc8e321f706af153040e9d94da76144b4d53c3879b146e5edcc52e4a105d0ccab65f2fb100fb069975848c96da130b0ae556e72f0302149c269d0686044cbbc6327b6bab36637377454ea3d04 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x1ce8e7a59800ceca383069478e55601bfa1182353a5fbefa03e01febeca0bebacbdf8ab6795c826367b72b5405fae79482423cac6a466655cbea717ddf2940437b8d2328ded75484a03770a1339696f77ab88e3eb7c5bc28b128e7a8e0793a765f6c6d68089aac0a3d49e5f12ba784f08d84ece88375a69947 := certify 0x468b3c8b90701e605b172e32190dc73f8b3d9866cc640cec00259083e93f6e887c58e779b1b880a1c171ea2eb0d05af302c8f46a9ac2ee5042e974e6e665cf5aca0ec695b7abd15487b37074b138d4fb9947b13d69750d61cace287ef171ae5ed5d4d44ff74d9767bdd045278bd75f0775e7377bcc4d9fb30 0x16956aa4c83d038bfa0f1fb8304dc3e0a0c149bdb2b238382f17079ee2b844651ebb0339f425c19e50a4f0ee7137403e957a24ba03dd00f045962da10e8053fc740d246ff7094a4009cfdc23fdde931264b96b9ad201dec05d24461ef117a821956bdf3c455bd1946ddd3a7771fbc88cc7203ea340de802b64 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x410c09349601d146fe6cece10040183ef2a764f7c3576db288b847d2d469ad244ab6f81a9110255fa95c217d0d74890e25150883ef1e66410acf7f5b35e2269c243c6f1b9d13fe6bb8170a714dc03719d46599d96647adf38b3f80704c394fbfda2ad40129ac1bf0047189fe940b73140205ab52a03c0bb9e8411 := certify 0x396d75f23f6db1b3fd2856b97eea35082c82ac69acb5c6a39eb1af552bcdf6dfc60f097ada4a18c3bf40dc170f23267d955332f5db8e29dba1b62e0ab8481447465336c427c366da90230e708a7ae369137ffca466330fc4856cdb852187445fb1a8dd8064f1ee9b14836b6699cf421e2a521c6525b088ade1511 0x1c8cdc2ca171b460af00b12c0db10439635d1e196c35289dbb3d01a74f898c495db9010f6e4a9e35ed717beee783f011cde7b8b44970a67a3dee4ed2d72efe9e95329352370c6aef10bcd51534b59ef68bae74c0ab4f635004638df94b0eb21e6e94f1bb0244c9519974d8ecf6f9b205096d98a89e8934131fb6f h5 (by decide +kernel)
  exact certify 0x491538dbfa7023eb2b4a179be99a495eb2c5d9f061d2db0f176d44b4ab75d2d74238f517af7bda96a55aabff2a0118c4aff0fb10fccd15d666b457d445c513be77c3282b0aaa3fc8e5f0acbf5228a7eca910cb5515cebe38cb0ee3f94cfca45b04f67cf9b4993876cd28fa1bb32927c71ecf04ae92a46fba88f371502409 0x1d977befba23fcd367e67ac15a4cd97ebe97ae046984167e54e19a7e9c90c75c49153fd8df835cea8193fe004c825b613872145d2cf6edb0ad58f92e655eda708b0a8e30f98fa358033fa3efdea772511ff4eb8c44fb544a4b049ab971ad09a80d629bd7ba56cb9b332090c5bb55cae5e53fd92f6959d82c2226bf158c1b h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime05 : Nat.Prime 0xc34f322e06c1d709aa67a84a6b8bd69b1faea1c336d613821b3faf7971b7a81610067ecd8eb22e59943661c28664835e5727b0c7b7c9de13e9f6e120e19c66e516486e7abffeb13b6f34f6a3b89d3ff285cf1b8c88765e7a656b880b08b293aeff9bc435a5f242a21258da41f9230c81a20f42bff30323de11be37132cf09e3082c5e4cad29764a08ecb63fed23620531fa33c7762f62417ce6507 := by
  have h0 : Nat.Prime 0x12414f0c557d0b13b3cf76cdb81142aab1b6542de49a2b87fef1b0f54a0aff5410b29b3b4ee4952ba24f282be18b38e777f239b773e6329044d2e1c2f94e1af40c5b04db3b88c140e8bc466b747ec87d736b231bf0325f482dac0ed8c039857cd9b56466c9cd955c53e0ccb5bfdde01aaa474ec653b2d762d153d833c37e7979ee821898dd := certify 0xc53c7d325ae60de7a032571392430c672696c1ecd8a3e121976a0a59c2bf6ebd275183cef52db7d29b60b6209a2532d4c917290a69733c58a60eb1af6e0fa63390e98c656f03b395957b9fa6240495f93318e49d328f2b97ce415b09acc8c6191bf1013c6b7217b6e622f81454d94a86fdf2840d768645ef09752c6d1f13fdfc125816f8e 0xcccdb5dbf52b80ac77f4ea65ee473ae003e904d1b57581e2d67e01b177b009129d9e12c1127229fdfec642bc5b6b0fb8ff296c2e58faa90ebcf4439db05ae0372d2014302fad9e75f03e602010fb2af33aa5f23cdb6b2cf1c21e70f6d9671eb87511848b177e7ce5835959a197a6ecbaf9e5575622eaa27105c2d108bc7a2f5762ed3b94e pPrime04 (by decide +kernel)
  have h1 : Nat.Prime 0x5eb2ca0ffb78a97634c4384b2ad989d579e1d4ae11dfc1d17a85c5f870190c84169e8543a941c5d259faa063a2023730be388b67a93a264c6505f3236d452bd200182592610b111f2989473174f751ee2a1fe9c1b347584ad59467c1743aca8f8a5c2365cdad01953242a7bcbcff8b51ddb03037bc1ea63c57aae7132cfe8afb7549850eae5 := certify 0x3a97a4179cf09d84e2addf0989b48320c2281b58e3a019754bc3045cbccb5f860fe5015457d2fbc9b1f99d6b6e8b6ae106171f161d2757d87b8609ca5007ed1182b16c09c6854f4ffdf7fdd5577a13b10f8e507f220492fbc0ae04833f340ac7c40cf56456f714bb4f16fa4502af3809d548a4f957ac680b40d4720f3e64f653dd76cde62b6 0x535d2b55f93f5fec58e56445269a6353c8a1aaba14397fc5044709ca5beb90e2d0df85c928824e1725bdeb49542d053e49686b66b112c16650fb6932816378984db3c6b81c136916bc1c7362b4e2080cb3be3b187ae59d2746bf8122f90a99a789e479fdb01206cc5e8cc4f476c5b0a1aef180b259740890443b99c001f02bfe9f4f176e1ff h0 (by decide +kernel)
  have h2 : Nat.Prime 0x16c991b35c8906f71bae7f73c66d9cb4c87621876af911c9823594a54a29670d00d9611d4a087db41ffad8fc3989fc7bd0a5e73b8faea81b3e073083b459370d6659cf7839b7242829afed8b0340faf69983f351c14c4fc66d4bbcb9cbae9cc7b9757d83af23700340568865c35893b9be7851d4a967a8160f825f460d87aa99ebd0cb4d249ab1b := certify 0x10fc2e7d2e4534fba3a52c797f76d74bcec2dffc30f6624612ba3177ebfdb83ad89b733296d1365572c26f4ec5c342a57d9855ce25a81cc8d7a6ed4dbb7018b91dac7a977281f93810c26acbd20f161f7438bd736abf147787f76f35a5b48587bf90857676c45344a468c368d9b049922f3984af2c3caffe9650aab6d7f9bcf8d801b1eb6c078af 0x2cae35945afbc8c50ec975a0ef64634980d65010f48bbff6e712b183235c6aa6fbb4187cf6c973e6b684f76a6dfc1655b4a59fa0e90d981e26748a8c13c6c2d211e98b3ddc779d3229bdb7c1de933b8a8f4dd3d2f0b63a156bf72306ef0d1efb31757b8d868eb453fe3633ab872fcbfaea544c1cd8fc3aa4edae4628fab089f9572432d51b5030 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x2ce6fc9c000cfabb9889dea0b0362953b329d69d88e7fdeea41578819b9c89517d7657fee8cbaf42992c18e53199488631e9891e3b65d6bc7e3fc6b6e5b5f41ce578647314c8d0d381d357038872c53ab7a986d62d5b15ac3a559f29f39306b8d869f9b02d5d7766ca1f3aa024b2756e7430b93a27490fdca57c6000d7cc8526ed92b8cd6336dfda211 := certify 0x15090522aac208bbd81db0fe91068b9341b329c170b0eb2fda0c6deeff72fe7edf216c125656eb6917a11494e1c6bf53c66c78c90593b70f37060cf64426bad1b1d01638de9d7f51698b87a9cab490b1628b21e2dc4891b28895e47398fefab90298944c28c8a77fb0c6a690301208c8f774f598c5025204944f0e760c9afc9b42ce2782bbbd3b30d74 0x2971dd3b9f36d93f582b0cc81332df79f7fc1033195e9068e3b5ea2eb769a954a96bc7b90752a81ae3118a328c2ba6ad416f68a9d5dc516508fe14e7a28eb102674fa3fd02970500f6ac029ffc1fa83b54f11968f80e66784f40f0f615e99a3ba9fc28af2f8fe3fc90318f5039ddaa832c6da8aa514c419e5af77031c71dfce66cf7ccedeed60d6f9bc h2 (by decide +kernel)
  have h4 : Nat.Prime 0xb748ca54f4e4fae404dfa34f7fc4d428ba6d631b007894af3c9bf3e76a22b133355233a76c5488dea421d38e68b861dc6373f5c5fb0becc95e846b2b471cf8f28359b0650e74cc7f6a4f94ed9e9c0838d43d44316fa0b476a0e48f592085b531ba9ba3e50fa7af7d3b1b2abf02964c12117860179d42387fa44df23de994aebb5e6a9c7dc103fab93b8c4a9 := certify 0x9360487d59ab3b341731bf97da25b6bfd537450d953178dca5a6c8894fef2b9ce30e1637afcb949867d1e3b4d8d0dac3b14874d2da86f42c5ef74c0e756eaf9a360ad356d21c34deb779316fb56a7a7c2287a7ea1d1676a51dd6bc957ce46f90c30c4c4d6bb458b2f07fe2ca339d0fe498ab4b412e05e0eaa3eb68ebb2e1662e1ea31739b896effbd726cd6 0x7d3d94db35fbf2c84b1efa7cfa18e4be52f55e1c55586141bb172cd75001bf179391a855468d76368f773e4dd2218d172a324dcfb140f20d3b4633384b3e3781019d49623fec242be177fe1c523b7f444f44a70cee1c0d61df3b4fb659b5d1603bba3006199e3dd2b002c6842749103e3b3248f0e5aee1e3c5ea0636f729bc6512144f62ad550632ecdd06d h3 (by decide +kernel)
  have h5 : Nat.Prime 0xe28e09996375c9df39c62f6d947edbff17f09630b0650c495b7b054c5c4141e8bc38cbb942f7bdeeb4018ff057916976db2ea61be8808d8028c4ce384eb6dff8443c2cf9ea0e7982b3d578e3e221bb6c51f74116fbb2032aecee625d38831b06f16c3a63b6c886209d2ffc0778a41b1ab51cbb255242f13a31222649f7301a2c6c4d28b173569e665cd58cf27d := certify 0xbabdf2bd330f1b4aa527be851087b6206432116812d7113b18cd6d19e249c265e8a1db49225b7a55bd1cdf3eaf1231d8aaa73ef63bec593c96175fb071aea3f139725bdf9c7dbc877e751b58a49ce06359c86a8e89cb503d635eab4b3686b7fa0720e1520a057126dcb02b248f4a24de05117be2d624ca233e55126da37fe0510e05a9830834e29f43d05143d2 0x5fc08349b4998bbe30136e93e215042d9d24c7be3d46ba2d0e015fcac28069d047ee20ecc69d9249e59a7c6e55ba8b68dd301342c86f7f77141ac0cbfc61075d76fb2452f50a60f2b4babe72a39ce43bb96ed21bb1471a070cb5afe9ececbca9b6e619311ff14a8c89b99bc4f4497d1fccf6298962d1c69637b06c501bffba2c6510e0ab27b6d1614ac34ba281 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1a698c5dd2f6411d3f8439d524f6d2fd440400cc6669c2bda70c08317e05b891d57a7e02f198a5d5e2c0a62892d206544a8c3a5e3e530aa4b0e7915b9b01565a94ebda50abac064174ae91f0ab805b33f2af14f022e1dabebf9260ae7a1fbbb6d258bc1a15f0c6ec03316aafeeb4ce338cc1681bcebb47912b4b7a7806df96707d5ced15c8b067b65fe1d16fd3e75c2c46de2bc38be64952b := certify 0x8eb01e19dcac2617256465f59daba07f60e69cd8368d62422244cd119aadde7c11758a2cb708bae7318f5b43efebbca4b49736dea5cc11b8b704a0349abe160b0c6d30cd2cf00cb440ce61a8eb7c106c5e643efb65360a4dc128db33e61cf2ceeb9b742e5da14ac5f2c905c2cb14c8e70a8f6e729abb46c34ef4a57f0d8dd7a6f575b5c694b81ccbcc6b743b9fe20ba563a63285df3f5e23 0xb054dd7518999afdaa35fddc1381def499130a1902d0ae9fc309fea62144cf770805522def96fdd0ed8d9acb322e0316cd11d940700c1dde4a5fa3403f8659418d4c8b48f4683b0e45c1f924c08bb2a3daf8939c0841df8f3e92bdaf15e194265224f740d47320e731097d86f8cc01cef32d782a3a39445aaddcbcf325c4731ad3de16183554e55b4907bf4eb55bd3e99f9b842e188acd88 h5 (by decide +kernel)
  exact certify 0x7b9ea4675be3080790c011c5ccac5264f31a2856ed9e61de1d563cc56672a8a325af68d1d2dbe474cd3a2a011f1de536716ef8b5fac27487d20ebf4e986af4572aa0f372274e7b35da6d4d516f6dcf2de07e6315b40f14a1ca20745efc0fff6db26df856960cdbf919ed2cc79de920ac17a512c75c529f63f48da7370cb4fef75b01caac8679fc8aca38ee275e84437f11b44182cd12260843e561 0x4976762f82537fd4b7ada92fbf9397032dff0c06a5a143740b3d59fa58cdefb03994292b2f0f917813adb5c4ef2f24af79f5621aab4f47ec7eb45b14a3057682a5aa7b6d84bbe9b6a2fa345c5c1f2edd56b6d93ccc10603dad31ad071de5f09f9ebe862056674ccf73943fb1099dc1c7b25e177a76dcc8ec6b431e2e3d652590c4d617091e2794d8943119f6aa23c4ac7dd3a216ae29db6ebf1747 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime06 : Nat.Prime 0x3652c3c4c84905ab97c95edeee2f66ae0a7f6703991a1ed98926d1419fd654b5b93c581b97e6c0ea389f0630f19cb53750617d0c42be30efc763dc7f2bdce0ee5be639ac5ad2b9cbafcf5b0158e167b65a729ca8f1e1757cfcbe306c9bfc3d6c5c055385b764f8dff619c0a5deae9abe55c24ac60a39cfd53120ed83f59ccf33d1fa2ec606fa2ede57cf61e8c9017b804a7bb67cf04bb5cde349e3d669034b5c66ac896c672f767 := by
  have h0 : Nat.Prime 0x1fdd8593b551fd6f9170da81643fd84e4ecc0adec260f28a4923028dead6a56f3bc588b14d80159c3a90cefa73e29120bfe9f72a80830c37e180d7f2b91689319e2e782237ead84fccc7f97a53f040d12b237340366eea9589cf6e8365f2747736fecf3051ceaaa3908361d5e8cb22c5493b8f477c773a52ae70e4c7ebcf5e4226744d6c07f3cb2ddf2a82412d9b051a3a410bbecf2e108295c75a97196e4855 := certify 0x68d2ee36aeebd3c3b82934ab39a252961e7e522d57a0fecf689a7db69d32089a00a009f61ba51bbfb081df46acb7a776a692f1624933752962fa4c5152fd72c670b641fa9034df3d07483f39eb0ea84d3baa2ade5f454987239ef6e024c437fac3f0483a56ea80529404b06a9aa00a60c9dda8a087b038cb2299cd93ac08ed4db853fa4c09b2723c31687b4045a444659e0b80b222c591f33ac20da726e7263 0xd2b33c4c0a50482a71c58a3036c8b6836056668da0540e34b8ef667a935cc2012d5ca28effd4fa7086d7297ffe91d1690b056e5b92d94280071508ce818f1df67c81e9c201689b87055fc4fafd18717b0f0b2a29a9bf692c8ae94d9fe8d5e41bb85fc0842b2ff7df8b62d9caae611497e6b0e37b514191889819d82e27ffacd6fd9761c9a3e8b134d51eb9eeb74ce0b6dea745048da06a2162187f4d9d22bd1 pPrime05 (by decide +kernel)
  have h1 : Nat.Prime 0x9f539be28a99f32dd7344486f53f398789fc3659cbe4bcb36daf0cc596313b2c2adbab7683806c0d24d40ae4436cd5a3bf91d3d4828f3d17678437bd9d70adf816e858ab1796398effe7df63a3b1441524c14232340e3c48c362229abeeddaa4b20f718f6d1b549769b3cb14e36b6a921cea4c85642ec8a2d76c306bfeaa62e6930f93bebbdb574b4e0121a73c16e54a5fefe710032817ccb45af379efd0fd35 := certify 0x149a2750a756a242f393a06ecec2f87a459868983f7e1069cfae1ec1c3d05feb28187ecee33ea12a81e5ed1b7688705c7db45af2f06184eb6179bf96c5e0c96e5b371a8966ae807f1e1a0dec6371ccdea8c608c1a597b2dca3a746102c202428b344a8d1719ad1062ad5e31174336760ea682b7652ddf6b49ea895f3aa5b8660e428c6627d7dd511b7d8fdfdf5d6455c95fff14537c71bb22bb45d626de48599 0x47a166d19221e0cfed835e1d4161f68d335e37df84eb430cecfc677c8553fed76cb3c27f452009047f0f1f97bbe69d23b8b49282e196cb04a90376cdb57b69de1853a2929a8d7a5db3a51cdf31d4bf337fcba9dcd1481bbfe49017a8fb32e7d09bdde3f12c06aa4c5fd66aecf13131e10d615d02da54af779a64ca73a1592c947ddeb0f61e76e375529ff0f01f0deb153b89f3401f8b9af7569c74628f08840c h0 (by decide +kernel)
  have h2 : Nat.Prime 0x27d4e6f8a2a67ccb75cd1121bd4fce61e27f0d9672f92f2cdb6bc331658c4ecb0ab6eadda0e01b03493502b910db3568efe474f520a3cf45d9e10def675c2b7e05ba162ac5e58e63bff9f7d8e8ec510544e0e6a11251ac2ac94d64ef2c5eb8ba2c930c4f2f63ac941ab8cef4566d2e7b04c82b8814492ca098515fa7db5752204e9f6dadd92efa62e5183b830774ac86238a19232578b2f16737d92ce256e5e45 := certify 0xaa5fe7893a75c2a388d39283d235da1499c9bd87c824f43310a727688eec72b41c04b9dd86484cfdf651771f7d983a6a751792c46eb17621a892c89066613f86cecbb45a4bdb6ca2c46839dbe3231ff0ed9f5cfc234a232833e265b3e99976581be555aeb0a640b1c5bb83b52f89c08ded4a8edc3fb7e658c33bb19403f13625af82b681f07f353b5a60d710d26a01d2681fbe701d980cb18b15f89d8f509274 0x109d27a70ac9b2eca16f415903a0f0a3ed3c35769f742cf7c72a6280feab1c5171917d9b18901107958183af0ff6080ee83b8577915edef7c140687c261373b7a903935c3dfab4201988f22a950db32d3c1caab1ac4f305c3166aa62d605e6aa481f30ddbb048c48ef503c2f29b63b421eb0404f8e3b4c49c2aa11b4ca8e14ca5a8a0a5ac38cc6ea718b511ce8071e90baa6d210caf9913755002f3673c02d71 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x4d2c7f81bb2291ca343d51315eca9fdda6d62a537ec2cb66e920ca2fb4bfd8a964c2670d67b234565dd6b54690a8b77b50caa29aef3d619756240affd84294442b188af2df6cc3e143f450344349dcfa35a341d3626f53b7f1659849375eab93bff5c52a77a4f7fad4aaeb288a8a561f3262a35e4d0e269850a4ae06cb347acf10a123824cf60c9a1c71cd83042da159d5576d1aeb2863aae8f3ed70365d033367 := certify 0x0 0xb85fe58033a19dbaaf6993e747f17072fea5c01d6e08b1afe34f415a19383d768079b4e8f36d2676b040af0ee16834f64b7e5dc57fffbf8d7275f4fe84a9ca757298720ffee28f026bfaeb8c9c7241832bdc866e0809cd3bb80986b4929702c401e7cd511ac1065350a619de702b32e74748707003b7304d6acbc3a1e662af8018afd1230ac234371cd923c664289acb5dfcf3a797f010d9b0fee4f7ea5b2ab2e h2 (by decide +kernel)
  have h4 : Nat.Prime 0x134b1fe06ec8a4728d0f544c57b2a7f769b58a94dfb0b2d9ba48328bed2ff62a593099c359ec8d159775ad51a42a2dded432a8a6bbcf5865d58902bff610a5110ac622bcb7db30f850fd140d10d2773e8b3ceed16a251bc65892ef50c2b78fb636afac485c2fa810efaefe4317db7048c77d6e4e9bbb2f5245ecd909f0a0898cdae231ab5f86004e1d09d6d06afa0e28c0afd7fc2d661e2f4b59d20d35b7d38180b := certify 0x4fcbde06afb13e274e13f8db7cb8559375981e7c0690ff1784d923b5af5c1c60b4a7de38fa4c4218022efe06c78b5fa559c3c2ce548bf171f168024f9895c2fd8e3b2d5d07d634a1dc7810bb328fb12ab4e5eb84cb7f41ad70527745262f406f863919ed23277690eb657d311b50b3c8b21b1b62c923414425a4485c62977d973fd6671604328a792cd8ee3055d61e2fba0da64c8955905e2b8c9af799016ea2ad 0x73c8b2a879cfb37dba6ee9266660588707b3cb61d3418c87864a534701e3dc126b1763076866bb53f3eae36b8c20321d5cce03ccaf70c5231dc8d5c1bb6ef1c3534b232d531a9b2a6e532cb0043a8b3eb31b026a0e862633e727dcf94ae4656c28ffd4bde7fab7938f15d8214387b2507e12d8692dfdf02529c67d323ab2a036b6c85f1da17f109853b9b9c2137ded4f9029d57e663e66feeba332ac4aa8c37b6d h3 (by decide +kernel)
  have h5 : Nat.Prime 0x8140468c862a25ab66fdb1bb6f81db3e792b2f63568cbe289af1aa9f65f84e1db3809617b36bb527a5a95819eec6914bc78f5fd4fc2e0d323584dd6bfd7181d12b2d5ab643b1690f868f6d5387b1f4d7feb801c90db3d5a1f72aa41df476a2e70930a2d1432264b2117dac652fea100e51a0d9ed254e4b657b1f98a28b63c6fd3ef82d83b673826737f11831745f516d902c38b7f1ff18166757ed82159ae89f730f39 := certify 0x674ad446e59d6cdfadd617056b3adf2d9fc6dabb0c490f9515287305b9b320bc940361acd29f0f5046fb5e2ed4291bf15a0e09ccdb778d516579938dcbaa14f0b0b66fd8bcce855aad1130b96e7ae37ba6aa47edb6007174e818e190a12231865069d97b3d4f674d65d75ecc049b80212de8e8ef10cd1bde6548e4d133cd6b0ae6e4a712b396749f363335586fe9ba13b99f4fe5b11e9c3369348d609f767e071f893c 0x189f64f5c957c8b428fe84de49ee76d2843b4e28f0f95ff97eb3be1e69b5743e55510e3f25b38dd23743c4203731e24d13c6dc3aa0d2693eb3c8db63a6f26190ba89e06f0b5beef23d99e06809664e601414bcf634c828351f72e620a0b4454a5cfe61d66e87fa6c14fcec5dd314f2d55f7c52ceba3f5d975715254b56f773118edb82ae22f8146ca052847146c244e8c4b7f0215cfa75a31247cbd8b412a183e6c844 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1279c815a64d96527840d39fe2f877eef622044e1b272e4e9de5fb7bb8fb766a8ee0a974734dad6d22d62ceff4f9b254ed0ea69ad9ec3532e5567606a7c271a67e4403af7dbd241c90241088a8ad9817c011175bfc7a79b250f2f380d0d006f4c16265e3fe851ac7fad511a2ca12c9cdcd333321fcdf050d8c5fc17dfbdc9fb1a62c6acf25b3e1d494ffaea29b522f56cb19fd3184b9cc309ee1d35dedd21cee611253313b := certify 0xa2af5ce5a1e8c231b9db9d5006c3e089491b100ac6299f07b170b67143fa6f5cebee074fddd1739603a152fbed2203517e510c57379993bcca479e3d2c66518b6bdaa3b4d69e901e62160114cba7260fe31c5c42f9480c52bb3577545fae66d2c3b6ce8b84019ab460bfb00452f131a7cf7d10281bcac92935583cf2845d27f02495d797826748ad19f56958594db5ebd71b010f900514e2189b2be0ef3af34d6238a2b07 0xca25e2143c697e6f4a8adc393cd6f506b3e7daaf12700792dccdc18304b02ab76a23cb924aeaee0cbcdd96069063ebdcde7332ddb1e2cd2ae82a8269eb9b468153f63b5d55bdcbda019739a287ceb28057ac0830f64cf9383336682cca33fe260e6111af9747fbbf6f02603661d3b7f7aa79dd40c5a0b9d4939e2f049ce43396cdca7af90416b122740af1a55a6cafaacd2c94bd197e7685b878962d0cacd8c6cf7390012 h5 (by decide +kernel)
  exact certify 0x2d26f21ad04832e2add7b8572c293eeb682153482103776a66f0793f191914cb8a819bf8eb8a091e6345b62f1c8bcb992bf4cfd2a626d442ec57435944eb6b3fb45c3ffc450f4696cb7ab47a3d9860fc173a2ee28b18556d5dc2dbd86ffe3976fccfdd2c1e68f51afdbdfc79c37f2fbeffd29402be3bfda054b0fab6d8b222cef37c5465c569a3b0430faf54441963d028a36104413a95d0385e14d02db3d33a3a9a3c1a0322df6 0x3570ca598e998ba743ad5576601ba3f4cb887e363ede129956618b14266878e15cf73c45f1fd58c56cec16ffd8763c07035ffb678a804c431d28ae336720bc81ee6514997c70b2c60a82822e2a4fbf10498e14002a90fdcdd87e5ec1c2c9072be2b9f1d956d107c20653624b6d34cc0c206f84690ddd474f1df813f643b8b4dc73df0922290ae972e1b9b015e6a5421aa39ac303fe55093d7ad5f14038f1c1febd5f891a8c3a953 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime07 : Nat.Prime 0x96ee566d371a207e7a757af415683ed5b2f56786aa6bd207b2f8886828600271d35745736bdb572512f4bffa147270fa8555efe74b266fdcd8c5572c846893439d27282a37727d59bb84a6238d42b775a720d7dcce126cdc8328a5b10cd6a17b2f84b56a32c72cdd7b4b84a4fbbb4ccfbbc6ef4d6a024cccc768e9abf93733d5c9ffd7f7b3b68b023f9a1ab1ae8e34f1ddbc132c3a813295e400719c8eac0767287d269a26ac9e334a3e26b32c4eec9caa218d := by
  have h0 : Nat.Prime 0x7260422f51b1bef04894fabf5f7dcd30701a3de49359fef403c4ba952b88445a9d020d8218d2d82d2536d2090cb4f18b763d4248d0867108d8cf413fc15a0d95db7dbb6de339ad2fdb29949bd622955cf06f4fd78cd1368fe4d90cadcc7e20135836817de15c256e47356f85b932eb440db382add516646bfeb1107555161ab517726f35d1ad367f7ba47e731cda5c7134a9cb8a56ace718e4c9e5b3881acaf293058b7ee69deea5f := certify 0x1d064d68e86b692379f2c3478867f2a2421b2db6df6a38604beec38068952144ecb5987d5c9e3b870f64017397a953c35a8ba5a9ff83bc206a90ed49eb4ee7bf21cc2e6b64093e809dc65c5a366041272a711c9668f98c662e37a0ae3887a842500f5d2d0d70e52499a48af7672129aa3145bca11f6213d35c2ab24805f5138a2c14384c4b9da4b5cb798a97361441598fc1319e25f3faaa68f4b6f71a0dfc8f2b21a1653aab85a0c 0x37278365459ec27c686ba49d17c6a50e823142a7715961cd34f0035cf04bc34751d4deeda588e93c59284acb887038434234805b4e3f956314e46fe3859a31865ce5f15e7551430f406aa6ed5aba6a36567270d723ee0b27fa0e55a5f3a49030da742aa1db2da70a18ebc1a3aad3743bc0afb3dae75f57e1b1e257753523b08174a48c3780e29e9d60555aa6997bdce44e80d08c9b5f4840efa7150654492670880904da868e350bf pPrime06 (by decide +kernel)
  have h1 : Nat.Prime 0x11219ae9c66477714d5f106e99f57fb3b94a6e35347202c7dc707f5247bd30fcf27446b5f467d491030aee058aff3a0dbb7dbce597fba2fe2b394aede49dd4f8ea181d0abd80ab88a2fb825a375abe0f23a32c1d71084c320602af8206d42357481e0b4de3f49c5d9b9ba2e864736027166466312750625f0e58b236761b14d5d031acbc0b62bf49f6725c517896e684948cdce3f59b8d833c39c7ecd49a1974be4dfe37e999a423f1e63 := certify 0xe35d9119bad1888e973d3f40e2f25fbd6d86729447b775d1033e6f5ea9aacc339710548e997c73ad95d812db8b9f6cae48cdd8c8d3e3c99b7a4a1de02a8c8fb8a7d9d305c53cd44fd68ec0c918c7be74026025876a17342ac9481f4461b592572e3197d027afeda1656ca4663046493f98e5b65a95977b7959c322d6a97b52807372c9c0285142bf8a5fabb3cebf708d534c25bcf9dce7b37e225fa8f50622e7b5dce9c498fbd0815683 0x449ad9494007f9c5413ba29520fe45ad81a0666036bbc3270495f2ea0df0481178d6ec02360380603b7f1828e3f655ee07c441d46570a0c4b555c67480b680851abdbed09741e869dbafffa26ac32df5aba4acbc14f0e80feb23e98d21df571a56f58665bacfe52a51ac1b5d12612e1fbf8e6978a53c1ad9380f873ef37f03d86ce8bc7b7e2e7545a297a9eb4997132944f7cc01c90272917ac14de5a138764163117f627d26b038f4f8 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x494e3c51b5de86d9e38378e044ec70a19c2e6df5ca9a9bc61755a1d0a4d99f4f5fb96d5338030ba5437514e1d7f680fa22f8d9fcb187d4447a14f89054f31f01de338ec5a54446007ce91898ea3d5aa5e80e89153b5adfbdf4f96407083caed747fac27268ad44f0a1796e8c813893d523d3f812b80a49609bbf34b556e195dd0d9283645d0de90327011910140c48cb018d2ef03d19fe639b268adeff0a424b2f7305182f05375fbb41d58b := certify 0x7e346cce2ad775245a0191a6daab2c59a63ee1870c6cac5d24125198eecbee001c9261a0602670f30e6717f98d2cd0430d434e95ff70ce3a3530ac008c089c6f417eff1f2911c202f437ea218b45ff7c8596776f360802840cd0eb5754159b1fac067cb917bb9c8d808a9b6b4fd1ee63348b237db6d283cf02670544c2befabdd49d75c9d730272e20ec3ab6d608e129ebc64afdd0df4c9540f76d60b5be4ec10b60c280737da36b72efd40 0x1096e352e06ca97407c27a19a35e3ed7e73a1d26809f3bfb1dece925cb9d0d4a8a4adb8fd18b765ed06c34f03ac07ec413deb7e9d9df8d0e935c4537f2edb8dbd6515ea5c442870be8da08f492fc9007a8bc6ee47aee712e74cbc373e8d0623f5e5274af56534c220de0e408f87032a52e8f8078c4811edd7ed0156602877e64e124a0941fa91e1b425d471545d3626ebc4355e0588467945a7d269b753f5ecc38f83032dbb896a77c69646e h1 (by decide +kernel)
  have h3 : Nat.Prime 0x19d07c6cce0b1523b516a2077a025144cfcd3506c38744d7fcfd2747fc4ec7a4c1a133b95547702084948ae4a91a0b4ae4420d4276b0eb1cb32ed9d46e8d1f699ebdd6e257d37a95052030e124efe0ebee9b7a04c3cef8be3801b138b98f72327f902a6dd53964484c16cad58fb69d8b1bcf12bc4e7a3037c7584650ada03bb4f2a10afdedd709491e24297bad90ab8a93895e5a3325b4b1e115240586b6492505f3c89ed56dd3e19b3e715469d63ac5 := certify 0x133191ca0d00b80f1cd8275b1c7083038d09e2ad05a19d7690ac6a3dbf17a469947504450f68d7b1f07ebf1bce03eb50e21798005f5fad5a3568c5b120ebe088c4b7bdfe99bf3d4f7116414bb06b964225a2662a15ed43c6adff61e5f0ebe684b5719619be8ed41b246ab5f242038d8564e2c8e1868482c305892c84796fbf8cb918a6227430da8deefd187b7c0e77d3a0597e636a2079c32600512cc16287f11538c21a2d4b25d106c6af81ce8fd4f8 0x1106d508ec0f0f485590b87dfe72cca69e250c236db3a7b50cc1e393a5fa463c7c2c6bf67c895227948edcfb5d8c87e4f6f8cc3f5da130e901dc6d0ec6600541dc80f62182c8ee886fb16f030a522094634c60e5c20c9aa862351e844e096b103c0f8671192540401fe87bf1847ed5b3f26eaf2551c9797a232bd99e91e123d25bdbff7e4aad8439dd0d1ca301a96ba3c8d053125764de459f833c3fd92fd34755b1052aa9a4041b36200f9d030eb76c h2 (by decide +kernel)
  have h4 : Nat.Prime 0x1a1dede2147536632035e5ed907058389e3c9ca5d7d1daa684f41ebdd443b3fbafe6175481474670e62248855715596cc4eed36a3e14fdde09486661ebd8c6c7db9a1066fedaf504c42f9173c85eb08eb2674c72d21a65a86c42bf2daa60e50e72cbbc2dd0838a04c2b95134cca3cc6a88879de5c22bd333261977e23d4ae47c238053fba9d6343ba8751bfa7d8bbbe7181b80fe2496f830b13aa70bedeae189d96bc02ab1a4072ec8af5a479925174927 := certify 0x112a2371c7f68daf8549fe134c8957fd97d2fad8a734bd5194489121f03f0ba8a94b6c29a9ce8b0a2fcca1c6eb20dcd0ba5a4b02ded3a4999773470e8c0d05ebaf0b7575a7a03a60be88948691fcdea97f710bd7f72b54368f272216563bb34180eb7c7ce7c8c2fad78fbf8c312d6d033c27139787d2f6de3165061030e73dcd020ab35855b617c582c1274e6df4b3d4bf28c008c5add8fcf1c5d2daecd39f6b5a5804adb4cadb0d28ea4157d0ee5903f8 0xe0659e0bfe28609095188c204315aa0dd33beadcb0d988bc534d358d28c1c89324b54aa66e28b21cf903b6b2c00174fccd589ea59e3c7862d942ca1510e656e70fbfcc2a9319717e47affbd890b079c4950812fa000c7179756a8622008a139e7ff3872c60d96a6d00559a892264d1de64b7dcf9848c25254297467d1e2036cfa3209f66e89fa6182f5fde281859cc4b1102f048fea52a283704c18614995bdfee22af671024c6eaf0cc2c1bb33367c39 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x25bb959b4dc6881f9e9d5ebd055a0fb56cbd59e1aa9af481ecbe221a0a18009c74d5d15cdaf6d5c944bd2ffe851c9c3ea1557bf9d2c99bf7363155cb211a24d0e749ca0a8ddc9f566ee12988e350addd69c835f733849b3720bfffda6b945cdbaed25af3d400927a0c067fc3382f66415ade23a1fb0b394f79d184d403cf2512e53daafd8fe175424ed3b87eb9d104f2180bf911e325bccfb3417bf0d1baf7a1a698a68f1c479737466c981d9adfe5ee7267ef := certify 0x213210261e2e754ed1208810e91b3908da20dc5bb36ef554c4bf95d21bd4a1a09ac04476e84c5306d1c70ab5c77ae7c62820fe57b0509738623f08a7beab8ab2ad5002168e90fa465e1303373f31877073229610ddc30ad73a0b5e096457bcac796cb7c4855777f48e53c9c67851e8b937a2f170537d02ff1fd4934e49f2fda984a54c947e9033a05c5fb6d56b78ce02cab8d4d310250d76edb419684988b322538e51bb3aaf43e88e210364299c63421a329b 0x243fca20f7d99095bfe67c22814796af2d973662878f56b0f76b028e561b99d33e5c2aee017e95e18f82cb7bfd37adfcc017732075159cea87a35ecf4c98fff3510a21393fc683a3673037b14edd833d0fc7ade249dbd481a937823b33d6011dd8ef2710a6a7f631cdecf8128cccd77c6be6a5e7f289ca77aa13fc2740aed13d8bc275c632bde5f96efc1101d7fca77bb51a81393ade451f3dd3c7d3958492c69cfa8d324930cf613047079bb57b78cd4ba99d h4 (by decide +kernel)
  have h6 : Nat.Prime 0x4b772b369b8d103f3d3abd7a0ab41f6ad97ab3c35535e903d97c443414300138e9aba2b9b5edab92897a5ffd0a39387d42aaf7f3a59337ee6c62ab96423449a1ce9394151bb93eacddc25311c6a15bbad3906bee6709366e4190e5bcc8108a42214659c7fb081141d44de9e7756b67a23cf44fedd4541a72a224756c13539cb2c0fe9e53db1dfa90deeade498b1d02f1a660329728e46e58cb31deefb6edad979e14c70b07598e4f4d931e221c5369651f2dfd := certify 0xc9bc3b88f3a42dd04a0e3403bd153b01dadbf66c0c6bd538df9faceae6128fa6cdc34517ad0a4cf2b226319d525798ef17f081c39ba243a091379eb0d3f831c73e699995423445d1405b130c15bb5ec66d4e1699c5e53b1003f52b3e8a2e1e6f90431a5907799d2ef443725cc7018e6e10296030f2be658b0361043d4767264a8fb08c91c8645c9f906200b1087ec54a329fc29aced7f7e01bf76c42384ed220677d401e23a0ed1cf48fbfc58c85e5ecec111 0x1be7f3e62c45a90fe86402b45ba7676192bd81fcf1e9b2a3a7905743cf5d4cce3be7ab697e8909c6ed04214d4a9ac998833ac679553351f64ceb93e8fb33077fe3467f77d5b2715fd567fe52d6dae8f092ae0132022f859d6bb90162dfcd31247fd7bab7f80036b91a6b985b4486f91bcc91401feed6c81749544f2841cb79452093c49a8b012c3794ae6ede0283e057595204277b89ea8368ea3f6097f884bf9034a9f112fd2dcb41458e688b9f2a5d342707 h5 (by decide +kernel)
  exact certify 0x814d69f851c16a8532ff4e65c77e2ae662f4c50840d6b7e292fec26afd1a3421492451eb2867c5ce7b92c62263a883e2b93b74dc51b8a4b7f474e4db4aec71f7d20ffee6477a986ec17b30703ef639d9d7bbcc7572ce82295326a76200ec0992177d107a4b62bdcfe2ab0fcdaba28b173229d77bc65c4dcd58d165185bbcb3af6ce881a9905b9bb64ed2c58d04d0f0f164ceeb425a93fd42e7c7b8dea1e0f61d15e1718bd183d2f4500ec2704977a89884ec55 0x43c994d108ac909b7463116c950114e7edab88bc77ce2938da19f0c666ac27ec93be3efcce0fdd40886b16640729bac273f500d6ea68edef81cc627cb36c77d3172ae39a5bfed84d81455343c93e42cf751cd55ddb41bcf6e635e1b27ddde3eaa930b6c7cd84c18f7d79e4babdf61e903f492a07b1fe6629118eaf4b9c7d0372c92b6a3238b1a5f5d43eb2a8682fb2ac75c2a9fd02c37ddcbba58c4f9d54f04c0bb07d98d8fcd9dcabbf62dd92446047ae89d5 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime08 : Nat.Prime 0x1e4c41c2e1675a6fa892915d612d4f495693a4c4e98ddb34070c058cf4b433cf4b6c851661391e0360316c9e594ec9acab1a28f0eceb59aed2fde4aaa0ce944c532300c459ebd1ef7ab3b4c89b478ff75a9c0c2bfa5a16233f5d24d2c62a8b6164990a873739a7599e7852e8c276e6cb948296c376f29616432dfc99fa20e7955b2ec356d215b58d160a31d3bee14ef199a1f33412792fb89e030a8eb64d0d880540f297a73ec45afbdcd6f6bb9e5d056d069eb19c68b76300361bac5c4c8eb31c661de6a6ce9ff9 := by
  have h0 : Nat.Prime 0x131670eb3a9c383f8e20a672db01173287a799d9b47aab151f346c8a2c564f9add49cffbc4f9631dcd77bd994f10c11a5700ffc409b496bd0361ebf032e3d7f51abacaef717853003bf908e56b44d5e977548fd85e5d9cda61f98e6dc8c87b230d799489f799c69277b38d12d1cf9c24fd8eabfb99fb9801e72573fb50486559b5f30a6ff9a6b79614dc61f0051007fd8a16917c78cf1d8f825dee635b37578d5d700b02c801e472cdcfbba1e4e7be5e124d0e345b6f5db3051 := certify 0x1d354a45ff22e58381b48b25154965d6ec2c0ab2fdea19784bff331b462117837b2eeb5bef4181e773a95b74c44e363976b35d21b2e4ab835b479cad626c3c1825167f3914f9f613afa73194f9b0b1816bd141bdd108963079e4c1c447f1ec408326b6ad9f9081f4d023e7539d9e5219fd6c704e379f6325901e83b2c2efa78a102e12d28a0c098f9f2da3e32dd848f05d2ffa55ea737f8cf71b5697116ee2393d155b39358d8761da64efea7db7102a820fd0bce6cd73bd18 0xa21e519d2d0212a81eb244ac43869cd9e31943069ade07741c57c986fefeef94e0141556def14e1603e2c6d0f4a6cfcafe7e94976fc8727bafb68e1276b502ed448a95a2a169fc67ebad33aacff16c76cf671c902f6579c8077a373ae8c851662d6086712580dcc571beceb05a81d7b57881380afba501ff34d222a5cebad843e496c7472ed22743c93e9b92592f06de7256cb9662de5fd5f05d4fddf63a5a2d41128f2e6d3ee2adf086045944bf152ff807592e122a862d96 pPrime07 (by decide +kernel)
  have h1 : Nat.Prime 0x14811b4caff5d06c45ad12cd61422beb47b90a44dcdfc5c7b08550986da0b7835bb64a6b7497e57903b7a0abafeeff6f4b7612bf966cfded0aa2307306aac0fc4bb6a7ff36e44129406c848e723af1c9cb2fd6856d5e8f7e973f13ffee8b56a2b1ab3ea26c9c8ed6db3f5d286185ab2e5931b0734d7a4a03e8fa5e535bb5833b9df16cbe648e11f0f6b79cdf1a74f48cd32245efb8ed7bf949315553dcead1e78593385cec224c05db9bb46c2f3db864b2c0ef1bc15d35b292b25 := certify 0x14294d3e0574e44e87fdb193fb7ff6d338095f2dfe7cfcaa7fbf3af3d2cbb8604595dc34516b401013eb16439edbab394f177abeb521475907edb903953ae281bd2064c9fe52f925105ef52fcbb92c6ac476483abbbb490f141dab31584fb6306c8f0590c7fc8cbecd9a9fddf7e83e06c4394f73388ee8c5c9c74430e7d0bdb91490d54285c012194225d00142dc34fc6502a65ebe1ee770b797b269646ebbcd26fedad8f65c4791a50b4b5d9be7c78d50317138c2e4796c97e92 0x572fdecdf16fed4ef2e640dd21432d1640a3b3d4d247215088ee3d4c824e6fcc7dd20c94d2c380bf17023cf87bff929538df5f9752ffa1af2a044aaac432150992341fb37452929249c139ea170eb4a86ace7410be45e820cf018501ea8410d8aa4d5f037b81a02f15aa00645f49df3867c0c70a13aa152e3a0e5a30fd2c0ea83e56fe37a59c4f122a370fbaaa1f9ccab8196d1f3885bdbd358959b44ca942b73ca1b6777e1b70867076105feec6de1395dad40401694ab33c57 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x62ff57ce418ed24ac0679ec799937c0bf64965947a6866e82043a91ff14bf60636cc1f4eceed5fec45f293bced6de94558561285024639fc775711eb5c306bc21d8de31c35060a9b2b0befffbf8497624902f7bc340c8ccf323c8c8fabb94fa742077a5cf6fcce2e3ea14d93cf2fd4760f4b56f8c4c765c7e6930bfb6533cd915b738788b5a963f812d6a7286b9fc102bc69e5bfa20b98bf1ceedd67f40a35da8ca63b142197632b8f7619b138f423c3038d28bce1e172af43b3ab1 := certify 0x33e61bb7c04f17c5a166005c26908e92fcd75d23cc5bfe53c419d9025ce73dca521e0e23421ada8d987ead29c4fb158a7bf8d3abc2d374bdf9f359887e162e1f8ebc471bda3f108c6de8e400736b76d4d9b096b9d54ac5d3bbc416e512a6b8c7e17747e94b3ae1d4765bb26a24cc9cf0cc8f6a85eb2a49385412c3aa24b9b4e58de1a6596d02a1ae9649fd983eeb6bbf75aa3ce1f70780369f880903cf9279d3674b8437623ab80677aa7e8d5e66d7513942c8e826a7b26192dcc 0x58d1671c9242c1abbab0c2e3ef5bae6c6dd5c495426e90a598257a0eca078feffc8d4d5e67378290c330c61f42c22c9a02b4a84298ba6c04deb8f7d94b6e09fb7a7de850d6e9ed42acc147f7315813b3b54a50d1fad684b793b08ce597afa62e766f0a67f07af44d8646c0582523279d76269f87600bbc38f8e5e6d6028a5bc29498596727da95eb9d89219ac66dd1f4f71baa3322b533c8b68b4181309e218fba7465bc1354160ad4ef9175b0521cef01dc811b99f76fa0138fac h1 (by decide +kernel)
  have h3 : Nat.Prime 0x6c4118141ad01d149dc54f30637fb67554a0e2840c9a8a0774c7fcc05dec00576b8bd57c3d66b2146dbcf26d67e1604544489ee0522cab0882bfc6284e1f32d594315788a83b4b390d625dc0b97d0d4a09b6aec65d2a7939d1ff15f45ad7e6b596f217e50be3c78b0a3d4cc37e1bfce2a989e39494cacc8c8f2b779fe989001d6f0503982aa9608c2be976dc9abaab00b4e369b52a0bc3d05c1a45896575267c3156379e62617e1234f48b3e269ae60f75c5b1fdf66043aa01e2189ff5 := certify 0x6acfac7f66cf1ba7d25d864591dce55866930a0a01b569216e7934889c661b998be24f1cfe2822a11708bcd7e09d69ad525c7ce0c80e19f42b2b2cb16c71bc639b5d19ec4fe29aff956ee6582fa445514a3189bfe41a571dbfb81fae5a7c1518d8d0e7eaa561146d0d4d1c0490187d0775d7d4d26b1b8783e84f071dbbd0a62426199413001a571d400f81d1035046ee2dd833e618843162a80ef5b8251bd501a4bf16604e60ee262e0e44d5b7aeb62a45c265199b9d15f4e50335cc6c 0x328f0ccf6dae81da9202b96d262c9ccc831b055a34b7e585fe3b554b65d6359f5f0d1a0421c9d1cf33d0aa304f3688e6031176a6cd21f9483208b6040810e4f0f94ab94765419b82597599da760ce05c269b6fb9956eafd5d5fbe8969a99bf4658a87c1dc1e3c2e5e80eb69ada43cdb827feba424f91f87f4820f65569fa891782dec053b8c166885b9f874e91f09a9e9157716f7624089415f9c95303e92b430cd5101bd0cb2dd5f591bb3e3c510a1eeda9d7cc2637540cfcc0a4a45e h2 (by decide +kernel)
  have h4 : Nat.Prime 0xa9c550346ff96034fd3b9ffc287d380e3e97b27a0726d192f25778fd154f25662276192e79b21d1aa0d661dff6456bdd302ff02eb9cb629049c5727ab87d02c5f0546da082320429220f97f15797aa221b0ce4224aebf69ea1de50a824886a0ee405f48008e01b1cf0553dee16588330d5a05035087a5436e61d7fc29aae9965587dd2b26835330a24d3a0ccc77a1083f5d68c87bc97ceecd51c5c9c82c609a06acf6c22bf29140b3564f5fd315e8c4e68746c585b651c27eb4f74f6102333055721 := certify 0x7b3c48ba34cc0bcddf1e9710a70f918b2a51b06e47f75bfeb8e4a4528ea897f0d5aeb3532913b7f27abd5c6e136bdec33005a23c6361d92f73857632d5aaf5cc590a84bce3417c0e1ead4716ee6705c238d7808ead5ad8b22acfa0c29795209eb463331e5a3f1392cf6217ac45ac68fdf98810fa37a7d7a3e698e9cdef36a0445ee04e421c78de54ee8b06dd96d60f232ff5245dde5765c69755194f1a8231bc35289bb63ea3d804bc373049f56f5955e9a89e4a9011b75920f2d73a9d53667d02ed 0x702eb88ddaf9ae0711b49d67981f3c6b81c9249533ee5003c0e7604dc3ae0035c5402232c695a650c30d6be60cf31ef273106720633454bf8be7e4f4caabbc82f6254d5a90d1b8dc8eb2d4d804f013e2ae8fb03c08b30a455adc00cd435f56c96755932c99571552d2f7c33df6127a5c5290421c806be1ba68a23db377caaf8834eabcb4dd9bdb45e69be7a8b0bed7e061f010fcfaf885d2faff342cafad8fd145707c8c4302539a248fb837f4b416d2d33da8def65c3274958288c543f3973b255e h3 (by decide +kernel)
  have h5 : Nat.Prime 0x52bbc08af009281a5fc579d3fb059fd7f6a6f67ebc905534a3f7de013eadf331461b5c66125bcc2741616a231600c92e32cbdf123a7d33b30fadc9d763d329176a2fcb7b280fe484617d7db3d5129a30c0cfa91677beb33c1160a61698017c99fd89540afbf4eafda71c73eaea271f8a0aadfa88d8a7d6cee3147f413bb2cf5eaadc1c52e3ae0eb09448e1d9b44fb06335c1d5a00c944e621fb38a7ffa767c2eb4f0943af4c12c26c0406f540b68d5688c92a0da6ed83a2f8466511e53ceedaa08c25606b9e1f := certify 0x2ae9383289be3d793bcfa4f3af484b3d12dd41b82dbf24529ed2d60a3c97e7306b1c9922a4178affd6853ff65353893cf32865ab80e009125ce0eaed84a5c4e003db519450e112cd5b4f4c8ad78f81996686f2eb8a097d2eb5df4da8f62a26da76146aa425693121248eae335fa26288776bc31e1b5d8bfad88ee978c919ab7661df04c75f17ac099a1541648cafe19665d81fa8bb2d3c25b490ad9c9fff6f0240206d177e0ef86b9d96fb9ef3f5c926fe418bbb76ef53799da8e841d51c10b7a2dc6344b8618 0x3827d904d31ed7f7748ba61adc7f278e2f4bd6457ade9cc755bbc0ce62bab0728dcd6519e25ddf175f0c0a44fb39c42f769c6b0def4f98ad17db64884e58703b9d590f43cfd1469f7c55ac4a4feddc3eea46c97d78a19eff461fe14d29a7df666c6c3bc7d4b376aa7f2fccf9aa325232324d6f99d7e52c2be330c6960d65eb11711b145907c7738c7d5da74ae1376c7b8808ee9b0cd04e11da0697fa9cad74fb9327882ac8c359191346b955a2dfd37bf013436450c013330f58fb4274d0874358885dd512790 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x7931070b859d69bea24a457584b53d255a4e9313a6376cd01c301633d2d0cf3d2db2145984e4780d80c5b279653b26b2ac68a3c3b3ad66bb4bf792aa833a51314c8c031167af47bdeaced3226d1e3fdd6a7030afe968588cfd74934b18aa2d8592642a1ecedf6f2481709025611c90c26dda4c60c765861cd5b0cb7fcc268b5f5afe13aca852bb3e41b559ec35b62d73f28ec7c7537f8d146c6b0c146874c5d85d86b660059efb72fbb91612ee6f49ea402d270c2df62968273d16e8aeae973bbbd9c8c0f58e071 := certify 0x2cd0aafbd90ce4c93012b607b1cde89e389ab2cd3f75c497247bbcf083da1b054c5787fe7f73e24c07d68079071d1ef14ab91b103454bc021139a8db5f16e34986760b19e9cd0246561e21a1e3604dff01934ebc45c6da9721ca48d876f3c0821035b0815c87860c2b6f28f098cb1dd72d297f7df5f586ac23e139da8204108c7f1754893d8077fd6a7172a4cefee839123c55ffb3ee28b703d1a2b92600208d34eaf6ff070d9472357055f0d1f8ee0a058fcefa38bb18093d0822e6d7560e947626fffe19bc7a 0x5870c55d77cfa5fff9d974b23f8810c4985cef7f7d0f0a5c22ea161d99a5a7ff32cd7d8dd3b00a7aa7245ecccc39fab67afded366f8d0c9b16a11113c7fb15fc5829861ca914b07d543d484ec16de4e4fc0b48ea8b81f6665b492e2467d0454e6bbd72775b290bc7feb339b502b861d94544e1114b2a38f38151cfe3eb839e929728e5a4dada8e78017b15725b4d36c8fb3d7c708f92768e79c4d7a01d7f082d487e3bad893986f213089c3a4ec3bd4c1f2f9c76be13d4f8b07aaa09a2cc78e73dec087dd6691f6 h5 (by decide +kernel)
  exact certify 0x2730dcd8d5b2e2595cd30f76d02da4d772a6523c3430acaec05783a59cf361e1326fb728da2550be4bf05bbc00625ac8e1fa7fc5704346af1832d6e577d6d6c06549c50b10fa48f098e5f620595257063546f7c0784d77d59f05b42066343508178a90eb47091ca37e62eb56e3f71ea98f346dcf5dfee885a64bb1eaa756c8990dcddca25b6d7869f52e250d5f6afac85a6fae1e3517ba7e5bb968c5e77961bc5569875f801b43f7c3b772a46ed702e4c6e46e785a146346dce13af63ad0ba0993e6b1df9833d3f 0x161162adcab3c6a35516ffd7e4c1a307b3ae115b0f2687e3faf68ed08486f151f0bedeecc6d43b37e65cbb6963cc3e5a36ea7cb2930372fce6652336c57291c41af94809ec76ef4251f3d6f99cc679a1f5a9ca848f3150979bbeb37fb0766a1a1e7b8a8f570355517c3d5fed84303a240ae49db21314fa2b08cf131dc44216dc1df1b322c551a22e354429fff930e240b83087f6fb55bd4736a07442f741182ebc073e6d3d97f79d4e5ae5b8d9b5c6d99633c608370bd4350ff8fde63dde05a0af7bf9de85cdf63a h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime09 : Nat.Prime 0x3ed21bc1131ae4fd2b85b37c198493fa351ff9e131b952b3535ab3b5cad27286f5d47d0b15f8efec058abf2de059bc96d7988ba30a29d67b68c2fdd1313fb259a2dc1b0fbaee5b2763f329a66700eb167db2defc2a36269ef89152c26ddf59d58239cd1008e9adaa422ebc435dbe71f72b2703b62c483f8009c758658ff34e11707c431fd19dfeb106821d9b70844ea1b4eca928f6f2426430c54fc1848379fddc47308403ac5d0e65cee16b25a686acb3498863f15182a31749049308bc886083d97ae81388ea3708060e5b2bd97bb98d570f4e77d1bed1 := by
  have h0 : Nat.Prime 0x977d48ce6704c42e4adcd6d2e5e28c6eb0e237d88fc54804233c1bc0c785030c791e996fe61d9610e0f71f17be89f05f5782ccb4a098c06a1ef577552408e57d9faf03d5c19b19ad658287eb0865cfd4c50c3cdbe3c26eb03cd1b81dded4b8e6f6fd34a44e81b9d5a7cbd6daa574cf22bbc61171ac8cf0cc4551c1ac6b9656fe28e7268b77990f6db24ae63c0541f56f2d167dea4cbf88f71e102fa58c9970fb8aa1c9aa314222f86199d713db4e91b65ba88cb37494b82016315681470f7ac89fe813dcbb83d0a1 := certify 0x26547aa1b4c6a8b7dd4b545f05392e6970cf017e412d10638cb45454cc605e6c04a7759d5ceb49425c8459982e0d4b1f4918e6f561dc3098e8c6c93f2db8fdf09af5f7aaed6f17428e4840906043fc3b7970d93a86e7dd1352453db2600ed67f088284efd289cc366d5d63c92fef0066565819cb88359e6b9ea4b5f8bebf84d939ff8ffc4ab4be01b4bfc3f91d45d475acb34959765224717c346733dd1a81ced0ecfbf65675c0d4163cfbf1e68b82f1d3882f23ee73ded76d2617d4ebf79755c69c45980eb12fee 0x892ab62845a6231f5f4edf06ea60ce2835d4e9d871d46daa922546d1aef18cb6d418113892693861526059d09dce37b5355fe0901fa582edb10a5d05a03bbc5b36c64042c2aee86ae472a49844e7d0eee86e74f5051ea131c46e305cc05d7b783a360d9be766373591c2f05d6b4369c5cb511a4b6457d8ed65a6f5c0877cb223c4146923d2f6d27bb4309028bbe2c0440bc1eff34df4090628b6e1743f7827c3a22abbd82496089067a8e79d0c4d584d2eaf7f4707861e0969838b9f61ffbb2d736cd49f2281fad0 pPrime08 (by decide +kernel)
  have h1 : Nat.Prime 0x4abf00fc57348a0c175016beef0d57ea5da69e2e0a7007188aa298718e71d1111782e915063a791b33ffee8767336f6a0addb9a0df7d5e705c667d713257a3bb8bda0a946816d71b5e25f7b02794bc1bab7999c73ed0df3d55023a283d02557b75bdcf0955ad0cfc1803c6e5f57abf00ba16e05c0b7c750fe235aca5a2dfd5d5d022ecbf4760e9d05828e32a4a157167afadb446a0d5fb9d4b11bf6b09137b95aa90e2a82b7c9e5fc32e9fdcc0faa769feac1728b4cc753390a91c7e6378dae9711d17d3e5f69105f2d := certify 0x3c7447a7493378bd54d44715c2e85dbfec330f08c24e90c7bc789d937147b350fa1efed2032cc5227d2d1c5b6ec9ce8c0c615a92dd07c880aab1226e07526d8f4dee1415e78c746595364d66b5292f6c4d17e0a8bb89961219b674ce5ba31813d0f156b4d87307505d9b70c407af8583a1fc2fee53c70575c8ad83a5b037eb05ebb2a1aa5ee1bb24cad75d140fd4f05e5dcd0b3151480b2d0020241cac3f702144dd224a38e9c2aeb03743bfd28084a73574bc97efb1aef94d5c910fc39185f7cd4d669d4ba58b8cddc 0x26e01d85437ee41b5781b6075483a04d6f853f03f29273e9aac2bc698dfef48258b2384893104d1ab7f2cbf5d6bb3b7d4cd10be461386a3e83936fbb273d5bd5ba1e5cd1c1588dc4b0f9f23b85da36a18430aac5648c92bb3c8ba3563c7a0c876ac4ac605a4c7a3a7709f5590e8a2dcb72325d9d2ed2a2b8d1b9b349e2b4554f8c67169af3357a4a9d94877c63349b5ebb1291017f6ebb378dcce205dffb5192fdec74b62315af83f85a03d8eb5500f8259e85797bfc7a2db9795ed410e22c90438a77bbc1764b80500 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x4cbd3bcf91b9d1306cd939f23366277ffdf8e50acdb846d0faa8f1592999aaffb7aee733153e7d40e5316410247c6705133ae6298122f2ba84653b0e7c8ac8f9b6933177a0235f04b97723dc6a8aebe5ba5a9e5876662a09342c02dc3aaecae9fa00083419e66f79a123bf214aaf337a1e3d3f9bcfeef7e3113c0faa261842bdab09d03fe0ebbdd9806f4d9761b098fdc0709b2aba736b019e386bfc1eb231b56043156e3d3e6791a9db70f9bc75b20a38be5f052c53599956b31baf43e286cb235e34f808719554b237edfd := certify 0x3e5b2bc2606a27d3c2badcb3c5ff605311a846f667694c84b2591ec651fabb83cae285ed482a7ad006501ae790fd3e4948a8ec833aa6bf69f048bdb1b361a8569e5af051214cdab4f92edf290092687408785560a0a51d2e302862157cd0b11fb69eb8d6ebf681b1e78e560881b033d7d7b85b2cbacf3f2edf8b7218ec3cba1ddcec8f6ac37a2f903e5203afd109b53914bc20e8efd7a639f53fb547750221631ff7f64fcf8fa9791e31a259c557287d263b8c4352cad5821cdceee9ed8cee0e3ca37d7a11544b19034b067b 0xc48431f19026c0ec4dfe0c359d3563765870b8be7bb07a710a64ff21b83573fc5082d03fc1c9a3de202b177595e348e8998327f5998aa78b3dd228bf0bf73dd7800319c7d25a34473ae4976fd536e96f4519b78b40066493e03450e01d0fe7dd419ba048da284e826e822d43d932380314706060c7caca9acab19964fb319f8d1ca2dced73ad60053d6a81c6df42c29a70e3a8791cb9217094237c08f43f4a2f9e92ae475ec4ce8fa62102620d813ae99c09f5a102ee362d406e5bed8d37e62194ef020fde276765772dd1f h1 (by decide +kernel)
  have h3 : Nat.Prime 0x432594559f82970a5f3e12b3ecf9628ffe39c86974013df6db53d32e0466759fc0b90a4cb296ad98c88b378e1fecda2470d3896450fe946333d893acacf96fda7fc0cb48ac1ef32422483f60dd398e69030f4a8d679964c80da68280b358f18cbac0072d96a9a606ee9b15a6ef7ad3d2d3c88cb9a5f35529a1af5ffcf5314c30d8f0d2d926b4205dd14eb35fc29487036902bb050cef20260f39666063e1cf53cd3492d03d45e14700ca7ca922fe72d23eb6c3868605da645ce895a856083367fd34552bbd35c1197d36f1d837 := certify 0xae456fca316b7650a90d537e2d5bf817170e5ed0bf539041d72bfa4dddf3ec9486fe0916c28d403d524b6057e40c4ecbf116b7a89987c6c0a7404cae0a039e9f3f408b0817c7844fe939da888c3a204368d8e6f48a57089ea4cd4b2fb2662f551c584fd3ccf662e36a845207da9e2116531ba857c861dc0f11b9cc87991a27cc28e57608699be5bbc490d09c99758b898ac6bf087500ed8f9dfb7dd5da6b79107b2478472ae534889ce36946fb1c4c89cee2919d4b4de734cf8d855a325eac22fd6a9201edb2362ec136274e9 0x1773346a1e55072953100339e6cdf7aed33cc675d3ee9cd3bb96d32ef793820b7333a6e1eeec6526e9e896d2d1a6da7f26dc77d6af904af05d6d6c71173887f969fc3d1723059a9fe3eea3179d5bd35210707b648f6acc747f775c60ee900561b1cb2c479a32ce94c333b93f33e36d943440c9cac9ddc51b96042839a123e391dae5a5c71be21c72ead1c9ff30abec158c63168a05c436263ebb7f673d064dae8bc96126b3bfdfb8376bbb3f225d246694c94f047480c159c9668bed2628d43619f284adb8cd14297d3624c8ff h2 (by decide +kernel)
  have h4 : Nat.Prime 0x4d9e8175ff1dc31b208c5a549e3789fad6ac8d8e9e479e8098afeaded09a7e25cccb7b67f529d4fa4d8bdea7d6e3250152b5a92461a19fd82f387c014b0b0a5a0d1682fa236eb7c266a0c399b93a70cc09bfc6fc5811e1c19d7ee268a6d344e90b1d81c07a85bac2354833ebc0e227fe4c0de78c16cd59b9ca992bcdd787a6d842e4b6d575e54835eedb08e245401b60f0ff3387cf127fe27fa8c0071afdf5b1f3c059394a3a49825774acbdfe39f1a1fc3de4d5e7befd3785bbe13a83645c1ca037ba3f5ef628115f4e0272d1299c980b7f := certify 0x309b61230fc55c78bfe768495104444a63287cb629e10f868f411ff7ffc297c6fc8654a026ed1b5fcd8983d0e3c28047e0fb8a81265f1d8bf29f53480e870e4edc52a07192f1c63d0ae5fa9eeeab7deb5dac8a97ecdc147f6934acefb833c1b2024ef1f3818eb4d3464e41be197cb29a0bd31e45f6c01af9783c35ed02bab9e003b74ffd99ceaed035271bf038af98570ae14ac439548ea15580807fdde2ee723ae284508c183890366a61381e371999375fb91034d7be0515feec05344d3f1d6495dd859e76db4c4d08715122923e95b5ae 0x4c27897997df6184177f14490e9197537a773d546e5cca6fce2c189af86a16a9a6cd4b91b502fbf1b941ba5d14a31a81d81061444c37291ef80c2d02b72dc9d9386d445bb4f502f436ba373c71ff3bba55b5eaa08b24f82449ab52568d3760585d85b28474fd2b44d7d06660e344c48d9a07daccd701e11252fed34b04a474b3f9a8b62da32e855f11e26bf5be620ed1705e8ef878ba6ee0d5536e6b5bca0cef981aaf606aa034a7b20350d4d7343107b4b9fc800e4d0cf96ee9764f1396b93185633d7f86838bf542bb13bbbcdccd49edc8 h3 (by decide +kernel)
  have h5 : Nat.Prime 0xb0800e2270bd8d480f6326e7aa460aa183671f63edaa9b4c2b3305f3ea194e19b45033fdc45bbf6bab95adad67834285a233553dda81a599766050fa70c47aea0502d0950bd2239aed9e50c7ee5203bdf7ab365a8fc3a97a64422696385929126c6678abce9b574cdd6874a6b5c08593d213a93bb55b511b43c6b128dee905f1dc8e6174d531f108f1a7dfb3a5099c5457af5e21b41ad860b834f220a596c61866ad1c412376ef86f17166875d1aa900582f5f9b921e6f6fe7030b82a54bed6031b5d615c11477790b45bf201644f11ff69243b := certify 0x5af234c58c8c216e88f826c6c75796b15192e2bf7497062265e383e8d8be5a8a6dff34c1cfc18fe70b265b8ad2c3bcf066e10a1c2df948f3b3f70c12f4cf7cd3712a3bf639efc78a610eca8821dd672c16a0c79b8bd2fc11bb2d2f72f74bc8d2b64aec13c3d3f4b597633601a2bbdc1aaf51ccdf2356e13dd016441251d768dc69d794109fb60a69aa32d342bc6e7de8f954409b2f14a3465d8d19a15221a74d4b5dafde9e4a42868fb81caea4eaf476ded61150f731de138c5d44b2bb646c3421a565ac07c1aa2bfe3cd5548eb31cce36f2b8f 0x89794f1b3be0f865ec4c19fb3d3b26425e809dd0fa3c40739434edb2df55146c21006b2e978a4c561b7b2a12de9c26a8cbc36461713f19db20f5c6548d62da7c436ef8968e5fa4d2ae7a0f51c8efb529bb8b90e280f68841d89c4fabda0007b9887056b39b3a67e17263faf321b281e42f07fdd249edac79f0fae6c834068167aed0133c5aeabe0af145dc615deba087217102d36abb1050bcc4067220b5bc1193f2aa58f78c1e38faa65d9eded9b194e4769ee3626a3f52b6229c2852b718d5669646496fda865e59b9dc8cc104a515f19a0e8 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x691ca037572eac524579a4c8f37b1c6815f5ebb86095749f7fc197c6c3778bc206688e4b700ef428316e01f919af3ee4f6f53342fe99a9ccd0c0676ec0d5a9944e67ea59e6c9614d9edecee43a916e94103a58a7989d88918522014551c6066a434e4ebecda8749053f730f6f9e87be6ddea51b2f99f66d2784afc83274ca7956ab19b6a24ee059f40d470112fd35030372dee4565d5dd65ee9ccd2a1c831964aeeae2206e06a1aa7785add36f930e864dbf987cb72760b8446f60046437e906fe775aea2c8e3fa9191dc5e47295a7b225c0ac544aabc3 := certify 0x4ae1a514095e59b40905a98dcc7c255f148ff51b666cb016ebf89a421abefc11de557871cd3ccded53fc218fc9a746d6ea65fd3cecc4166e0d5f59a1099c4e5fe0a5d4ccff4e192d279791acaf6be01f749e3f546fc062ab9f47544613d0dcc62c74c4353b65790c2bf3b3229e2d585e4807ad42af1fa3bffce1b3830e3571daad3628450347840fa052b13a25c8480358fccf02b4d6b2e073bf3c51176624ebf8a60ef61cd45730797ca376f4e95a6addec8da14833c7ff272ee9ab3591b573ba5fa332f39ce940d60dde0f798370d88ec71afe245e95 0x23fd3dcea8221cdb4083daf2d17f5de2143c39273e04475b1e45bbd8d6fdbcc0558852fb254df04e5dd0f9a7525a5401d7bf5d40f7c0e86bc80832ceb431a2e0324b7334b135910f855af1e0779795f9fe314dd9da5fe217489dbe52f8fd89b64243b3b92a102731a5aa8d60c30289afdd2fffeef9dc86b5cf0c7661b34ec9aaeda4120c9745ac9c97a512a1c2b5697e04c84a1104d4db5b6fca501b0a30288287eacf0f66e776d5707283285fc254adfb1249640db33ae97e3151ae6628f9ec76b021b8cc444d0710fff73c96af3b4792c766753405d9 h5 (by decide +kernel)
  exact certify 0xa8caf8a7583c4ecab12720ccaa4b3fe916fea7728bc120cb376d239b276be529863f22f29bf2aa2cc6ffc6d458d7ddd042c8293408225b8350dc2d710c8d39c0387d04b0ac5357daea5abe0680dbab15c660162f0c3348889dcd9505e15678a07b503f53ff6ec2ca17f45d141dc74da1182ea80809ebaece8873e33d4e5b96a083f6a5eaf1b39fa15130a8f4edad3c0a569aeed449e8320d3700964b5438d454c1abb57ff2ef581f0304d4835c4ed8ddca38781fdf2ba4dfa21a0e19baed1cd7d7affd0e113614fd3ea52097e111b594c993741ef0e52a0 0x2f6c64590120478a8661f63e054ff646e42d881fcdec05a4a61d672f3eee9de238211b74e8711ab215b5ab37360e2d995ef415e52ed2fe4f6b10a21a0cde3043e17ff4856541bc09c2f04fd98a5522de010b84e0291bed5b4468e5a426f29ee6714e6d9493b1604f88d67ed4dce22e185d77651bf7593e7f2596c0c103ea7e770bc9de01c87ffcc7e99c753b6cbc4a14b1cc9b95ebc59adf9287894cd65cd9a900ff5a3970c5e9d04db043eadffc52a2f8829ac3114e7aa742eb28602d8b9eb9d1506181203f20d662c138e5e1e1e783c024d7b74a475ca h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime10 : Nat.Prime 0x46a34d03cc52d1f7461a41a2923749d0b4574566e750eb35b249b355981bd8d47f11d21237cdca545df3b3e2d79553f4d46fa75cfe2604b5e524ed2dec2fba4242a9533b3c22c1a4d18807c65d7f79814b873abd5021ff204070e37533550876b8bf372575dd7183fc8de086d61821dbbf7d75a5923b9f3c442aeeaf137b605bb6edd944b84f3436f4965117e6e657eb6f15393940280ab2b70d872aae8aec58edd5f6c98a41fa0f4867d73d113ac652758fb0f02799e78f0ba13d9d81d881fab538553f61912f1b631247df90bcb1165024fbf4fe27e3708bd5959bd0527b6f5949d007b28bdc9fa3448d445 := by
  have h0 : Nat.Prime 0x2aedb3d73ffe30dac0edad569db008decaad89d152ea93f36ac5cb2e0a492f23199ce432c353cc7359098004697f524f53f3cdebb9c1f700f4e6bf52239776f020ba48be0fcd416a3adcfa46260330a5ae856b407118610441fbce7dbcf4d07356ad5f9125172f1c8899cfc648cbce71201013903acf2c8baef2cc559acb024f45df117b4750e2ab5cb4d2014b62cf84a95bd67c9b1f3bbfd2df1557670689bc0df84f76f7658c5bfad862e9df435ea35dc78304298a2347b3e4e11ec6fee670ce2f972544381bc521109ed075b8f42d76853c3db7a309a3b7b := certify 0x10c19525415072092335ade12cb8e1f8034739f242e64b2e5dc9a15a67a36d341caa8e4afef89ffb53d041ab7f80dce25b7a4999846d5aa45241a181e01098239c92390e7fca3cd343ac330a5b75921b52e4cb7bc9ec34d48442f145600d6b707f8758f30ead017d4d0ae59e72e545f7a389a7a41d3b45d95931440ddd5acbdcd471edd21669291653cdf1ca23b961853c71194e3498627388c2f0022aafdb7be9ea2c3c389d8f9fa69ef4236ef557a5f1a5585c40249c82083708d0dd4e9854f8985a486ea838820bcec9c53abc022be965ea2ad3217c696cd 0x80e1e7afe0add98edd35cdefdd43e8a0629bda5a8da4e6242da27de8d2b8e30d6f53e08bf30d7e859c1bd898f51abc29eb07291c1e9fcbec621c50f6f4040676804299f244337920df7ca25419042242363cdcae1d9db2799f8b1fe7b574ba968f01a91690258610a252fa44f3f9d5e605e505bb1df2f7589d6361c3570885588e1af58e61baf8e7fcfbe44b400c998877a24f37971d666bc323b72f7db35f1222ca44dd50ba18fdf98439764442e3e4761b3f58200f7c679d329abe151e25f19d0893b782593346df4674a38406e9f4a3a8299011ed965a52 pPrime09 (by decide +kernel)
  have h1 : Nat.Prime 0x49eb70eaf01e567f9062ef18903c182121ecde8a9933a2113e89ec9893c9051f337ca94a7739e7b19b87e15030e8d3832de43543b3ab09be7523a39f0bde61b6d2c9c66d6a2180308f924561b9f8c0947d9d77a63d71d19faaeeab9f9fd628fee7b79e89f3a70e20c4e9229f3b34c356dd9c94fa30f6be85c1fc588fd4b8f9bc1665c8fd88f906d23558174a7378c39029aa76f379a66f9e550709719681dee4b17efcab936e3b1d807d239f257ce5db1a461cb108fa7e5f67e218a1566d02970305c6ed75823ae29df8171c9119b268eb775cabfc69b792973f2d1f := certify 0xf7ad2f5852df9fd717e472542b57bddc0b7ca4d9ceb15f119940b08c9688b1a349e2f99fd30cd46e7c3a1acda1f9f93f1d6bcb981c53bb3acd619b9da80aaf105c9c8cb49d6a04b3dbbe27d1eab1fddc22134571549008916c7812d12ab76fee23484148ec5c7f2134736dd7026de15c23524794d06c464b3c75126d62a511c2c0043f08f3c45cb8afa32d2d813d4e91196968b187c38cba42f358ae6186c41fac99bbe6c4f0c60bbb9b885dae3c732c5923bcc87a6da92afd7192b25172d9cd1e18dfbfc29e280ce32cb049adafcbf6785c189080e74a0722195fb 0x1edfd7b5b57ae29112bba4584ab7f5d054b11501c4dbf46a869066a7a3e959aa8fdb396e2c467ac040218e1db6b6e74ec256d29a7cd15de96059905346cbdc23e55a29a12019c5745cd7cd1d7a171eb7546d6e20d056f673e3a4fd57861f06003356ec02a8c6e15b504f0e11bd22c8b0ee436b3af1bcccaee58098e2e25c66b0276d895186bd76d832adffac27ba32a7fdf3139b7d6c1e0fef15677a25c6e6f46372abbc7348a9e64cdf91bfd662849f090827e79c1a0847f95f32663aa8d2756e8986289f6f981bf93b651496d82f392914308e0f61d65eeb2f3096 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x1ab05fbef33e141f02b3986f9063927e466db3c16e9c626dd5e2704a7eabbe3769e8ec6780d80a256235a95ba208b00e06dbbb3337a8aafea1ef241d769b04abb04f16029527a476887641c8eed34e181cf290a927834e3d7409383b1c07a4c138cd8ddfb2d6badbd8d8649e19b2676b86501f0be5ed58fa1bf394068fef38fdb056d4193dafd47b6ba6b5014e8a52cbf168704edbf6d482c388c35b134b1f8cd6370ba462794683adbe3a87fb3a5f1c5ca40451965f7050d3348c0555639606b9768b6f3c2e7578569b204bb65cb35f50743e1f63830868d96239398cf5 := certify 0x9ab99141d8ebde748df047ff081d4c702aeb6e6b650031faf63fcf5fe2b2bd080e1274db7ef023b7a692b3a23c77115a52d17a22318769a22e51502fe663284b6471795ed5af49c3e2b293877e90ceda8dc79ad17d99aa8efb6737a9f65aad4d3e49e2005070ff9d834677b7293c13b681ab48953b98a01eeca22b831d935247ef9d078f1ffafd3429f4d98cffb9a2e54a1a37432f0f80b73c6b715c0dc9fa8bd7744de67cd5a203b665e6a28ac8638dedaee8037adc67fb1c36de43c841968a602e0cdc4689b533577b5ed9dbef6333b1b836d035c0926bcef138e354a 0x80a5435e8d28cfa92e9fd8e3eda14f3a54a68b8e5fb682c7ddde177913df9f39fe672b7b5ebc11c933ba69815ba20c7baebae747c07c51a548f67a864390466ffc589eb80918b129b9c3f9e249c2eb654d601e5aba88c2168bb72444193b448464c7bff25cc947253fc68cf70e8227eb2fb31818836a64f453498c9203f8c9dea2cc2cbd4abaf848f318b651fc529a4eb16c5839d465240c11a61c952a1b02e528488c05b07e11bd5859fc2489fca854baa50470d68306a10f6a194e561e606ce9f555ded79a2f1f06598ee6fd083ee3f5ee959cd26a3ba0abd369aa48c h1 (by decide +kernel)
  have h3 : Nat.Prime 0x159237767b23c0b66da7e0b845ebed225df41142c7e9a96cfb65f1aa1559185610af1faeb41e47793bd3cd348c99a5b9b9d141be9182e1e499b9634b02e4ff166fe847062a75ecee8f817c4d0595da571449ccd810e1e1fd1c9c23af80125fd0d1f5ebbc3d68e752d9807a66d7f93058a2e2313142cc2f3af3a409d209bd24c7c12de468bfcd1a2d49477fb76049a1df5a1b1551493f58ffc48214f4a6b3b3c909fe85d23ed4e103f941a874e6f63e4f6ffd24207cb54ddf79bea6732c9cd61566555fdf8b357125c126299bbe86fc1fe2933588914a27baa29ee84f3aa9910db8fe3 := certify 0xa665cb93dd9fd44fe5f7717f2c2560bafc89babb6b5e9d3566aa1f4feebec5ca11a24a41ab95961c6124e1e31bb379c487c131b75952343d15efd4eafcfe2f94da9088bb092c4ec45ce2c859d86c59bf0e06a8cb5d3161075ecc5293475b953241e63e3561420fd0f9bcb0dd26e6c8a2cf1d7d69b75abbff769bf264fcb3bcd09b157e5eb1d8b17919c02a898545b9ad35b03196a0336f3854190e3c1469535c34c6bdaea1026d3ce4494ad0117f92df6c2ea1ff62d0c279826256e2b4351a189282bdb8a8b63bb7e0e5b9f62c5996f37b7f7d248762ff8dd4a6ebf38668caa45c39 0x13166554f3471eb3fb02734402d3b4abbb1ecf4f60dfe828b7b853d9d55aab0c285019861eb01b67d228d0c0b4fbe51882853e057c6e82730d0241aa30ceb67a1c0335dddba25e008705961eda908c5917afb1ceeba3021e0aa8e2d196dc20d0f19c76a142ef10f08f8b716a4f478be787469eee9f63ecb4c7d6ca13f1264f6a06c9ea92e04febeb07e129270b7c136c02cb2ab6e3344f64999ee4bf9a410b3f945ecd0134717833b50c45f1ff5b7a760af1eb63f8df74e9e86bc2815d4877afb9a865350e29d8f88d895e242341e7ade152ec86a1f2d3fc4e4bf806747fa83d0c0b4 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x1d9323c294fc18ab1d7f767d24fd62726a482bda4b0e3fa5c6fcd8c06c9cd2f99f87d9b40a3ab3861b22770bd7f477d30edf01df42882dace732c83e4bcbee2bc715b9c0581f060363084b67a9746005fb74deb50bc571528245a27d11db3115d09ce65f6941df86faebc1d118834964c5f1c1608c724ec0111bc10496d6b7b391ee7db3c2fac2ecb691c86c71154d1503c0ceb8638f8a2461f92cc27f7a3310238e0357bde007f9d9311472767a806da4eba92fff9b1d6eee42230e7100db630348ee6de0c5c73706d59e70858dc9869c31227c3968f44d168b99838fb89a95c5150752f := certify 0x11a940147a04631d951c0dc6435a0a08e6df4944870a252c598fe157ace9c12c969b4b86f050141b081169c6be354626acefd8967d98bd1ecd6aaf6090e802bf149a2dcc647ee542b59e081e50c2f396cb04f9b279f7a10709c019e3aa1a08222e4b2e145d6af0518116b96e042de1ee5444e69eb844fd37b8221f57ffc02ad181531f933f97583b4a3329bdb5fadd51a7285373952f96da0dabf1992b365924e77b7ff03035b3e05f1cc4374862c7d5f5a15cb3be1acd9ff4a103486cb65b009321207fa77b2c61d83f6fcc6691f68dbcbd366e1bb97d53a6055a54081277f394808b8b1 0x231c5202c4e25ba3b09011038106b550ecec995f809d3284e5bf235947be8597f39e5774b140531dd7b5b4a2e87d4cc3f260d56f4fa45fc124046842e03f401e68c69ab97aded859325a5bd3d36ff22441a8280bab7bbdc230d05371ac6bf8423e83a5d06cd4f8e531bf5f87c1d7590770bd912276d92e94a3faa4229bfa27036db55c050fb4e76aef337cdb847ab9d692e65ae9da84fa311101190a5131380fb070e82e6cfab48b20427a1a02ea445cd3af6c671b043d8a5a1e477f93e7d43e740d1bd141b9dc578f7077173078de0eee618ab518971e17a680789b88007659dbd87999 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x1278df1c65e3007e9c3ffbaf1857a772f0443a85ebb1a8f694207937aa567a9c2049c245ea5367f00a9a539d99360e75dfb33ed8befe5128cb94605cabdebe2ad4388d72f6336ff9a5b1669e02db31116d33361153796947edd3df5a0cc14026a1974aa538a005fa7c8c34db25c45afe347edaaefb602947a37c11bdf660be5016a198a3af40d0fb89ab44ce3883571c01fb71eac079835bed6df7d0dd5fa54924e8db269418a87ef3395b903e3429226f67079129ea94f8531f62e5412aad92690bfa0aa4ce0689357c47973c8f1f73dad2538a8b2cbb8a1cdbf156a7f8fcbc66ac2d0747ed8bd76f3 := certify 0x10311dcc3e2cddda5007987cea79db0525c7a0679f50eb9b32e4397f3eaa25f8ecbd1d8555b08acc8630b9991cd9270c734946dce02d0ac57544b0bd5dc5c8893940539f957b4676aef6fa3394dc07ddb122a6679c1066d89f138756495812af1a067b37586ddabc61deb58fde942b47a32769f1c9011e40a7611abba6f1ea05a5a3a811e0e3da2fbd502a1f0a4335e8fe37159b805a6df23622bb483319f1b4224d8d244f9cc62414d8beab18f869099b672716b513a841eb69b8d194324a114b6a748cc23ce27a77fe06dab9bd4b3fed71fc21269eecd290491726a33c76b28fbeb8188f70b08626c 0xccf0e4cca82e8f3e0e3275322280b93ee247d8dfe2c1545af50c0081e8c72534160a1ab6fae4cb033503ac0844f84a5943032c022d0631d64b8e0023b2c1f6416c8f48d77f2f148888829ab2cfdd524ac5bfd773bb6de2e51b805985c29ec2eef0c02598a8ff9efc75945051440d185646eaf12ec7d6dfa8af6f773c5f3c522697db097156e3b794975b46c6d94335cf9c648e056d16cfa590e6d8cbd095c9912a8808bf1940df71286b81d3d9cf3c4bcd1f14fc2c5d6ab5bbab893235d03fca4c5fdbc8c79a0f7f4afa32548555b0b18d3969cd4f1604d21bcc808e67fe0eefe40555c8f1f5a77264 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x544779f190dbb241a8e3ec4edf0febfc68374b03035a92e503d4290df92a8f685350865efd1c8a3730601d7f0b06a1f9cca1cebce768524a20d4f7a6d02843a36842055c834aaee303f96430ed080fdf8239a6af0cd9f0582d16ab0ada31b4b041424491d25a1b46d83fb127dc4fdf27cf82c5be5baf7835ecd599ca8056086ebcb7f4ed0eb1fed65b26c5e3b6cbd947c52de5f08f50a6f44728fc29219829c45fb2164ecce0ec4d492a2af419e77580edb463c79d353d61f7adea652722de133ca98e95d3d1fdacbaa78e378bd67a2ac4c7c5bd315303755ec40925b6a8d734535672193417ab499063 := certify 0x1b4afc92eaf0d2db4ce8326ae8fadea57136c0d4545516e661c26ff90a58c8e9d127d0dcb2d08aaf9da13427150e3dfbccc09a3a87b761fa374791739b9504389d61e8c64d59b0d8b518ef85389772eac18a1a85dfa159a442f71a9ca744c0c65b5c432fbec3990fb8e87aa414d1aace13a1f2637e5065903c401eaec0df7f3362aad602a77d7884cdbdfefd91de5e6858a0174b99cbc547b48911d44e42d595965348bb1167bf30466f0fcb9e90586a5004e9a6edb9156e27c344fb12be50d889d502e0f5e9050cc39ef06590e538fbbbfe2891ea03abaa50c645668b0a47dc36c7db5b402e5dbd1e71 0x13e935572d5b2d94f7f8eff7482f1d01603769719dafdf4c4d0b870d2eb899914b7a6db83779744b40d8d6964a726c881908b426ea8288e50d1946d81d9f06333e6146dd746ddd92136331999eb34cdb002d9d58df4d4ef2e69800151ded25020efa1294e11a86902a338867b81445c566e22a7e6cc8bd97734cc72de2ddd12ab291e62fa43db980c5cd021443dd203c7d875c19ccafe517eca0169bf458c94a2eac4032a9cbf8d0624b3a10658547824955ee8fc957a8dcc9eda0491ce39a113d25893da7b203508ad94a11da5bca003d93074d124114aa432a5ede7d75f43b2b5da726046aa2d55dcd h5 (by decide +kernel)
  exact certify 0x2a1848b0bfc87228b51365eb7acb4096c781c80d3d459ad5030fbf8573f452bfead9ade757dad29538dad7b1eb73b4d9dd46bfbb926af736381955d9ca45f479b2c16d3d267f20f9fd067042ee74e6bb37755566040de34091ffcaf7f02092aea3ec5d3ccc51633e9e0f45656779f32ea2cb34335f7a69946a9f54f81ae344ce1013529502cf5a032bc6119237d594686cf951d80970650545c92d43dab53626852cde03a767602dbf0f23186f93ad86849ef56bdfe084039ba7901deb6ec5ba103754a624b1d0f0111760c53ceffce4794578cf2fd471e4e0015928384e35e7163d8104eba7e7c3726537d73 0x12969624515c6349a252a2c87a71779a8cc4180847a71cc0fcaea6167ed3aa3de2d8b6d50ceaa1adb3e90ea5a0fd26d47685b18dfedf7b9e04484c87021de62bbf397fcbbda43fa2cf5d0c39e0b5fe40673ee0c9fef50a9fb50716ce688c59aaaf8adbc428f87593d8115b7f2bac1229b9883f6b62fc47e0f18dd221deed5bd21bc758a96b301942beee4f006d85a845b7c7970323e7f60067c799ce25d06cfc080fa7718d2d8552890606020efba8622aca4dc1b4986816cbb29de7d9d97a2f5c5f3190d4ab192232c0f1be1c6112d53a90ce51d56ffcde807898fa4d7564d3f4be50c362e0dd404eb9a87a9 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime11 : Nat.Prime 0x1a869aee6c1ae4da47a315ff286a3878eb1a86e1b51b75bb44b3f37af9086cadf52ef609a256a16f76e27c28defa46c1c4b649ca98a12fdda50f78c00433ff853e578800ea97855d9b4b53cc708ca8a473de1aa205eaf7872fe642cc8d0339392a0c4055a1aa484e5b5cf2955be8fc2dda9584468beaace8c2ad477c307213771b7cc4c5acb54a2aa4918efbc309efd31e5032ef6d31dd3f2b6155bbbf21965bece50e4a2b08ff89011fa2ce54e45fc919b33f49ae8b70398bfa8d42c6096610d4196dfce714c25009dc097b83ee549df0f8bed0dcd45b8888544777d562747bad5446541def39b71dfbec9585fd1afa90f4900993a38f90eb0313c057da40b436ccd := by
  have h0 : Nat.Prime 0x58e6a57d37b67ba0648a2b7aca64f53659f795a8723f2705a4522163495f8bf3efac3d924d9b4f140dfe25f50db23f99b11c4572591b790dac5369403bb0513a44457a701cbefe159e746348f6cbdebb693e413d2249c946671a1344108a9496eaa327377546a24d4c69cf03b2927f1cc00fb58050fa69b439dabc68ae1025fe1f80e44c36be95cb99ca386fec6cd4680fbb5a45f2523724490159403d379f7eb25160a4f934fdebde4b45ebf1d4cd1be93b1ceddc963e9d31c83ca80662798cb4eaeab3a7bb92609fa64aefc212f8ee5af76e380532bda65082483772e227360bc2f301246a845956cb455ecc9c7 := certify 0x680a33fac05300a681c7441b6f01b59712875ebebe8b8663c7eaf950dd5c9d230e872a52f95702a3cd93baff3f2fbc41df2cf5b40779f52e70e0ba8f54c6ea1ce55a785215006cccc1c6e33f33b42cfc25ec578c88cef1f09333b1ed90347ec6e5f2db8824f2bad0bdf97f9eafafc334afffbaa9ce0c2fe8b431d1708036806f6a12b69409cb24744aa337ac6d88865612e591538fa19dc9385c716d7c07a96251ea3c0d3e7986a10a6261c9d9eda6d3efd3d46cd8bae789d3534b6945b708b5868f41c94ff2e53cefb98a06ad1616c321f6922153e6175e9c3eee51a7a08fa18e2f8399912458b0b0df7c20b91d 0x1ed2f4770c3205e566120c678bb3d019bc30681dd7bb4ce2086963e7a117b3da0345faf4a4a2372bd0e31c235a2934a9b9e8a7063419a4fbb6221e3882b688068eeae0e486fa845552e8eface01c2f309c536cf909c88c7878b2ef4380d4da61aa2baa07f8586c2cc59cd5ecdb4cacacc9933f101396297e4a61f6793847b4c57cff373d0e23a385e8271f8ffd5971933612edf10cfda8a3c92ef5dbd109862b0171dbb243f5095f0a170a5c80d6f4aa642303ed5daed3bf00cb6746a755a7e8e40a8321a870cc9c9554dbc2e6ce02f25e833b7b1e10546425e91720ab1b80764078eac8c951d32fdcc498638d9a5 pPrime10 (by decide +kernel)
  have h1 : Nat.Prime 0x4430899757a7bc3b3a9deaf1a3160805bc69e38ec001689257d5ef1403db857d0f2a010a23fecc5bc5eb9c65428d64c086d54b5481510e8df8d9ca8f00c8718dcd35bab5d64c8f2bdd160dd78b2cc7cb87ed7c524038d09e3c3d041f09200b90f1e13ca88db839a5824878853a0c55f7b1610c9b781cd2ebe924708009ed881874b7a034417bf6567ed15125254c2c30784e475016e0b09af17e70fe2b9d9115d5dc0187eb2412406aab03661f03f7076deeff08ee01120b3f2dc928df2da08f7d6134778d4d827739ddb49a44f75c2b4aa102c951302250eba6941170a8f3f405c597a9a1058f2473bc6e06fe9e31c813 := certify 0x29fc57ef2bf5341c763264bafd71692b735de8837b88ff1a7663c19df15c512c929f900871e50182e0f7e5dbf82027ced358aa9cb4ae03218aed7228bdbdc0587e5fa41be30df2e236865082e96acb8f720795b4749397845301199444ae5d7cd59d3a5391d05c0a4d2cf50956cb2b7bc7e3594f55b4cb95090ad52aeabfbac4513b50baa67852be6203379b1ec184f768ea2f09c04ae2c0d171862e2044ce1e9ca31597409a2556ae7984d61114386800c599caa6156b4724f3e39a43df50ff602da20f9f5cb5a8cdf347c961b3570cc3e973a3ad9f37cc35afbeabc5488b8facefbcd55a02dd61e5cb81be41e22ed3f8 0x3f59037a8f665ba981a7e5ca4cdbf9f7790d60ae97cedd241e3228b447b65489c2a85eaef35a007ac726ae157fc52d32426b7acf63b8fe0850643f70f54a9838a200436fe6a937182c1054d315e31bfa516e3c05bdb60cf067920205cf926e078394f1e8a54c493b1ab5255f0710b2b14d3463457430025e69004de759bd436b5947484e267193c08e07327bf71a23e0635f09d5db2471b2f0079413632a850c5e800e441c415b29e6e865b36577e041d846eb0449b75af129abc7002b70dfe3d5e1a8d940a87708a21e040e81c743837e35f187a2572479bf59a1bf0add7a6c1e4d8f43ff1668d386d90bbe8946f32fae h0 (by decide +kernel)
  have h2 : Nat.Prime 0xbe9e2e9fb068438f11bbb1e3b984762d08d180bdeb7beff216c9687253488707b783cb27f8df24040b24c110902a80c4b0e9feb419fe364f9ec3d0dc0090526e04c5520e8f2dc3b8fde6c671a86d0e0253d93ea76cc6d22c552410a541e234550e274130ad2a1c254a51d5e76c64bbd08738eade19a3931cb7d496b89198fed978cac2a1ef2cb7eb26ad9e5ddf76657c126481e54e60b9b446dee19fb8f7458477ca25c068feaabc7ff14c812c1d90619949881931f3dee804c26e4a8da64ec9b054148a19a30b8d0beb933ea16c697e929f2dab406638668c69224b68e516adc423814c3c8b80c5c531c331cd8ae0d971c89 := certify 0xba113069452b08daaf1e1f088e36a4213a4d3824425928687fb107c0c2c446dd1eb330aec66d5a607c227c170a64049d4e485c6d3b7d28d2553eb936c84f4fc723184c0a4f198de8c6aa110affa242b6ff3b40fdf47aa5e90f514e625003a28a1dfe75ca4771f952d42c2702697ca71c197bbeeb46bbd8958fd85fa9067140817e291f3ac039007d4e633d350b634a10fd62e8ce00d3a3084478df51cf6ff18386a8b1f2d7881148b0b24ca8fb25e6d112b963f50d3daee91d67dfe3ca117ec96ceb287d06d43c68cb06956ccc3419f58682b08d25f5ac009d4319b8521aa6d5a2bfcd049fa38fa3161bd19e666bbd3b1eca9 0x9b8af7a897370694d03aeadc71e63ebbe09fc0d7fad0bbba43d70a5c246503793c2b624cf759a5f8a9f4bc2cd0fa6a4372be554e88cbf3e6392801d6ee3216f155599744009111d7beaae9b51cd3a9e234b83ad4f23a1ecd94b20869559f7ddff87f078133e34ad2737638c8c1659678aaf3d1b74e6a9e7385439b25269e552d73eb342aff201b6e5fd0350cb4309edd2849104af391311abca28c0c39d1a5dab525a7fce59563eb15d94078f9c59f59f57a6805f37eaf97ff503a99b3af3b75b38f787bc6c8f647da56a8caaca32f79e8ec9fcddb5bad88274a6712b568979c87ca60c93b0f0037af9ef0dd3bf4f084afdb5 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x65976df93b9491819003789ece2f88bba063280d3830ddb19604f79a6e42f7772cde4d961db36cc1e7b066a543d5a700d409b5af1c9a6c120f2d7ca0408ceaee82aae9eba26ef3ffe7d1ae6333339f275d9018545b0936a380a0689f134cfec414bb0bce614a21601fcbfd7086d4efd8f31165acbeca1db79e3a0e5be5daf07e81b203892cc2b78bd21705186e852d5d25c1324a94858c57bed90c8cafd1ae76116595977d32baa8b38c3197757bc8f0299ab532124819a40a08c55718e1d8e356655e8327ce96b4c4345bd08499b9a423c6e041649a82ac041f136f80e478a13a4f3e6deda69d583d5c81e1ade5f445d9830867 := certify 0x3a0d44f983d3d7e03b966ddf5314b8a374f9b336b077e1173e2642be12ba031d47afea381b7ee7b3b5612c10bc1a756eabbe1eeaacbd88b55dcd36dade326e691da36a16707a9a2e1a84e5f62cfecdec0c4148e2b401a63acc73b84f87dca2280223ca7a1ef7aa10185f840c2e0260bf1ab1ae0ebaa3823f3584e39a061c25a174817322dda5ed3f04d2a45bdbc63064e28a1ef0e2260b1406e5a8afbec2dfa5d03dac3fb76b83e45cf1afed095213440f284b559bed86b9c2df0d3d4b1ad656dc6ed32652972ff69840fad45db5f1cd8231a278b6fad97082f22a05a3b58de344d347950a34dd1f2c0a18b3a8f5ce34fbbcd0c4 0x37d89295868a6f6de5f5385c076bac7aae03b45dcc9cb389368e922a45bbee995878cdfda858a88d53ee5e729eb1b382dc3701071c5d68842ea2a0e0c5b64582cde78a3ddc8d31edfb20ea1c86a6301ae9572c0eb39269f4bc98100beac36ef72da2f1d804760f30e7d7f80abd9eab90765fed7fc54c9288db3cbd5734f20542f14da2674842898062dc4bb2117addecdc7f74688002b1bb67eaba3abb766a54a0909015e8ca032471a4474a7d4fdc4e4e355d8d8743c19b38a59da0d3b63330472ef98e735fb2bf7db91d9c087b585b78ad09fc70ac83752861cae12e2bb4fd76b259dc10a0424517b96a48b644fc1a52861517 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x4904d70b22d2c8951f827eb224322a46db4744c980631f57a3d391f6ff4021dda83fc7c3e558f62b5e86c9c6c8c190089866fa95dc8efdacfae8b1932e6548db6dead8215cbfbf5fee9eb5574ccd1a644b3f917ca16e9f4584734b3255df571ceee6707c55ed47fd16da9e28e0e90c63eeb481142921455bf9b9c4657aa5b256930b8eaa1fc47891b32329a29c20e194d57fa0372bdc4e86a4a22c4a191e16bbef1092293de5168414d7f8e1fe18f714db64d76fef92c46a21a7ab32151af08cab3a349d360b6fc79eae7afbef4181a7245e260a1153ebc21ce18f07de02b65b72f40c27ef01c5388a9a0425de90a6fd4ff4cba5b5 := certify 0x1cc7657e0826046afba4203b6bb4d2680ccc23841d621a22333dd24d0e9089ab2602af2ad231da1c75a04ca7e9842aceaae3770974566dc53ff210ee83eee32650f6c58cd0485675ea65d9247c0fbea251fc7ca732e753c0b15d7b126bd54e57ab44d03ce27b73825071ee0e77685364274824078387ac4226a820a2f4f0a4ea66e3ef062a101fcd942697e776a458606fe6b0888432949bbdb7f798c42e56642228851b6444732115f9bda304f35d0ba91a5e646b4f5a3ed7693023255f97af0738ab445ff584a906cc87bdc5bde0f5e1a8922db0038383c0e6bc63cda28147eab37fdbcef741dc680615ef36211336cb25eeae32 0x2d43094cc471591db638b848f159c9dfcebf3b5cb4d4b5544f272fa05459881c542092f32a8bc8f64660a1eaab5674f968d632ec5691a933b241db9a32a1ec488395b8061e918b5e1b3079096652bd85a94d531acf6d7f214509e1638282caa37946519e5ba6ec8ddb0b76d4268c25372abcbea9651bdcbba1520471b48381b1db5750e57fa4e75463789756b23191c54171df119340edbb3d363f61381b3a763f60ad3b65de558cba45c4116df0d05b0001648620802bfa3b43df31101475bb9db8d7d92d888fad4a85dc795a0b54ff1a65a4537c3a4ee65b6c137dce6560e7c25759e688f7203eb70cf5eb6748f809b2279273ac h3 (by decide +kernel)
  have h5 : Nat.Prime 0x516d555c5ff4ffb64a922f7bfc84f3a2e5af609bdb6d6f549d4fcccca12365e0f9677a8b2cb058b577d5779bf645a91c0407b4a15b2b92483291d1f5765ac24d3b81f9353b98df41df0bde8e719bf3b9fd2d580fdc21594555b551f4525c84b1e2ab503ad8ea38876a2cc60b9b6bb5d352c23cce07f409479a9c3ef015b3bfca3e06c8ca81acb22e0f07e8e34fc5277150986c12a61803adba98371d5c73781562eef0761bc025773bf0f8ae28709b89b0433b5923b8f0913c2ef7daa4a077ca13c5dc752a83a19c247d1960cb21805519577a23f656d619764d767a81232b2486f6a52676a8027c3101eb14941bdf56a01ffa4af26ee3e1 := certify 0x38390c4a7eef3d56ef7f7707fe1fe17955630ee8a7170d85c0ef57aa340f3b7f6aedcf72896ebaaadd53402c6ab341a425fd44d3d9c6449e5e1bb0467a316d1987b118ea97d4f07e60f0356ca68e9f15ebed791058fd3031aa0e396ede8dc7540691e9ba9ae79218b27ba1d45f2c15cf99261eecfef0c07e032bf1f95ab86cda2102b3f7795e323f641cdd25da413eeecc19383b609315b7b1b3098ee426729d910b21da0d84e3c70a430607c1342610d8cdd0c20456522619415aafd26d6e25d1a95a36e9f29f7df43146293e4e1734fe978a8f48d1bbdc8a2f5f4d625cc8d4e68bf0985819757f7f669220286fc5e2c7454f2d191c0fb9 0x1046a01c08f3235e0593109d9ca5732105efa55f02a77136a3a377da404ee306575dbc9389c1813b63acbaaafa08607bc0f3f7507322c75b60dd7023e602b283e10b7804d3bbd19078f71f6143e03a2270587068af125d468bb523eaaa5c74e2e85439a852f445ee621ecded427c2863312c26e6e8b881823b3326663bc320f49972761b213717aeaa540fb0a48e357eb555a144f0f42273854a15bba0fbe2c3da50b7f06ffa7e4b2c003908f6a9fe47cc43fc753111b254af2f4b7b8c7b9d1144bcc57741227ef5da4cb495d1701bdcc8652732843b02c9c4a6803614d51db2e41a3b6ab75fb3fa8969ec25b33de808bf5116015163717c h4 (by decide +kernel)
  have h6 : Nat.Prime 0xa1757ccbc9266308ae840263a5011bd87b06ed62f07f18d61a3547d4153150520c3844b256031ed72eb29480dc7a1ffafdb9339df42e3518fd7ebbc495b05055920a4d03452576c581e538714cc6ce8f4a94b90c033262f8ce1686fbc44e4ad5435208ee466a962e7846391bbd9c264edac947c936c9e4198ea5dd406470e5740829d9ec5c627fa8cd685b0f8c6e16f86d57ad80b53d124f0c0211d870363524f45886099fafb4b61c9572f212ccb69607e0522c41029dc7744b2cb2d60f2b16dd6ff4fe7c4c91a36b5163d8b45bc6fe332521bc2e34eeffcd0e2ad446c4c959d3f6f9a27c8ad9bffb991a7dcd4ef1d47985946081de232dfcabb0e1c30dd1 := certify 0x488062163782bd81e9d1f798d1b689fe5d46d6801b2ae66ebc22808a7b90ff9915b8fc8ef45c85ea5ccb33a4f96533675f8a6d42ef4495739636c732af088f273a9f69fbb32c301d433a357b38d2da5b002f2fd3131fd0a4d24f02677407f468f84ae311e2f8ef59a39ae4586fa9f9a5ed442138063a210d2944fe33d091a6d93148eb095ea2c47c9c7b270958efd618ef8c5689866ef2b8fe484be70fbca1c3bcdaa8548445c92a6ca013dfed45af250f2412e906f6d4d12c87470e7f445ee01b75d23a5417ed5f5fcf77559358df6f6c966d040bd1ac53675f6aedb7bc3b2b756fbcc419ba23ea64ca4dd744fe93e4673a5f5900bae08a3ecf76dacaa1ab 0x3e9800d2f67ef23421509800f81748cc1008608234287a3bcad63e96959d38d448b5d8410ae3ceba0f4cb14335c0b432c7ebe50d1f83738f297e7d8664487cf1f45cb316650bbea458349732fa406364c68d21f519e578128ab4444d1b877da58130fdb10c06a6d6a6b5e04e60c88d1956a8eaf0a5d2ea9812e6d94fc183c26b03982f77cd6da8fa7041635aa991d4c2ba7500278662bb8a871112e63817e9569d3db7d34c0a532c339db1263b318ef2476805ef6192cb1447962dcff950a0874bc9486af1a0b4a55aaa89f79fb4d3a8c746f787721deeab2eaa635a9260ddcc576e6eef637c916317c8fdb65000de4dbf956d004b46ea8e97187dea01ede8 h5 (by decide +kernel)
  exact certify 0x0 0x13083540037b1db47427d3d95fe0a8a48ef03efe381e157fa9117d52139859b4d42ada0f83ef3168c8796b3b1c08ada4889bde0c9bbebc67640bacd48fd8b106d22d3da3b15ee15520f0a67a7a9d6d6ae9fdd66f05c40483048b8f935a6097cfb7aab4169ddadd31e191625551b7115cd435f7dd10535f01e816a5c0f52f756c8a7c2ae726d3c2d33a6cb8511178a97ddaf0347e8a7187791cf8413f5d9275f8902163f5bc574d8d4ba6e735237338e81cb54a85666d91af2d165decbb1ba676b16aef11591604d3116aec73fc8630cb09b2d728db9fcac36640c8cf410741035566645a13b72bffba0fb7d8d67a75c6910e3a47032ac8b3f77a13c89ec61b82dfaa9 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime12 : Nat.Prime 0xe1df6f09ca279d716d9de5e6a0b94d8dd59794f0c8a53e594ffa526a38f5e77e83a4305ab780601d9ea68f2e5d3f2eacecf24f88ec450be934810caa8f60dbd69d889dfcf5363b7344101b53321a2ac7090c7a8f0ec5074eb092ccaf45dacbec9325b2a00a477d8b115566fe282c2359285d202a8d9cf1e484cbe015361c47275fefd84e908bfed0c7030fe8196c6048b0393f897ea53f768d544e5567c216db4807c19eb845249cb78f3df5e12e2a3f26cefa496b2d5279b2dc8f665bcf4313f0653097ddadda95efb42ffc2aaaaa3e1aec8f00b6ff32fb988ff2581e170e60b08fcb0ccab15e4e9283a86deae0bc6e52ee6ce3af7a977887a9f3bbc9f01f02f89200a9565e7a2be8b3383653e3ffbdc273675083d2b9f1aab2135ef50ab6e0e626e5fe70f1521 := by
  have h0 : Nat.Prime 0x801cf49abdd8c293a27a318560f8bc9fd841267af4a0d00155d1e41e6b6df8b605bcf9a51bc478061d38ccb5b63f34ef9a438096226333153593e02af33405306fc8341125d5d29c5d5beb76f6f4d80baa05a6651b11fe3fa337428a9a04e8768ec273b2f3875b9eed763a7799b2303f5965b7d468331835f82a13b382086578ad49e5c98200fc05fca69afb85eadc64baae038c4a7a7ad976b3681eca10fc4d1a4cb819b64f34351f848568ccead335dac1a220c16e0b7c8a258a71fa0996fc28e6dd1954ae1ca9ba6ee6dd94fbafb7481d3974a35168c157abc121ddbc570fcd023f4f024d5259345e10a4ad7a250acd71f6c2f87659232d38948a9dce18975d9363ee9660e0553 := certify 0x0 0x748346ce7a62b8e2391fbf3a94c5f63c2d6928faf786c110a61d25f47a370129dd90dd56ba70d668e1180c347e0a34eaa6f244aaeb14a1ff9a36ba88b52c1d585432d99ac1b0ebeb81876a229eea8dbaf7fbb6224915b5d630ee13b5a507906a41c05f2fefd2b7919c5db50813e5c6362c1b8ef0f016a0f4af6b1e9907f1c970b97a7ab84b4dbae6df06a68b7d3f3130300895cadc425f874cfa564bca5eb5fb97b930d73b75a9abca3d145369e9cfec548b63fc5af237572c9f81532a801626b54622ba50c5636ee2b5d281e9d46466bf1a08dad223b763ee4bd070f5350a3aa69783ffc55cefc52025688f3200d3d991eebd66ff7edc2174c21a35877536e30227247cea4e9610e pPrime11 (by decide +kernel)
  have h1 : Nat.Prime 0x5669ef9f9ed7ebf8d3f81c25b750264f07810178900b8136edaf024e3ba400d42c3c38f0463d217a08359ab0578e0d9a4d1bcd41486254f7fc4e72448717f32bac39f4f6a5f4ca86d57cd2ee5b2945878e5c3806592e433238f9cd30224ec632b1b5dcbf11f1bb2504c12297e21c2734bb228fc1941b78f84ef606e754133df2e6db99040c068a805721ece4a9b7d31e2c0cf7b2258b3f96c578902165bd6e64b79aaee8334809e80979f7d5f81b22310265f88cd036b22175a55b3119d478e136b2e50931aeba739f20be49b58ea329ebaf33c6834f2ebaa6c9f2edf2960bf5e6d146e68eea05382b1637f0dab9877b3a3a921b1d8b4321cbf519eb966141da395666713d1b9f2d2725c7cd1b := certify 0x20e4610a3bf03d9665adc9186d14ce8c4c9ffa31c453a0edf767bdcc007a29e66aa8732856c56b498e0cd441f1b420e236312dd578977455981aecb1f957d6cf3c0bd0eb067d1fcdeda7210bc72f771e31751e8c5d299c8d7101a3160da98abc3e6cca1ebb7262df27928752668cdfad3a5ebea723dcbee67d514590cd2b538123408710e32f0b488b2a18847119eaeed0bf231b92e0744019e40e4189aa99d9bd6103902cf753f3b9edf52927d769bcf9836a9fa0d883d149c342dcbea114f31b65bde0aacceecbb93c323c61f236f425ad17e12a152236e865400317cc0051d48cc45fa75943c3f5c28ed89957b3b35fb45b6be25bd174338a457bbfecbe90aa156eefec459114a5f694c998 0x55ea11d2b226449d472f52f157ffe021bff5b823a11e66968f5e223172b7efcabfda47d2889edabcb1600080a728345f9d991539b2eb108e33f5944e3b1bafbc472c32b4a30f6ebf468f691d5244b0592e17b95ee1f32ab2ce1a833a8f3d6dbfc48df06912d63e2a57bac9a5ab191708e0103488ed75b95d3e7c6ef882f53e0d0d3c4ed6dc60f198f69e618856eb3209014be465dd1ae489341a04cd4df192018064d37fb317ba807faf9cd78835cac5cc1450772e8f6ad3be2b2fd18b2ccb09df59a08d23a670d6b76a13e68eda9bb8cf5d567dd1c787eea837ec464a32814bf1c4866d4179c859a9fb00e301329fe793c76ca0e109529042c3475ad22da3c6d6d35610b898871648d0a96ebf h0 (by decide +kernel)
  have h2 : Nat.Prime 0x1aebdb0b957d23f1f9b74df05d8eb906f8479fc29b875e051983a9019b684f87189fba79cdfa2e6e86e61d121001b84e7b8cdab8f7684984aba0878bf823290956d5fbaefb50d799ba2af726fead343065ccddd4125590143c7853bd027d7249666fac6e7bba2cfd10deed803fb3bab64b05164a539d7b99fcba28bc8bd807ee1ee36be4279fadc6fce5fa7dea75ad15edf64ec267b257f1b0406d12c695ccb8d41f075200d3fba89717debeb935f07a2a40c5a3f62b58cde0c4488c3cfc318d8d477a0d0d83f850ec36ed80db85e3d5d6509794a9d26dd5428deeee52a63e84ee584fee17d16cba4358068520a8b642081ca0e0b9d03a747048372374b1c0b90ad2a701adc32e5e2e87b964b123b72e3857b := certify 0xeb4134bc2bf3297cd3605d24988d6d5baefea36f4547b8285b69bb74fa5e5faef4dcbe27f20687c24171e00ad9856b9cbdea8aa36ff1773c48fd84dc0930aea8e3db550fd9a9d97e644d0075998d6ed8d35a67263aadae38dc2674c816dd734c731b6163a3696c74e4b435e35ce5d54b9e43e3d1f7644037ed58540c82571b12398d586286e6df07f6aec9c64a7b7d752ae25645e87194ed0e6158593d9b602749659bbe5faf0c25546af0944fcd908752b41cb27aaed8b154e0551a47a840804e99de52fb91ee38c8077296c3380dcf1393138a7e61c6597008510a510015b1df73de1888e751466434ce58967da94d9be23cc4488b8254105b9a816f9017d86d0b039504cfcffcf34adf7c01338f207935 0x127e96e38eff27e198a4b1b6d23c7ac95e4cf3c4118fde7f6a724b37396be97cbf155eec5b227100c22741cc482f99c70a3b0876c72c83176c7dddc5fef04a9d33b72fec10f8990d3d317d700d46dca9a91740777222a4fe8a93a633231276153f521488623e1e26dad88da87a146385933bd82b7d3c0e1f5de864ab3cb3801d761b604862afd349bd15e1be6a7b5e23be47a39ca0ecff7616cf50d9248864fc72fd0d00ca64e42bb3b6133828df89a73585a108c4c39dc50abce45e6ac0a2ad0e75e879e9915559c420e21d1e69f5a6b5f4752971c1ba2dba507ebe5bafc973a1091ad8a733fe25cdea4005ad0925a4fd415421cb5d81733bcba49c32c6afa22b8472664c0c50933e29b59857502643a94cf h1 (by decide +kernel)
  have h3 : Nat.Prime 0x5e397ea88b35fdceea0190c94773879864faaf292059c911d94ccf859fed1658d62f0caa50eba282d82565bf38060512b06cfd8761ed015058b1da69e47b0fa0afecf0e46f9af29a0b9661087b5e36a9644d0866402b7846d3a5251588b71000e686db82b10b9d75bb0c3f40def50d7e0691ce0424a7309af48b8e93e9741bc16c1bf99e8aaee0387534ffbe5acf2a694803d6cfa3d5e5e3569c0957b3f1f6d98ed2e0f0b2adfa62b93c6b3a38f16de73b79a9c2d83f94b5ae0d94eeda67fbc758f48eb0bff6d788e9e3123419f97d3af89dff2a7122c0031f5c4c2ca50d4e353f868f99c4fc50186d848ee1ae8ffec46f4a221374fc58e8a8c01b370af3097f04541e2f8d0c75e736002deedaebd60de4a1b1 := certify 0x21338d58e8974b550370cea3191d2104b3b773be31ac6a057216113a1c08f3936be21bc09e1c4561c5ecacc8589d5e3c550030c785e0b62f5589a6e0f7a698d6a2d8f1743fc7a69689ce316b16e6e6e915cd4878b1240a118b56665a09d28ef6593e29c0909c71b2ea71cd7fe8fb7935f9e990c0a1530ee305331fadebe8ceabf67b5d2adf6ebce7bf567c2426a796ac37c0bc1199a6fbbb38dfcae188339e3f70037f72fd89313e2fc1c6a983443b261a90ce59b20ca1c84a2a9d6b64e6bb86a43c73bf9f8e8ecb7f98b451fc84ff458fb9cadefb9db6a455ae0d1386c76a4c40bec842ca8329cabc59dd72b8d8793207248b3d2d3e3521c0a4268c13185f01e49da9f141cf0e3d35b693a9fd65610a72cd78 0x2a5786a338982e0b6dae5223b9dfda4216370b35ddcd6b54b8fa077abc5fce78f8fefb6467fab66d35ac56edf16564b390fc1efe9e2f32d8d837f6f4f81ab18b083d516641195d24a728939012b5e5ad891cea2165726eeceb778b7b81c71aaacf8424b251830d9e69ed925235bb073984a8b09837a89dc37b339c44a22cccef61a7af561b65762407bde4fdd5c21b76bcf64572a67edc8c02dfcd8a127728fb6cd55e2d7f414c70494e2354e9fb18e221792c1266e9285b1dca3450514e80e87e7365d95c19ae007cc48418f45ae2a5fe41e488abd73d866df225ea67e50ee4095de789f893f09ee5525efd97f826fdb5b8b33cbf1024bddc1eed3f9d367830d00f612ed2e293747a6a3becaa389b5b3e96ee h2 (by decide +kernel)
  have h4 : Nat.Prime 0x7582ac19aa3d419c408e1bd5457ff0a6ea4f32dac63c7966a6846efea1c6e9d2a27d854798131e18361803b84d9a61eba2ceacdf0afc579777dd2e67f7d6092961e6fb1ca3bfb976655b76db57fb2b2398faa1eda51f366c348b0113af146d915f7f475a2954804b8759f212a30e94e79fa96e71e2c611f9ffe2dbbc2f31b16d6517937adcecbfd9e90c1f5b22a5d23a291f5fc69ee16dd9a3faeae9bdbb3ac001f9cc65749b97efa410610c4f7978fed426b09598a0e524ff64c01fc2bac8e33f695619d93802e1d6396ba077bbb1f1486704f8a3da9268fd4150623bd202bb999337750813fee19f10bc3aa8a899395fb50ca204cc5d63a757171c2e33d55c7b2c84018de5ddd6cd6e4150511f58e2b292f17d87 := certify 0x4894b76ae70da63e204a4ba303c9d6a33c8c3086bdd7017d6e48863569f9c5d3f9cc4a7f8735a4100ca5892292a0cead7760be183bf6665583b5eeee6cfb6b845021cd43e25c44acbff175a2edad2812ff99afeb5a40f3b1d2318ed12c1e6e213081b89d28b78f2a7fe4767354c6945a6d3c9ec1224b818fdf6ae99cf34bfdb924c85174af1389e41db5406febad9ae510ddb17beab382a8be1d3417f09c2b62fd947db04e296348677a62eaac8897b84998e27150fc01dfe18f7a4b5f5447910c846117152fa55a6ab715432fc7b8ae1587dc03b44e5ee7d7f7d47b74d73852bc1528e1ffc82d1fa51952d1517f08c41d96be7de3ad0a6bbd9fde79efbd47e591201a25c3efabe818f01605cb41220ae5c18745cd 0x68e973b11821f5ff2c0d4300ee4d04230b46fd13ed40bff524c359a7610ac68e0b55acf068a4e3f8ca5a96091eeddd664dd2e5501f7bbe537c51b3d48a7d4de2feaa0e1e363e928d69b5d6c4823ba0f76d095d6ffcb235dee401a93ba99fc40daba9cd0b36383a008affa7e14f4dbf0b61787e2485ad3cf1aa68b52b9a7214636c8701bcf44f52f830db22f01f58cc07d0423c4c260972891deb2d7ee1e99bec0c0d32f65137da806fc539906a46b0d0d32bea8e48d425c42e2f7728bd8edd5d4012bc4e773731f9032c9d1e97cc12ec201bbddcd6c66ddfc703889d71a48db89cf04dd9ca6a59b69d4a8d6748f9257b7dff066ccf04dea8aa42d33787165631c400fa9d1ddd10342e57ce81414ad16c1d2c500a59 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x421ac6a919d344e174759e5b12b3ca2e9b413f98505501a9aa0e2bdc41a0e37cd77e821b1ca040062150f610dd4ad23ecf0a6b825a24066596007f6c100139ee7621ad0c63ab604b829b46327aebe6f8ea90ff4e464d76bf3422435d0bf0b6e72679f5114d70f430773987087b3e3a1f77824b9a2cb27b0ac2746900be0a9d4f4e6be695b60658fa5f01e8e65b5edd7368b84c606c15253e1c2e0528cd7ea50ecb67876ac3697e9e954e46b0876e975cc94a2d1dbfeedf46686259e60e3fb36cb9140c4d60cfc79c9172801f7eb25cbff370aae63080128673c013bb9045236f0dd066d1e9dc9f4fcfb9794c3dcfeb05358a275f421bab351edf524f4e7297a14989b76bec1085d166d6bdf044ed7df57ff5ff776260a702df3e461 := certify 0x3e9c9727509ae565d932aab60391ae6ec701814710f68e8a54727a5ef4734b2bacf5f1ebc16efbcd02face58b8eaaf95278f0df62756443da61ef4560867c0c059169b0bc39bdc2705e76d53caf663d88676244e457c549f58367af928e23fabb069db8c7cd52b889e3abbe0c2a4de4a1ffe5880b7c2fc5c6506f29305697f280eb767f7aaf63d6645610cbe1c689958cf8ca5ef95432f4fbce48cf4202cbb5b6557b19817e3c5bcb44e4e446c993d2740033663b96c7d94c43fec9e5c34eb6d09dd7f5c59bae913367a5e38efa1d440e3783299e4b4fcc961e63be2cd605c9e1b7a0f25318713c82d85872de0e56810195aeb04b4cb6368a71e59a6a99b66d3791c385f9615ff4a4504a38399849f0e2fefd6e4ff752d5b202bd70 0x75332932a202a3e85807b257b525ca5ccbecce5fc70b7760a8933237af573659ec0e4ff81530db3cac0c2cc63dd9d8d7de3407de8254fbdee37d4f06c0a743ea272dd27771b4c74349acd0c162577734f69bb4e41e79d83f7aa377272a1cac6ae42d0d77557f14aa45054f2ac98bed0189d6cbbb10253285a229306868bb9f94e4655015c561169d29d9c651fb6ade972d5d62e7072d908ea3e05be7d726db3bc701fc2467d9fc418477cbb33131ef0bb97d9db256251e08281ee69bcb316c6b2220bbc0aa73f9f0f8652106f0e58a11481a8c597c8d3eb8d25c222371cf5da309b55c3eeff627b9fb5542f0694462e460fe5c8792349bdbde7404f7aa23d245b98e29d42c796f91fa9bd36b43ec6caadfb372375bb057575310fa h4 (by decide +kernel)
  have h6 : Nat.Prime 0x59be71ebda7b7de744271df80c27ed5fbdee58e23c2f27bde24a35338968f856a05e5389e6a0de6b5282f5cf6d2d6fe61cfc596c7b78205f31e0b4fd28ca6a31e8883ffa6ddfcd3f0353e510d038fb15b612d15ab81972521c3af40bf611cf8f579059e0796e74c33c1c2d7e57b0bed07032f7bb52e65e62df7621fd6e00510886ab248f079a261407b38bbb9bd389ff2ab6e43d4f22e8b83a5820e94748be7286505d201f2888e56c8ea467b89b5d7b182003a176e3fa97714be36ff3852fb1b0834d9bff2d2e071bdfa440393668f22e5ff6a55e911687d57252c73bf7a4db0ef0e4f306ead698ac56f1cf030fe0d308390c0454a951487896e6a02ceb86589291d8bb8e8a7a1a0a2c5b63d0e3850f3ce65ee673e2cdcd38b4036475d := certify 0x4e1fa0c3a1309514da373f8002fc87a2ec84472c7798e308cfbca407fd3f59e7cf13c93f4eb9cac5e9e58fc304af230c902cc27ab36d26181e1a240d533016277d05f0d03628c42f13638fc367b24b99c5a50d74fa5410d4468e2b24605be1fd6dff1aa0f785bc015045547d56979e96543a0acb35af6fdf5e9900c569613f0d2869c3e320ecf0da1ab026841b05e22c04c68c0f957b603c89c6fa4a30e692d11aaa35a193aa7b3bdf242cc690fe18f4decd35c4ae7fadfb13299f441c720534a13d68c6b543ce16354ce47e60ef257522250c415a037444fc3ce1ec00a706f2fb63be5ed2a4f8a6e4a9acdc1352759b7bd46dd58d626dc4b4b40ff38026ae043ba3335348e544a0d717bc845f3d3d610c2a651807764a23d9e0830ad50 0x40aceaaae19ec85471818c3d33a2021ad674f12b1e133eb5b7a99952cf52c58e4749b36eb6e680236cc70dc71ed6f47f68c1a131acaa97c5d8b5b83c6a38cb7848267d72278403a6a74e88bfbf721b8bc985c4009a3aea14565f7c1c122514e03cdfc605ed08dc0838eb6b25f3b29238cd93b16d3e45f1342e63f067a9ce1ad5d18933b1800af90edfa2786600d416b55afb17f2e8bdebaddd56f9d870949b446b3b857a8a23dedad58a7da10fd83ba83f351b107399c310397271ddf4ca24e8122a03cd852bb6d3b8316329c8b4e86e2dee0f8274d23e07b2b4f267e42d77b0f0a37951ca5a21a0bb7fea776e670c64d29f6ea277e76dc44552867310839f45221e5f26a3359e5a55c3430dacfc8279f939bbe59d37240017a45dceaa8 h5 (by decide +kernel)
  exact certify 0x677d31a3260aa605e3322c1da472b1bbe0ffbc17479f4ccf8eee6d57fc91dd7ea13843362b4371609211324e79605d82af0b30cf16519c99a73ab086689febbb97a89f45bd3dd230cd76ab69a665584730c2b16015c33d01ffbf5d9842d413f952040fb81051a8b2ce380345d15f7a9a91cddbb2ff106f30a28c40824e06fab0ac3b521ca4814fcee414d3e042e1fe321cf592269ff619a4ad4ec91388ffe49e14cbd438e3a6b4d92b6ba30f3239e480cf45b478511d14b9c11d0dc03a46a75540fe2c1ea61d96c8655119bafcd70759a3dff8847d2da65837e53330e30cb8641a43caeb4336732d84e082d1b1356876ae083d5b351d537692773b104aa9c773e6e29d8df7e3e26a55efd8aeb4cc11a246201882eda8f0e9928bd32c36b432759507d1d7db5a5d 0x7cbccef44fdb1c73550a87740f4a712459eec51e5593c5a8190abc54237bd9431e5a65321790dbe0617603df6671fb9c94d16b0d5a9bf7b6262a0e7dc79027d526837b82dc7520c82e694d4ef9ca127ac0c90c4c897790e7592b0c2c6530581a429c036ade08ec3e1b30c63e13d85a54585929ec3332c2f36338bbce03d8cb37ea25f4b9eb703a9172d7a0697457cd78d6cd336a3893dfaefa38b1ac2ce3b54d62009ca235a6e3f77df992541137e8c9a0162b27fcc667fb0baa61e9892ad7136add26914ad6aafc9618c4dc3d07797d885dd5fd7bf718f126da2ae7f2f67e852fc64cf8a0fa060dbbac72c40c1b7b959200407aaae54d3ada7af813c52d48ac5780d2d79834a9b6b25c71f0d6dd0f906c65ab846c1c1e9b2637635b65670b81e2a7ba2496b6c42 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime13 : Nat.Prime 0x24162b1f5bb4aa1a86e35908acf92469755824bb1e7b09519d36f321768543ad259be4c9dc4169fc290715e681a281c110feec19fdfbce2a6fc3fb64c794bab0519fdf23ff0acf63c0ae12005088097fad82fea5a6bd4dfb0c3825642db47366bcd1764272d101ea5e346d1aaef48468856e71766619c3827ae72442287534be760bec22db7ce4f48e10f458e632d698677b316c8b68faddbae7918085e8c8f92d42ae09ccc2c09093f8c460e7eba8e38dd37ba88a9cb73982243f04662bef072c094f22138f7a2fad05f8db55468cb93989ce63da9185df52c56c3c334e046d12362d0aed38d25d150384a67d5de57bee4c17683f36d060530ee61210742efad644e0b9d453324f384df90fadb7682c54c1c01777ee458746a8597ec319c9d36d4576a9cf1164bedb94fb96210ae4c6e5920091f9c5b3e66c250704f1037fb17 := by
  have h0 : Nat.Prime 0x2e69880154a465da5c5fef70a8e811da1aa9e1fa16e0dd662847c2056b292edc1edaf65473a03156d36c5305f618d97dc42c1d58b92bc22ca3d7d480b5d90f3f324cdded6e4518a700d632cb4293a27ea92550ead98522461aafd75b9ab10a24db093cf03c361fa61f4d8857efc85182dda3332475721355276165c06cfec740f1ec374b247d67a87ca7a7e7666600860ff3db35a620f8c1239487cb0b9275c3a33327a0f7f383852411841b9c0e89d745ec2fd5e5216d083555fe67e0fecc39ac76e4641e80c947bd03fa81f8e31fab9696d9732a07b56c8fe8c418852518dc37dacb781ef08ed3f04589ba15b28782807a25748e5a83c5dcc82238eca1c3f82944cd1a056f44cdbd528ebdadc7740327541d59757d2c2c781b077b19a6927c277dce64c967c88747e999 := certify 0x27d8235c9a6eb68186a725ce151b7e1842618db4133e3225500c33887fe170c633239712ec529acb562c1db6e4ef073f8fb1fcc66b97aaa59b9b9722bccb6af33dbe535f98f3ed7e2c386b783b4b4761e289c8f2a128ca95b775f1955ae04fff589cae8832e5e8c6fa87e3c97402aa89d5d4f24692bfc20d97e2d572b827892187a9e2a4ed6194612c82e4093499c1aa233e98ac63f561869887243d1a327961637fa0bf5526bd447575ca0793a390553913ffce84f3e7451495bc523567cd1b0e95358eff9c3faca0dbc46f662f96a47a7de57924e93d5d83708f83e7b7d345de0876fba4290da2e3705aba2697381076bd8a5f073fabc6ef84057b20ecde1e1f220db00615dafd749186195d1c8b1716d8680f1811d28b79f058b416e22a484299dedf68437fec81441b 0x217b382ca0555102e52fa5ddf25c462e1719c5758a04198baec81fd5d7a0db23828df9e118a1fcfa1e6857cd04fb9e22cf7574174263a9cc4d96272eb255fad6e73e233411518a1b401120e9e6bcd28f477c7bcc5be4d89e6c4cb2cf1b243a9a5527c64aa7229e39332dda2c12f0458f075febb6063aae1350a550d6871ba3bd9b3731c8bb0fa6c7dd5e4bd2f898772a3e1074c83a2528af34c41024b2633056f638968ea3b39dc53bcf0b060320280857db805dc0db0d4aed7e3a49a4ef7427c32b7b944e001245255999d566fe080f21d96b6914dc0147e24da094be9a8b47a7e4efaccd11ac01d306c9b07d4153fb08d47b7296add7dc35742c560eea1baafdf79c09deea4c1764bdf5216ae4ff9a0a9d4da54b2d97da43a1ff66e4076a344a69711fa7396e8107607e pPrime12 (by decide +kernel)
  have h1 : Nat.Prime 0xb9a6200552919769717fbdc2a3a047686aa787e85b837598a11f0815aca4bb707b6bd951ce80c55b4db14c17d86365f710b07562e4af08b28f5f5202d7643cfcc93377b5b914629c0358cb2d0a4e89faa49543ab661489186abf5d6e6ac428936c24f3c0f0d87e987d36215fbf21460b768ccc91d5c84d549d859701b3fb1d03c7b0dd2c91f59ea1f29e9f9d999802183fcf6cd69877d59fb44256850284d87bc5a8872564816df4b0078ef075b4a781cbb3749b907448271b4a13c4ba21025ed30956c74d3b3d5fa695492138a2c302678071d77a4908f7283ac7bb04f95351fb5dca199e5d780192b74744a041d5157e44c368a129e86ece5070bc39e0396341ac23821e6b0fc05f71b4363891da0f144dd369a4617284c243aca4ce4ef9d0cae17dbbee65480dcd64d1 := certify 0xa55efd91ebf6e07cda2a70ab11a9ead48123c0fc257c061babea5c624af4bedf189f4c5d0b950e33cfa92c19f38388f04b04123f1d6ad147ff756960eb797487a80ee72b76d2355d058657f0935ab5b41beff52fa350b240c134b9dc08dc79efc4ae38f71e4894aafc9c705340a9aaa8c39b64e0e3692b1514f08334e9362c7ca53eafffad23d98d8814a56050e8bbe35809bbb0b63864e596600bc7c081f90b24cc82bbb0cd9c57da324e98349a9965b56a0b0d0c9ae8ed9a07cd89afed65e0a2913c33c10c846e4e2a83a4231c4bbf13362c92ea6c7422900808d268b0325c94d9d986bfc27a74993c62fdbd2837238524383652195a9e1ea2d0846c7c0d92fa1b931153fdacf5768dde7b8cbd83cc0c84553134d499368af340d0e59049b8d0f61e09325e0f98a7380f 0x80705b47cfef041bfbc457afb3869d629a18d8a785ac1e525b4c36848e99166d363afb98ad25634075ee6e9a6705dcd71d4242355456b9a821cac030110802893ad729286360529f070defd9e2e34f932f03a04dbd02b1fb4482d79b546905f2b5523e691a571df2d91738f047479c5f8bfa6cd5d6ef798fe48b49ffe15da0655a49f714b0b8f3371215415c3644df49492176538384a896e7ece9beedb4d1336bc48ebfd87f11fb6bf79349145356eee9503cf058b8f1367792f01309a1e3ae750691bb7c353e684785f06382b708272732887fef771b6c645c7a660ec74ae5f91dcad4ff396f8babd28686c1ea9cb54ca65862448e0a2d35403c770f8b3848b67968b89f7f2a4fbf28be5dfe9ff1262b59b0f17906a479ed1c3c4ccebd405ef31151b5b28e223c30f06 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x49bc1c35128662e7a9fc9448f884f4b76fa5c7d8930c0fc7ad29e3eb56da94e51cbeef3e3c819aa082ead49057b9a584865774e3ab9d1abc04ee56dedd4ff418be1ad77a4c326490bcbb8af3f9e100596c2e245031cf3210d5674b8e651735f321c567b1a1308a4dceed7e37d02e438c78c2bf7a4783b434ef2078fdc8281c70da52f6489ce7b36e494fa6e213cb7139e3d23b20baea6fd843faf93cf015eb5f2ee56998c0a513e275c91ae637f4698ff45e06ce7cd21f68cce5f19cf8d7f4e61dd8852c97d6467e4feb1a1d128491e90f1205dddab559d1099b47189b079b78f6e5cded75b478d3c3af689539d473dcd600418a1c365049e7d27510bfe4f1e4fbb71332f58aaebad536a69ad3fd7b0b780b40d89e69f69dd68c68e774d0391678a98405e6f69b4b8977492bc8b25bf := certify 0x0 0x3480996f61656cc8203018943970683f69e3ea3529486f10dc9207c0c40620836ff9ade0b4a2b121264ea985ecf1862eb384c87022782820c90ee6357cf5665dac4931cd64c8250bee97b52ce02bb5a042c7c64ce76dc11ad9d0e5ae3357cb776b80a80ad55ddb5a397417558dc39ba16c26055c8ccac508d353a9cbda3dc147a6cfff6f8c190f413c2d90def4f05b93f3f847e99c058e066621faf27d02c09101e0678ac28bbf37f29cf28952f811449151bd25c33ea183ab133ec12cc2c7827f17e9b5fc32d51d7645b6cdae79c9970e17bf3aefe4dbef2ade6909548402e28052f754513fb65cd8b465b5d6acdc2ca0caa191361c180df7ac0a54fd3454b0be5bf10d430eccd05f6a63f32581c033e4d8dc7e4ff58efc4557d228945acee628421fbd8e98131c66ebb1fa8b41827 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x8e92ba8a9ed1d93df1af62b91889152eb0e18d6bc454528317d3ffb40cf0a5e70295309956fe99fc5d241103199ff70b3fc31b0438d4c6b18d88d9f8eded98fbd795e6a579557073dceea1adc02a0face82d3837104fa1ce8ca2bb185577e1511e4cb38076acdb6c731d370deb89749c9d80903d7047a9725a5fc9f2b6058efe36266a36676403f23fc103af24465feeef838054496b4e430a3dcaf8d184257ff24cd57478f34fe2fa6ecc8586838c46ac3c09c2ab75d9a2732cc170fb5e5c045406f2250092cdf4d33b7057938b3613d6811e8d475c94ea25e6f5fb36ff0f52223811c87dbdbd9641867288bc979a0a1217e94de6d10d3b79573e2c726c082bb963c4edd27dc16e1f9e59f197e1e4ed0df67d966603ac7151a815c2bff2e7aef21902b57e880243f05a984bc48c001a9 := certify 0x6f102fbdaff617eacde56cdb880e38a03e03139853813868cad31267ce135d286639d3331f5c7d04eadae639ad446c58a4cdcddf637c964dccb936f179e6d048e0d824c28c17ccdb1bc091a655e3d487efbaa15a43d2f85370db908b351414fb97e0e723f296eb9ba1e5c5129cf5ffa974d0f38c993026c32bf457c1b6ff50adfad4fe075a55cd16a146738ad74f9e801ff8f125cd83ccf54475199eca6bcf848a938b0ad8c0046bccd1af5401a2963c68d40a1f4fc6e3e45b4c77beeaa7f5ea05f710e13ab5f4fece96a5bd97fae6749a005e368d2573db14ff4430b7bb18255259e2dd0af7b2c7a93f548160d9e70bc3abc484dafe461145d6cea9be5f1c65182a0bffd89345d312e0526492d808e56f606702ebde447cd28f0ca8cc95f3ea557d11385ee3247c2b15640a28f15b1a9 0x4093fb41f788c17c025d53119ae79c8d1f5c40c2e18750d86b53231497a18aff200f9ffbfe28e46d77c3d3125ec72a901d358ddafc506bb1fa8e044af8b3888496578032e41b44fe833cc18d62a36adc327c9e37324e1a8b4d6d6e546b65cbdb96a23d6f5057cf8ee89160c358c08060a865a44d8dacf5b42eb3274251605db562375673c03d63b45e31c65e3c18fcd3b265b683eeae803f6ba1fe1200cc316dac4b2bbbe40655f85009e79fbdb059ee5dd377e3a24d991f1b8ab63338951b715e7d60467acb0c909a4fff9203906d6fa1efdedc1941214fb55d7062b8eea0085b50c46adbb65ac456d02000d9635e4bfbd8a9d0366f5f4ddbd19a000e0167c3c619271c495507452480203c19c4f8462eb147b62477a70d8abffd3ee1635dbe6394f1d87760997129c292deb59cc8e24 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x8c5c604d7022841d141549b3561826a3568cd912ef55fbc29157bc9520db55c2f4473bc533cc502a272f32a2cdb6192f1c5a5bd247fe75867fd738796c833073607f3fce95fa364f2eb456a4a3e813ef8d7aa738db521e3a4b4ee4e942d44ae640b9e508aad381568fead86922d92df6a52877e145d6f61543699a82d8db4e3bf17d640216ec08b3be97b75b38669519e3b7e864431c27b635487c9f5609eccc7212f705bada8cb4f8c97167f54cc3954c7a18fc1796a256ef34e7ae8357b13b617dddb9e6417fa6fa91759fd5101309dfb53a8095775780611316cccb130ccf3383243da3424cc4016ad1225613369c429adda461c820057e0afe7d5ed2ca143449f77c55f5d695d5f7a4e8c3d43b29a0ad02edc45d3e45bb956a51894f1071218f298f4ba5e54967b4ef04c05594c4ccbb17d354267 := certify 0x871df21a03ae0ed8fbd461509d8c7b618fe384fa63035083bd03624e40d29eb43f45c65b879245fbad25dc0ec30bc01a7517f86fc5f8d89e886fba305ef9db1e70f87893dadaa9d5ad9de714f011474ff811725ebac71a7ab8ecff49f1cc03508a0fc69aa4d369a40b5d124fec4dfabe7d9f14cdbd0f47a61800e304d1f581e8c87859e4510e98b45d77e9911275a463b7c583612d6c5de72599536cf3d3a28448c13eb01f995cd1d415448838299abb47a327a6f5d58b7aedf116e242a182975f173c384290351faa5f4de47e0fcc98a5c284ec253787ab76ef2f6d1a92c5e74b6fb90b407ef3b4fa5b5d9adca70b67db9987058efcb9d45cf10d542aefae81d7b8935c4324190e093fc3c7be5ac152908c5e959f112b126cd584672eed29dfffdd4edfa8e96db532b5ebc9632633768f9eec195600b 0x246c30765d7e90840c0b0d4aa66205dec3212114f191221bef01008769ba44fb68c1629fb1cda8611ec4d890c7fafc6a7ff58efb6fcf07a76dd3b759c9be588db8e5e41a4d6b729ca383708a219b34a533fdad654ea9d6e404e1eb0bf88741e8f43cc63ad5872c7b6a79ce61ac243326441f6f7294cb2d14b34a94bb95096e17ff67147e95636af39722731177a60796c2b60e4a2ea6d1be4d80cfe8af34cc0a536849e8ccee8ebf549df96ae72b866e324706246219e02d62329cfa620998ee64fc3900e85017106196d4b51580f4f21062611e4b7ac701e5c708740948685b3a12739372f82c9b2992bdda1f6f373132e0e8adc8e295f713974f8f7583e950f67ca272a9759c69dfa048ef19e06db9184edacff5e6e05ea71cd7f9f5035ed83839356ff5fd4482877dbf4a5dfe0671a8faee314a2fc h3 (by decide +kernel)
  have h5 : Nat.Prime 0xcc4dd90fa2767440ca0ccede923aa820737a5742591dfb69bd8b9add7e319b122e448133a50600b024b17b37498a9e18a362bb4f4872d3c3b63f49640dbf3396f1e4b304223b661a0f68fa4801a9fddaafbe41ffb1458009cc5433b7e19bf435bef1c4add84567cfa14d5fc9585b6fbc7c174fb31657c783f0f520d89db6aa2acb5e4b66caca231e634570d89947683765905986e27eeadf49f62d68b40684ad49fef1fd4847a050025096e117203af1fcaa458f645fde49a591404b7290e436b69ed682c8a9a0e53ba69b4d33dfd66bdeee9c4b9a0f9d92779969434e1896b202f23f05f404e6f151afc30d4a245cffeff85a4cc3f05c281c83fc8cf96914dc6a5d18289424fa468a190061d4258e9ec81c0a3a2e9f6285fbcf84bf9de13892080484b7d9fbeea84b6b3c63ded2bf719a6116793bbf2fa185f3 := certify 0x848009350b7eed5257f9967524a378d4149b8e42590fa18f8315ce765633524fad62421bf0f1b3afa4f8ee6c42264dc20ec79486b466c1ed970c9f120154a91f109e54c6a86359e0ca598f90c30a3b912a6adf2941096e6b01bc1ad161223580889c63e45542a32f5a2f80f055b99997b1a153cea16d83e39f9ab78519d955c358b772c48dc01dafdc2680bf1fc5d668efeae75d8bdf71cab2a4911d34f6dcb991ebc1c6aa0b65fba7117c0f3f4101c445f00ba485bc888b6a564ee9c272979077f38a0078bfc816573724e6ff812eef3a45b05e22550a2f44a707966a27246f766add8edd7964dcfa6d5c602744e833151771c7e8d1d5fb4776c1ee0b259e894fbf96ce48b3b1a1cc73b8dbf7fbde27ef9b7279d730f150bc14c0b9f3c2a8b4f1f0d09176fd63c430606e9d188a3a8dcbc43be142eddfdb89dd 0x62d8a2bed18a1692c0dcbd7d652f2fe39ae3e2ceefc139d9aefc97d134deee3f157aa80e84f06c2d3362eb7a12571b37694a3d934df99c20032e295e2d87603d27af80abedae0ada49dbe649a9c75beffc220b1a1343d593d5a7db208c293575e277128927c4be5c3999b7cce7573c86fd88495eedd983b60bb56686236266582e6480f6d0d3a2f38c29608ad98cdbe8d91d9400b3b6af5415b2c3a63934e66d37352103ef79d3ba2ceeab537c69d13e71f14206d187fcefa09bff528d0885cc52eadf23ee838b749ce7217633b86149e2c881b47bba854761dbe7da643350fb234add2b78f3a428330a0f21f7302296e9783dfab1a60416bc7c1558e148ef569039e522aa0ba82463100e845f8afe9eafc0b4e962bc063e51deb5503ce077daa8e41285c12f5887920f1f458b1637b782a97c0115e28c250f5f h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1166dade1da2a60e1e349c03f1477f71f71fd5eab814455a4a7c828118e7982a81a66038d5bf7613ba5508737ed44d47385b95b80642d0854dd3819b3acf5884c3d7ac293a6df9cc67484e9a57a8bc4eb023332052559ef17efd995acde329d873a552e2fb45246d66a1a12c45a8d8b70385f8630c48f15b6e9021e155a26d762fa4571b5b8e62b6ab19b778edd4e2355c27e060b50801dd4536959c4fc39e565f67cefd7f80ed6ac0e41a56a6ec7984aa79d66506417fe1e6441e8ebfa1bc74104458a8632fd0a7702974b4a0068a33d4d3866cab8e0158e5231b63f1b3686c1895a91c6ba6f7b2eb75f30ba7c21973eafbad53a19ee2574a155e6f9bd7dddb225ff8b965424e518be92fbee9dae37ec4463705940600a0c759319fbb596c5776dea0fa1546a0750b3b168b5b58d0731ef2c9daef15591f5072842e343771 := certify 0xa34df1c3b4ab10484a1ea20bfcc32a9bf3ee1236adeec80ccb838a96b677043888384a30179b5fb744e1a5377d726d5cbebd0b184ae4ed99275f2bba417775254173277e1bba981aef1ec147558e30fda400faf78b1d0641b49e72a1f5fbe2e478d7de56c5f6534028cb72392e663a10be42ae1ec0a86b9c8298105baed03e2a7fad9b0cbf972e9be0f4ca3c62a3795788395586bf123ce9ca6fc22eda3cde7ce23ff819f7f4d8c628ed4185119a31fa21e34198c7ed2b335f43509c797598a3f9bff2c62054fb9b2a019932a17fa120633bdbeb8c2fd9cbfa86bc2a0e82261c06b00b8262e1770e524e358d19e5bcdbb98356b868f607862e959595620e1a8d524bc061a2b17ad2b610d894a20ca056731479a509f8f7afc145905c28be45db15ea199fc2dbeabf62fe281250b0f90e397010ba6e33b2299f3e325d40820 0x42fa6482760d3f7af8510e2bddbb98a423bd431bff4fdbeb4169854231b41cc7fa783b20d5af5c7fb3b5fb96b4f9294a7eb45748ce777f6608d5fec1456c6a3019514a224089db1886eb29ab3860ecef8e1123b243046255fc6cb061d0b5bee3bd7e9003bd9ddb7352282b198fafd265dff64d2695994e9431f2d776e9dc8fc6db9a9acdece2e305226f4a148b1b730e2330a4dadc7907a8027aede89b451c15479fef8d42c8fdbd93336924806ab1dc92ba2d6799deebdf3fe76cbccebb43ae272d2a077953240759b881f2878a78edee61edb5127d5eda07a6b1b875a03a28f0d4ec5d8f98549789fe52e8137a929e3111079b18c4414e859593fb8fb927444b7e8113347d39837f3971e9ae60bf748c79afe5ebc57d23c57b43ec097905cef1918020f30de0793500b675db1551dec3bd19345cb65f3ef4412ac757fb3 h5 (by decide +kernel)
  exact certify 0x837941b5f6f17fbd96c738af04f839ae1f1aaf8a614f0a9b73f9a2806de68358b1e8a847786852a3b3c3a0720673fffb76ed4863a2572fc1502e604be1cc8778317262e93d60bedede6fc23b3ba4d4eace7acb80f59b9a36bed203973b1a7e7a1e69c6680948f71a45b18fa49faa4da5760ab67225227806165d20a9e09c3cd89b3980d8dfe4686765fc577f22b3106ba0d547f6676fbe56089af7a845df824c540f182160034413c12f5c7fc8973f55fb731746ac0decdd7cbeb2a95eef1a32cfda262e95271a07b4d723a10379500811d2a6c099b75d0328a8016bac5f095608ea0c12cb3e6ad14a9b4c816f5b0d4a3be1fb9f77f3a49bfbd69869ec5278e576cb7c88bf979c854163fcdb970180d65f702ace6c174d40412d910f9a654c40545f34f07e261f74e87b18618ce4f5cb95aba557c7ce53553f0d5c36bec8d36a 0x18f8a9a0efb895bfc193f8713a940b27123036d6f963a85ee10e1f9a5437ce2968c829ad7d4ddd5aadac9666adfcd2590c41d5af78b990d6d41937c0792306684fbb8e6fb4b6c3fc2df5623426ffa8e748d86d61a70c950341045b0ee904a6c70d2238e1e462860119b43cf67c464ed46b1e3a0b5237951aa3c76e47656b698942db343d51b98beefc1a2ff012ee8158980877c51c559711985e28ece61f9baf27b1abe1ec77ddd2757be38e0da9b6d375a9c28b560f0c2838d54f6717c22fba0268c52f9b28587b75328df6c92197c68bfe385d2d6ece334959e354b045edc1f2ba21c09795b12278c0cf083b5307288d6942c08c578430ca3e81d8190adf41f49c17f9f40b9332be17698240dd16c4f4cbbbd5ece3e03d213dc9541397e7e2b0f2ac94b10437bdf1dd2c74063f9e2a49ff91178b689153c16b2406b1602db54 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime14 : Nat.Prime 0x1f55a6883163f01a9311eadef6a2442c6c7fb8892d24cdf825cde599aef600ceed842d2d98f8f1ddf954aa55b04331547e13146f848f06c906d7433b6c322a6c57a93e7ec9198486fc29abdd8e922f00fecb659a615cffc6990b21942bdc885195200c63eb0bed326f9d39c6c1cb75cf83858ba97c037207d173406d4f035a7873c42cb8f112c18118e8ccff46161870603960ae234dd938cbba75386438625162b2af86b0bdc45b835caca61cfb16a5cf3bbc42fd222bfd8ff2953f5937433fcc38f1dfc8dfa68f36457846c2fef3937272b45370a9688a97bd856b32452ed40e90174b8dac6e83832c1c47386b2d33d1f24fe9f0625e5066a5d29fb2d89a1ab2a7ff8723779e9f198c51c1b0b7b82e2d5cbe0b1916bad20062421e3859cc0c04ecefead166235673a7b56773ba4e6531522c16b79a922203de28c9dcd3ed64094d4eb5b61501270f2157ac2ea2faea8e16597b9e0b4dde8faeb7d383c39e6a4d91eb977d := by
  have h0 : Nat.Prime 0x43f1bd310aaa2845f1f80da255ad168e8eeff5284f63a78baa0175c50126e96c00cf84c410b3298cc53f573c0013f84d81fff888f0341a2be66eff53bfc6077ff9af0221c6325a79d0c7bde497a021e264b0a373e3f06cd2ad01b6669e0dc1476f8260a91c2d859b455eb56c3d68614ccb39f1a0ec3c821bab673244902cad4e9a427299a1412714737bec0f616bb80af2d5f30e5e7ba85579e7fff3fc204a652741b101a72a1bf3df84294545ef94ea4b9bd25f5165ab12ce69a50475845a96d85e3627416d357805e63441eba889bbda388ebf0f2932564681cba68d28ed8a88ac4ce2a412292cdd3e1c67b047c73058a82ea6f567d28fe9ebee5a3a155d60dca4a683098e7c842bcd68a0b9f1a57799d68b37bb479b9130c7307ed1be8004c056a07d5655313207371894712bf7cc45814b8c3f3689b3fadda0ce74edd2bff27 := certify 0x25155479025bfd432a0e7ec287957eada83cef08481628f22878dcb879a709f290e5e23fdbc7376728baa8d704d2600937e90c7eec1c1efa25639e8465bc28b9d1be1a56c992fcf6eb44295fc482db68063f4f0370891675d7d465ecd1230ba2db744b5a303dc3d79987919381b0ed70d29330de5ebd92b9618b3124b498a29f8b4b839d2aa60bea5337acb1059cce1ebf91e2e99800cd77f0b6f7df12bd7f18b36d4c98d61b75a6c944c7644d83a8e937d713677f549e336f62969164c1184c99a4a20a9b9937fd47a0572578d98c664773525d532024a0f23f768a60bd0cdaac00016b7fbe5b24a3946f0c6139ff83f067886535eb2351fed976bafa604ee6be79585c5e9d80dfb08b00508727eff206922f9a3e335d5cacb4186b4c5d596e873a4abbbd3f8c47b6ddbc2aad85996688de19b4404498302ebfdfd661946099118 0x9f0dc5d57e12b85b8e9cabbdfdafd7622ed2909d24f91788673555eae5fe7b8efcf7b98065b02035ede7fe8fdf37e999de26b3e8e4394f76f96932caa557818cdf65d9b7f8c2314db58e53652008c7bba38ca1c97f0e8e7d54e945b26bbda528d41f94b631085d050f51b0559a6bfd47ad9ba4e06a6a93d9eda1d0c220de39bc49c2371cce2abf01e7ed9c6324dae273ab0085951e5cf0472c5d87644776e4c5d4fca781ad5937bc2cf1ae3b63c088cb8bc72d52d40980e2efe89d81e5e50568679f1857cdc08aaca24af5b88038671690c1e46048b36971e7279f8c5056eb262bdacd7fdab7d196d8426e7fb24dae3b5d1764ac66a3389979b64a041a165066fb4caa448d31893f555737fbdcfc138b9bdeab6c725eb587f3a7b7b29b3d6468dee1a68d9e06932706b14ac672d0b56eb37b475e3c638fe5fa4e305388f28a45ec pPrime13 (by decide +kernel)
  have h1 : Nat.Prime 0xb96755d222a9f1855d1670b448ea20dd61eaa969cf225ee10c179bed63f4be53c6f644b943d1e41130fda77aa9f67e3f000d0ba12bf52caa6afc4299f7fdcfd726c39e414964c70307c60c1c15ffe67655e24105ecadbff3a237fc4a64aa68b97e3834e375f3f7e4827b3fef2c5124021d4e4d68aea1dcc8a0e7c91b37aae9a9cccff1d758165933be60d756b84680656043f10de5b24e87be77225f36addd01a5f249eaa828e06afe83ffc0c775385587c4a449072e522ad093d8b3b01b406cbfbdb8cd19fd28b13acebb63798d2dd7cb78689da0b1050583fedf7083a25c2a574a784cf9efd623e9b3dfe22aeaee7f9f26d905002aeb798045ba1a7c0b765be3cf4b882d5a23df71118c20f0a0049ed49adb2b61bdae86d7a93f2e353dde932df0b58307cd4d11ad51c989e9c60561cbeec695d8c8a1775f7d6b4e20f2ce102dc42d := certify 0xac346d8620ee580833986cf4354f966f7e1f477d15241b794e8d3a9e99acb4d33c991c2b207a7f9252a9692589ef009a5f1c6165d01a21e34cc0e12b174b5c584ebe6b81b06d0bddf22261c4d52d38955b91cf0adc2578bea2e8dc2e45dc29c3256467e9bead0dbe6ccbfddd3865761221bfac1dec18850e3f7a626428b0778e7f8b51ff7e5416251fc2087c2eba49e194b736514021676760792d7e25ebca4fbb7986f66aba4aefb8059adaa0988c88103a5d61dbe04a768a731cbc13520f793a42077b1c023608ae4cd025bfae1ae26b5f46b08715e2ec30a721008ac79be4289f9176c527a573136425399fac832ab35ceff8b0aaf29bec08d478a1ba82b5acb1fa51d758936d43859d348b17354821c01c96b5e8361b658fcf14f5de8c78635879d51150433465115015c386386ef68849b36de01cd67207bd7945b5e109343a29 0x85ace9b031a115d32de3361d72611062e87ca7b05cffeda09d153d8dbdb70ab68802c0393bc00edb5e8dcedd9f6fce1f488f5d767b8270bded8dae41eba4806b5b2a3fb39792d85ffc5875b0bd4de76ee85e292f550b73024cd7be2fadfed2683126fe578970ea68c16c8fb3c98ff9d94d2fb5ca2effa9f9968dd02f04af66743fccd895024ecf3bb125e75c3b951bea5e6aa7dba8b5c8d8589086a18a9aa6a4c36cb94a326a2f9dace072b8bf5d51adb8b9c890be6453bce6ae847fcf486924959a8bb84a2831731a760486c398c814dda660ce2e306f5c8cb8fe8bebcadf7cb7d9474bc19f62b283a205cbf30d87d8350baf2c99e3c7cf371c9e56c558b7610fc53f15ada6e72b64b91a7b10dbe4bb998fbfa37adde206e4a081cc93a3358e234fc093e37f02a5ec168e95e8003141840ff5e768d0f2d89b3b55837d9dd4259dd4e5 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x279c80112f39385a1633e9bdede6c6dc057318b906e2f8bec9fa5f1a7b658c690d7e97163fe99d108681c85a1204e9aeaa39a4f2a50a0549f5c35f7529234a165235a77dc0c6f1fa9afe86dd0fa0d6d8e011d8313a7711cd75c9d0a37b9f15a7414a5e516951b0d80950493ac8ee8bc2c36953d5c7096d82cc99adf5e1301bfeed92e6e3dfc2bc8883050dab69284bf670308ede2aa1f7659eb873d68515911d08fb00c8e554133b5fb393ae0257dab5c2b9bfb45e0a74a6d80f41110f4ba9f0ce1ec1758a1049b5ec05615054d1abbf602617cddd30ea4ac55ded3312e1fc6158c4c33270b489b9e6883399423b4ed090dae1ba385e4e8bae79a98a7902956484f89555f11c766622692d7ecb0747fc47f3a87770e47ac85064e69484159fd0d4346d5878cf6bb349723a54356b2705bc2029ae31b6c0273e005188c2bab7600ba329e9ffe93067b20bf891fbd := certify 0x18d854547d82dbc19cee5d4dd1078649279877413fe68eec9f960c8d8b42ffdf6b685d04b1f536a4f89906d7463a3cf08c9c2b100f3bd20cdd00053949d72fb22891b20e5d3b30db5a3c83f76072929f87b4ccd50a846ecf624db64bc45b87daba3d9b742cef4c5d8968640c660d45becd7d132e10cb2423cb6f8108cc190ebd5e23bcedd2718ea83a05a4a4b4303ddefc6abea6bc4d8642d1f1dd8954e4a71fdb262c3efafc19d912c8ce8991f7c3f9166fbf5fc385df62d97087b356f2a1640730df0a2f66f4cba36d21a5a73d4987341244260672a8b97ddeac8dbb3b45646bf7c91800ec8c96817ba7d3d675cc894c9ddd491e61d816b7911f98ee4244894e7903d1a4f8b5a8c4485bf6c0d7a3bf9b0c935edfb569d5f96819e5fd8ad630455a49075e269008bf85aad1d59ed162113cc8e3a3407cfb092f53ba3ff9a91610189738c20f756c381b0b84422 0xc1caa4748487336097379e525b47f6ea1cae336318a5d13e1ac4ddac4dbc13677aa8d7a2f4fcb63c4bc582c91329f5f3bac5784003bf269e4e9f13d2ac5e24602b89fdfed7263e0d599cb5d6949c1f4e001214d694227e9679ae9e46b9c43ab3fc4b4eb16fb2a69d7e3bc57b2705eda8dc3c97dd117c668d6ae5aa9e56fed62d0c44da2ffa521f3fc169379fcd8501a9474b11c10942209e4e1e7cfcb7f355ca2c25c11689f63cfd0afedf2ffb84be598fa84e0966eab0e7df422ffda088160b5d82f26c91dc74625454663b0c64b894ef070c9c08e4adb7391865e9dd95adbb24b6d251e11a45bb7f77ea4b97e96ed1d733a38274b0b764bf66e7ed0dfeda3b0478d9cd2c873425eb5643264012e93cb1967d3e656300ea74bf029a103d3dcef13bbca3179d8b978e061b5ad77712b0308007af57b51a9b6de6f71347ff5dc31290d397c5cc597c345568a044 h1 (by decide +kernel)
  have h3 : Nat.Prime 0xaa0acc0279d68c193b5519bd4bbeb3ed57d8aacc966870725b61695565636fe11734097e3aee90ef16a5cdbc01ff8c039f010fa487154a117fda06acb28d5f0369880ed4ad66e3fe277e47a88ffd3ce42629ecee7a5fbb64925c39390c59f7136be036465f35163d1ea81ebfb095caeec9c9fd1eaeade93960c1960eb2abdd2ad24bdfc85ce4534b37fab699c8fec84e1357602f38ac672f669300859bc22b7b6166272ac4155a9654d0f009c89e0b89d31107ab7bdd4964ca1e23c61d9e8701b5319c5d385de53ccd85232e58015d101b2650fd89e5b8a25512fa84fdc2f592797e2ae675086f658db47f538fda8ffb68b26b2d1139126240eadc99c448114850329fe58f5cd21da08aa186c0572e7dff2927a34b172ff85943993558ea4e98fd1a1ff348b8b71304d9f75b35c1a9d487f4e6d4c428ce3ebd22930d3a0775031418c19ac56f1872a8bc633a381dd931b := certify 0x476bb60750b900adc59848077eed91ee49e5ea0efd6c48d6ad0afbd0eaf0efefb675941384db0818e8429abb1697b1db736177220c93d7e462c1af76bb17a6e6eb31abc5689a6afa42932dccba9eeae1d607f432c3feb22128b74c07f3cf6472a66bb9b923191db03a4f0ff82d6596a91f9a15911848ce27c6bc7d9fc47f44cc60774d4a3be78bfe4451c540a13e38e18be3300aaa8b85d666845bb3fd9f46df3f0a1c7304bde6be7419610e4fead5f1c92eb61dac6a16a54113b7dc4161c83b2f1e89e1159049ba66cff93e94a96e807c8477d6f1e77a8bac4debf196a93150ae1b8122dd31fe962e48f53d5990955d3d6111b4b0c0a52003df12769c8bb1f367a2df2efe8ff2a61a70c9135d7cfd2db917dd68ed1287514236887811deba01e71c39f1c885db0a1c0695399854592605acd72eb54897afe046a9195d1f719c6c0400b41ad06bcc1d83e44bc9a10939b 0x5b067942e82d1e1ef32d78a5e1f31d1976e28dcacb4321f8ff4f9c609bb5a17e5f355302d47178fe7cb7b16a4e46e1aff22fb366eda4f763d36058c5f2510b366c838ebfc09ec86764b6bd669528b79b753279f53935c8cee3f0afbfaf2cfa4e1dc094c4d350845ededc3bcf272d4ae66cf1339bf1113fea7021b4bf5b92ed0fadb8d936c302ff68f57f65ca32aa1a242f2997b5cd2389ea4ee7d8e0fdb971cb14a31495cab25d661c94dfb388224f98a5d234fcaa7e90e6fe193a64f3dc993f2e844b6631e8eb05ffdc504f393030a3bef5d225f35a3eab296657e04e9eeb8f08d2df4a3d955feb1a5c0b719b75ca72e3407b2cde28805363c340459538d0641c45593885aab99f17b48e3c380eacdf8a6fd857dd3199db6903feeda5071c6cc4c8536481f410e11e48a0b8aab875e254b30f3d2b0d1234fb486ba3c17bb9c32b45c3a7613fd28d92df959531b953083 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x9db812ea1c35ded5a878e00eba317846ca4f3867a6999df9760889f33ab0eff887ff9a4169739280831970756d16bec5add4fcd971f3aa6cb0546c3caa1c765de13098e5a9439ff8c8674d8b81084ebbab85710af51f21ec9344afefd1e66910b89e0aaf8095bc40e87aa17bc88bf5cf04a74c7395a66c81a84590adf8eca9f12736c589ad88e07a588fc3186060a38d488e1e6704c99a9f5d54c4c561a02f282ca1dea6206bd192c120e0b6c87b887f3e54b830b33ce3569755dff72d30c3e7b46e5589070cc90be0f4db9413898f59f30cb7306499601eba2bcb4eb6a5587fdebdfdd0396f9abae72ee1eb99cc7f141ad5a330dedf354017f989398c182406230e4ef68bc3b1713f57a3d11f269cb23c1bc221604fe34d3aa0f5bc21a21ee3449c305454077f7536eaa9726c2c4811fc3d22977f5c9576d4538ebb1190215a13af3dcc948d1c63fbe7f5a2cec4283efe92a56b05 := certify 0x2cc36ff2605fb7530f87261ebfb3e06b3171da320d2a290f8b2f6a27383cdafe03dd3f597d59dc2cf43af47815ee94a0ca7f76735bd2e26d880af7726ab8f663521bea36157d845496a4d643a00ba2e7b193b7b80ef151986bd4312a1f634b07684c758cac490cd3df40b7c5da8f8f6a6d6f946f6d4841c65d7f90d951d6b0ad118b8f98a747c36eb99ba532c0c668c16a5c1fee40ecf9569ff84d208f9f8569a88697e4e5e284dd8aaffdb958a0538bca43ded6d0e06369c90c0107017df100918b1feac82ccc941f6ad8b33caa809dce46bde5138b173686ffa7b534c9682b864e6f1c1f55012b6de90f38dbf07101c16bef6482e7eabe969a8ccba17833371468b8b550d19e613fa79fbadfe1f350ff32fe88b0249b462e7df3292ba24037c64baadf4e510b234169086132fdba46a069244bd38a9389939eed7c9677def30fc018e8e1cf3e2235e81b3eb607f55b3ec202ef0f 0x822bab1773c6a338ea516c4184d1c02d29278ac19029102b394c0ae7673f31ec770b4b987cf7116b0b6388db292abb6009afdc02c01fa5bf8d633c36d5c664ac5ecec7ad1e70d4efb1c93040eff5f0ea994e588a5e662569b7f54c28b35bc7cede999e7543f9d1a67d150940fbe300f976e49c201a0d70680d643ed2d5baf77d577867cfbe35426c5835de738ffdb255771547dca98e5b69db200f48d4aa601bc3d6d95e6ff44807fd155e43e82aa1efb8795ba430e5b1decb50fbf7db84d8fbcd5bec068319814ecd720f355716abfefd6b42d14dd02457ed6ff27a2d795096af0f483297a2ca565262920eb069575f7582f1450cb3c270769ae895cdb67f8d460552066b8daa655fe6fd8e1cdea5a4d000cea4fa32463ad0dc61337e3f19cd8fbeb4211fba8ac8c3905a752a804965b6ca92676a54b9072c0f84aa51c847f44f8b8aeb207dda5fdab046d3f6e71f4776efabe160 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x8709fe03e8cce37770a6f670c03c153342e29e400029130f003b9bb1bd3ec72015a8caa8849f93925d422574f897505b85ee2e5252e802a6db7f404817c31ced9330e8fffa45b9ee999eb99d0a400f420be16e3baf9ecd5864daa4e5a4a91c62d1c4432c9722cc8f61f1c7d26c94d8d433166f7f325d713646cef03fccbc7ec839ac128546f5a6a8c0bdba0eb4809ee87452daabc1c73dec7460fc38e748252f7520b665a8a0eed093a9a4c427c6fba2b43ddaea5873ef8340b988a0cd16e7e4b6439f08ee68b7d906ba2894bc48db22fb225d9aa2f36b2d87fe943b3538c3f57eb45133bb86f633b37fc7254c8c8c301a14f1fdea433059947491a1f29b322700f58a56e44cba83e3302d7507a8884ccc703d46ba190af36e9f6fff66d24f7dddbbb19d2586f870a0a5233b87dd91ef226563166c090af07d448411ffa64145f5db7498337230b7a28baac3287fca27060e9149af2e06ab099f := certify 0x1246fc2b503a3e16f6dd0e898c6b3dcbaf7e4c2e308df72d41ca77087708b7f84cca99171fa4b3ef6b0bde516da7f65d56e797ad4f3597e79cbe519021c284eceea0d9d71a3fe15ca6df564fa612f9d768ce71b3492a283501d662dee088ce263ba9a2590937ac0c2ea574c62e0f0bb759d289904870532ad6596789262b0acd3c80b8e2e757a21c89019c36af4457b73cef391565954e4dd98dcec9883c19cea989627b057e921cf25f448839c1863b799e19c4fec023edac1b351ca1d93b89427e5ed77e3c6c4b0e63b801207ebb5055247a935f73f535d1fc956e7544503c2e89eaebedb4d18def6bd021b58d0116cd8cc1ae3122ac749ca8a24f83e51e117763f820e4f39ee03225e445f410e2f3da3ec664ba51ea1833108acf1b1bb8c81a788cb060276682ffbc457cbf15b29a14f93ba1c17dd8acc9718dcbca6fa8b78fcf7fed9d9eb9826de2b3301ac2a1a40499a6815603c18e93e0 0x2beed1de43467c481fda3cc59c81e4976777cafa63a0140d2f9826b85307518776c35bcf7dd0eee3b2c0c541752f258c5dfedc695792e789e0f9f9e1fec836797c3660f42e86fd66f2880e412cf496daff96f2cbb3d1db78bef12fd94cb70b71d13049964e8d9fe5363eb234ea427e13ecf592bd9c0232c35cb4b697ba5aa02da2fe47d6c186889a9e0b73ae67adffacfcbb30494966602fbada02e978c8eab9f64f2690756d565c17dd08b7dcdfddf97be4a38f9ea18e1733bb8becb59ea90c1f87e59704a4438a175a6054ffa8d0c46b832fcb0575cd65253c5b9144274f6fdaec4c79aa946a0deeba6082e67bf6f956d522d8beb2dd7706cf86c362d15a1b612391a055cd4a389b83b86055bbf4744ba4fc3a8d409fb59fe2926cda7e5e15d904a694d1b63d5c82352252a504af6d1f08bba2133d18a78a233e174d979ef9e3f8af62d0065a4172af144236f62ed978554ee5c33536fc637e h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1821ef0e670356d17815f8d4f54bd1a40d7f252cb69cd63ab0b218d6e50876a25455a59bdedd3d01086502e306508963f6b6aadf18e8beda655dedccc8791dbadad2db4a7465e9a4face9d0f037e23c62875930bce68252fc9d9e9d09a88b57f3e02c328f3c93936188ef8c8d00c94996fec81b343eae18ac2fb453674e603fdc2f57bc940c2fa8a9b4e0d50f0d9d591938405a1a896750749641a44b0326e03b0cdc33a040b554407de765c383dc3193ffde45a0ff27c49822f0a3667f22ace80abfcaf6428179276d726d4b7e7bc1ec3f793b313ec070b231de483619d957ca7b39e73bfed97d03a6507f7647da17ecbeabd6d277ea1771daf8e99217d14d5119958bbec3088367d3434c925a323b6613434ccc55033dd9f4af28092b31e460243a0e2bc27647ebc5c74e040b110efed6e1c33d000fd32565dfc670bfe575c9b7e7f24e4185cf7481c7ed4817164d3349d511d539cb9ad37e1a32af4c7d663d := certify 0xac7153bcd46c06b6c002ab96c43cae2029fbdf9dbd907c2187f2bb5eb594fceaa2b4a4f3ffecf0b0c40f39f7ac4584385eeece455a63fbabec776b1fac9a06b9d1c5f5ccf21042af02e587ea28800546227043710e6ebf83b69289ba8d86317abd85d6a1d5bf4fd73c842be90d9baec4800bf25034909abfd657cc03339b709c6d9dbb2b61af88161f309bd9aba570b4b66c8cef20d83614cb34c755780f99519dfbcc793466dda62884abb62148a4a4e75636c4cdd5357bbe851eb00ca50e8749d882c4711b46536daed818f9feabba97ca50c74bed1e0f386638b2a7c2f72bac539d2d36708ea0f9fea0638e900abfe40fc266c5d768d6aab309de7f7e579941c904cb1f8d6870ba7afab7a0023e7b558514a233b1b7478b0171b44e3527cc64d0d17e8701107a4ef7cf1ae989a791b9044db21e7bc13775b7c39732533c9a1e70d82421733cef768b1fe8e0352535c7b10b5f9c4fc7b9ea4fd6cb0d67f6a3 0x7470cc4a5fa1906336ce6c8876b352bd8e51d9a6f900f8ef1d77163aa7e91cf8ceea0b8b5005102c7a158af0c92726f834438624f400e5a5c4ccee5dbd072ea6f39228c3ab5f9a3a3294b7d8f5ea5276a1443206af758e70ac46bc1c93de547f89cb62a6cd6e412638bd142a74e4181affba5ff64d839ae26f15ad6380bb3ddc71b75dca4c75a050f69474f111726f59aa225dbad2dd3ff8c361c4b4cf05db56889ef3b1f456640ff3694a4ed26201c3a941df97782a52056f154a7c18c745b3a94c453d29adb385ab76ae63abfe2031d56c0e6f49a2ec6f4af25048880323d8aad3693304691facef98a4a74fe7236fc8abf0f1e543a7458306fd671a4adca66f40596e7f4af0583862ef38e6f6f21c0624891cf8f33cc4e38842cda090e515568ed75abf42ab9cf320ce435e416873c34513e2c9ac8dbaeab414cbb3cfa97f27f6e39251e80ba99582bf57a1560e6f38c5903b400f35ece07caead71253b0 h5 (by decide +kernel)
  exact certify 0x1279284fc3dcd73b515a8ba63b096e6d30f8426926f95b77ded38c1553c5a550fc0245add61de23fadb26eec661a3a3e91b5fb4c4bf51000e4c1bbd8ba727c13a360698ba28a890a1327a451de0a8d155a0998b929a733c85778321a5ff611c60fe7462a9bc055044b1b3bdc4086700f1607ec16a85047b70cfd3df6f32efbe2e8cb40e8efe2b6b3ace3aa33fdf99f26edd18f1296e646c936016bc6c6888f277491afae09bfd3a1be269aa0bb58a044165423c0c03af347276fe0881c7e9e25f7ef40355bb16b8788a094f2d18ac1df1007a2f061f64f4a6d6fdf6bd9f9ef4cef78c318d43039ffce1becd38ff47f5386729cd99f0c8e5404f27300a169a982d37a629224a59e68c20da836ecb2a5d634f4674a5e34cefdb2161fab8d896e11adcc55c57e6bf36c474da5429147918ef6dd19a28feaada99654d91989fee46918627598aa552dc5f8e67f3bb397a7ae3dbc5183b42189e3815c1191a3eba119b0367f2710 0x1b5509f057ac63b21fb549d16074d0da65a7045689b32567cef935a9d3430d221afbeb5feec18f5159570ab342645960d976582c12153607bda20ba4a052ff5f5d40b56498144dabbe9c4e2c7bc432614b22f2b84c73e4381e7fdd4f5fb1b611a340259fe8b81ccf3bc65eadef48523c2b0bacf7b13484aec041ef4a7d6ff7bb70850b41b8c456019ac5244af62e437bd6752dd7e52dbad87da76953007e546a90b048b626d8bd1d3f475d7d837dbf6695daca2d30d524266280792e491607729bf524fec86223edd1c799878bf81dc99c43f2c1e6e45c547977e60143db30c0c2b42382e9d418c610742f2aa736a465164d66ec9fae4bf074fda38bb93ba66b6a01ab2fd55f22e2a075e337da80bb6e82f79f03527ca7e56b7f7cce631ecc4672176120923309d4392e95a416cc2eb4bc39cc78fd3cd9136ec1bbe35d57f5d18e863b52d0645c129c79f77424f0ee44b74e610972380edd0a6ebc47208e4547476d465f6d h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pPrime15 : Nat.Prime 0xcb2ff529eb71e41582cccd5a1ee26f78cc03b10ac50540af9148d6067c9820f2c3af89b2bd21d6e1c4b605cae01227138eb7b4afa0a918233115e2ba59657578afd45f90df6abc26b1879f5b57950875cca945f8266a1496629893135d9eea27721628709c941715682e952e36e6469467dd2faa8f88c9c18b5022fbe24f8f77b03b8e970d5f01ba24e11c3eb21ff3ad7b8bb865831e1911425fa56cedd60e989bfdfa6f792fa56def197f2e362c284c321222769d81d06edbf71565f173b329e653a5e054fef1351486a23c622bd4702f86348eef6caec6ada031374b422bf9decec334ec6c577d880105d2cb3872d1adf6ea8cb17496ee13caf01741d5df5f28315376e3f861e2d4940cde1aa7efafbf1210d086c6984b13e8f896a6391998bdf4425c73dfeef5a75f61b551509ba1796bd761aa2a064f2d1d9ab5af3548e1964b3da72c2c61322c07c717eba3718e4e1d60d9e4e8dd6cff9ec3bbee70f8b32cd79b16e0b9fc32f8a2181a9cc3af89b18dad04c23a7 := by
  have h0 : Nat.Prime 0x15aa38242a2619025faf636428863122b7044e96d836726892235bbf41f8168f1238633c86c41f3a796389c53ede751b6b2b31211aa6e3b0fdbad57c15ceaf54e89c0435a90aa4a15458cfd42f93127fb02aa13fbd514cd84fd0b23772537a40681b289115833effdf2bb4f26bfdac7479ef55902ebe61d767d0af8b93a1518d480aa2ebdeadf7ca4238f5bc7f7546e5b287abd86668d33044dbeb0bfd4afbfa453d8b5c203334c345d3135eda099aa8a4484d0a13c6a4449feb943bbdf98a1ee2e101c09d01f0b911ff6af2f43c1b45e5a12b23f9773117085a80d435bae009f4c07a3446ef464d9d58348962265b01e1070fc7b63285ef882afd4b3e0519083ee1d521fa221959c18f8386f2035272f52ceff79774f059ada07d7a844afec5701656949187228067dd45d3b50b3097e3e313e2d19fee53059927294303aea2da3b6dedd306d0e4da0b6c6009951b041da9d943e1efe569a411e59ccc5542ac64096b1ea189 := certify 0x3d4baf1bfaef73d8cf404ce494aeb8fd2737c28626aeebb8b47aeaa3e0594c1ca52458e03378ad47dc31988b75657df380535c9bcd58704a663f382bcadd758efc813bdf912fd49e3457cc44025eb526b6b4bd90723cbb4763ee8b184e5e104b92a17eef298b02261447e7fb281af4be57cb1add85b8775cc2dbe165e35e2bd7ac6e7295c8bc4557e9843bb2039fa440043a7db42cad562a568db37fa17f1b309c5daaca65239d7d81e5545e464f34165416aa4c61b0c685f02458eb0b5fc786bd374543d0e360c215d9ac2229a6cea8d670572e45a166bcc8be9a5ad35202f6a62d3081803141a86f0283052864d13db4a0a170abc8ae83f9cfe994d68de188389429b36ce54747b97ade77be06bc29bb32cec07cc20ae9f2339c92d4cf86fcac61ea9d6b3fa78cbaca57904c0e23f02bb357f7e9b9aa0567da3fe1aa4635149f07a67d4b29642a834af0b07af9be2f793f4e8138f40c81b0732790693b3bb63d67f4814c5 0x159da062e9371003bc0d8d2227d8514c39f654f34ed51f5330958287e61386f3b913515fc2db19316ce35512ef19d99c139c23a8dadac1a1bf1d9c756fbc6cfc9e8868e42aa97b50bab56e6b349de00b83de0ec1b5cb5e8b588111c45f18b82960b3b2997443589e582cdc27a1c6685591c6b22f2af28ca3a02c0bf7c22c91469695be49b312e76c08d77334d6395dca47f3d7b6b90def9de3b5c3ee08f29b5d8305bf34e2ed7c25adf92d8f05cd9dddde3770b690aa8ece89c8440bb8446a13638c02f4bb4c6d00e10b0b644ebde97a874fd4e8ebdf6cf4a665f573bf7e1a518ce0e57239ed4905dbcc9ecf86e5c948befe544bd15d3e105a3c8fa190f923e5d43b133220567da53c407d0a8758fe32cc6e97b71e74fd5f53058a246b89d016daa5bf398ac06af4ec9061fd93a8272724dc83dd8a366130eae30cb5f44200b25b8b43b7dd9254527eee2d6ee68a01727d4d84ac4d5de61d01d6c3bac4bbf4ddf78c93e2068a pPrime14 (by decide +kernel)
  have h1 : Nat.Prime 0xf0e01e47469849f6ab7457a66a63e7a2bff6fcb3071f35a7435665a42322c8863387dbfdaa8fb90eca605746b03d46b17bbad141ee32d7c34b8f11e13691e108660ce63c5fb38750b7a0acafee2fc8c3c43034874489db07af149c21b75ec92e14ba58acde710929f2b42bd1fdb93d3c98ec1e08eaa2204cdf8dd4764bd99ed23eee7425f1395181d79483df499abece75cf93253c5edc11376a3c6f2c3069157510589cd76ec78f19638169b2fdc34a50ccaab9b8cad8f644f7229039063b25a9706cb7cf179af3a9dfc9629b7bd853951a3c59fd45bf3e696252f9ab2ed32ab7ba1e549b2a6c2c53960c2ad5204e533223bbfcbdc4a6a022c0639a4d7f260e22896d41cd2f607763b237c8ecb7c1e5ad00c248d132392ea6c653acf41ba77b29da62bc7512d57501e392dbb7ce6daae1fbf04b2af6b42001dad2f3972e2015439f1db4c9b505e384bdc1ef199619bee1d2d3b32a65ca0f59e9656da2cb65de1fb76576109ad0613f := certify 0x22d4eaba087e14e65b68bd47ed44cc65e97a6a158f909c980cf0d66d16368d98ad3096a8a7680608737751b4286cfe583411719148e4f91ec64a281b11289abd48fe963b8f1dfbbf302e81a2a55b877a02689cd2c6767122531cea601cf9778eb0c84e67d53f9594edf1dd0b09cc69437ef2caaa0b66c123f7e38a952348491dde646f999387c9a19e2d6b5aafd6c71f5ea1fb80ad7ef4334930035bea0618aa586fbccbb6805c4d14ed4bfbdad89a0cca9e89e57f847a02b683f2c9092c20f8f494495ff222d9358377920cad162292f5d0903e6bd66b9139f4d50516caf891a32ddd2c5b4cecffb332cf4e15afc5944ad80a448f658d489dbbddb02dfc7a8dbf74bdfa999985a0bf3153f4fa8ee7c929f57f532f12e469964d446d98be630b80fed54f6c2d2ec7adc8b9b11ebc179c207f0e014c88aae675b1a3d4059a1127caf9777877393428d03824383856e5bd82e4777bbe4301cf0f43509ee68c713f2eb68e994a5ac738ec 0xdd96042963109d321702ddfca57289b9f1a7fb84467c4fd9074a1a19ee1418f7834cbd140ef6f343099029237a8a65c013ab40460b361653ea3601cc02ba74766965a41c2f3462b8233d6f116f5296c436cea2d81c2d1097d846cce14262c492570dc62a3f96cc90c39161eaa713572a6ba915ba4a1e386c10c5e8d68909d9bb0dd88f335198c5d60f27c42804261bbaf4b836c5b792fbf8cd3150fa105d2b1061f8ba5ab9150e44a906ad9c9b4eb49170829d9c58457370289176439d30ef304d39c28eb708b612cb322db721338083b44f08818ba38a77a5a08f58a760f1be4a5d2e69caadd965bfed41992662dba40fb31e6ab03f323aa58cc2caf60fb7d5b8ad130b0c2f7a0406e990520f6e4825395f4a01286d343f3b79abedd5e0b29959b37f66e74025268d56a97bbf754982fc2e649ed2acf8162114b728c752e53e18969a338102c014e81f7c5481fe56bcee704ed870c08c4e65795f9adf4d7d615f434a1d0b78da3403 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x13435c4be13443c23afc20d66df8175132ec077b6d2ccdf16d5193c6dd53531b4374f866cc38d8639fcd2e5ac62e167c478e13a60ec58ee33d35e4050bb6308804f13e158a03426d437f586f5dc350452fdb7ee3654a2a45204f5cf06e431384b0665b016b15f8249bc9ca951e136556ad96b9f2e48b912745ccbea2a9d6da447e4a5fc7dcc77e75ab367f7fc649e10c50c9e69b7550f2075c777def3fffab1758499ba622f67af3809ec6246cf16d331c702e13343aad0347d215dc2729eae00b72e4f384a1f680f5b5e3b6058f9b23fc7d8a5556356415ed455a0acd426ed0b3c297366de45aa54466f95b4342ae7e5fab3cc7254c309d765789ff4a219c1ba1a51d3b9401fcb2c6e4c3d5e662269624cccc83eeec5f601f12934aafeabef3369142c73f13ac5d5f6ee23f9c6760f198394bbd9843a6cf25dd07c6097ab578ec8f8b146adc2442f293da7b2967da45177460528b50b39f49d5a11f5db9ccb97fa89022ddeb1e6509f0bb := certify 0x7b0a329d6f093a8d66db21a01b0da19a19226ed9eceddcff3aa6918c2b86080ff13472c1b19830c527570e83dbae3589afe34f0f29dcc2173b1f085e6a0ec6b28ac446fb24a24bd792ce8b82d023e4d556c9bc11382205653b7a72d973c055a78c1b60931cb71b494288f90e42ecf0f69cabdbe9be6b9b165656fd93606f5f9d81286d7c7f0e23424a255b8311b772ae7baf1314dab2d7d7df2e3571c4fac7f3cd6dde80fef8e8e545091624a9b6f8c057fd46f47f0495ff6ce29beef313412811cb564834a775b9b32d4bbb2bf22cd15b7c6033dd94221807a3645445cc54aa02322eabb8cd24aca1e8cd8d9be6b3e8efcd8e91e512af9b1fb24448bd95cae6c37ac472fcdaecad1824f9dd6db013e90c26cedd4ab57bc92e8a137c4f2858a8909eb792a251a94ffdf227e2f601e5a9b5a905367ff08c391e92c2579b44ece72314a06c966d97207df16ae07b7622b33a11050b790c5d416c1dbc1588ed210299785e6534aa6ccdebdf5 0x10942770a62f0ac1dcaa8a01f0f689574b818f3e010a65b12e066b2d767d95d882d389a4a6a380c81adbdf85d30539b83fb682ec05a0be87e7ddfc8d8158483833ae197a669b310bded512ba3f419daf74e7ae17940283104d6779ff984d247d827bb6ebb554ecbd7f53530894c40acccc90207931a21bb44049ee5d8b8e0f770e0d8f3603481a4f141452c72b8a2ef1fe597fc17fa5cd412435e3412cfeb9257b0206ab093ee3ce488da2df8582a34242964405679deae4fcca5cfeec600905308f36d9e1f44a7eac7a7f61dcbc47bf0867afd401fc20d67856734b3b3aef826927ce658469ab25b58bf8425e65a38756867d8cfda62d156bcfa684f100d7b142a9a4703225f8893431ac513bb0372f88764569732814d9fef7b95e7197c83d17e43c372eb211e111451b29ecaba123e3f49cdc33ebc7699445f7a49ad90e7cbd12227428c145ec339471b0ea6edbcd705bcf7db1877f250744a74d344b62557ab6249667421d9f95a1b h1 (by decide +kernel)
  have h3 : Nat.Prime 0x51b2217e26ee41216be1a02e775cc8da7635cd5d89b66286326aab7fce3b74c76906004d8081492045587cb5ead18007877be4bca1dab2c0b2ceb4b553c154387a09cf923d706fd7e9582f7a55d6f852867520ed3d1cbd9f51bd0403fb173761248ee24701a1787d5c2a29783b49805c6f4ff8294a9a8f91d8aad61e10592f69541e345966b00cda292db784ebc4bfd213774e9c17c83b4e57ba566d6b0eaeac59172db8c4de0068f6677fde479adef42d2b74d1af1958d34e84dae48ef7b6b5866df198c790fe903bbb9b2907d6ee5db0a57063e4aba31d4c95944e674ccccd59b8365dc742935e5486e34bdcd6a091f55d35e17c78e6c25ef901beee6014a5485de457e2e40ad3d79b8293ffcc3ed8f409d7570b4a13dc62feecb5bbb676f34e9347644f57f6dab7df2a17eb35820a6ca00873885196f9ec088b6268fb72b658e2dfe0f1beb94147700ac0f49e8d935c791aec443da7712e82191d72ed4cd1ca06c7ce0949331d0bcf9b38d3eadb1ba5 := certify 0x3a816fd40e71577a60c76a9b9c54db4d330f4af8d58713e0ac775effa895fc22f2d88dc10204ecad905ebd76d3b38f11ab5321ba15427f869f37de64966797d6ff9f0bc243b0bbd2636c5686199bbb7201b4129fd422bdc910c524b83877a1cf3563bc36e244410cb24f95ac3fd907b0613cb28305c50487da5b906584e3d119581311df901effecd601aa684ebca157929570c292b7ea175d8fa7d804a11992ee92b9d1d76db8345a62ff5ad3e5b388deb65bf6038b9e42b3c2e70eae175442a80b7c8674f7d4436801efd590b073356bada3af70fe0e99c8cc415a01f1cb7c95deab87e630b3ef8ad8bd7eee560e11c7e76aca698e0f6420bee999d05fe22c59b17973f7dd4ced198e606cefd017329d03b3625fdde0519278e8dd617b8073ab6e9ebb9abe22a390cf4a0951a43c90d8599f02a56a257f2baf3ab9bc25d68803e1aaf4dd4234cbc2e943c4fa618ecfc987952d2c259b2c9454a6d0a2a209b82a5a8294a4eb750e8f5592305556c8f48d 0x4013c9885acd2df142e0092f6be5de277dc57586eafe10cde2c643dfbb999c4223887a3f3c967b88cfc74923e2c7a94ce360d06816ee655bf534420a42afc8913d4eac19a64cb0d44dddaef348acdf982f96b96598635dd830b623cd83199da747c96e8e066ed0465a6147f87e0741f80586c6a382daac787d958668c2debc63d1884a27b59c6bb54123232b772216f58e246ad6aefc89c2da8c9043960972a6f2831622e62620426e2a3927f5fc34aeaf07ed3487e693bc1f383f31429611792ac33deeef20676ade461031749ba83ee33e8da6494276511367c1d2122f75842eabd94efb403a7adb31bc3dc8ba32b7ada97ce889f138fd57f5f46b39786101d76eb396f3616d85a0c0054aeb1633116c41816a8171e80ed8da7d40d411f4fee70dad3c652ad4eefa77316d88638141fe6308bcd8711d1d861b8f4c569a0ae2e5e1a5b998817e79c85258673c4c0a24249e62eb0bd7ee8ab226903caf4ef1273d360c8788a8ffa5ed1b10428e3e7239bb h2 (by decide +kernel)
  have h4 : Nat.Prime 0x3b838d959c00badac68cac76318c8bc26332a82396c0e8ec660cc48099dec08d7f4232eaf56fcea31dfc5ad36ef84f6e1c22d14ca941670d5012045502ec5b6827691321f6b95f3dcfd8f19034b5dac4703aa5f54aefa6a3e665bb839d6374e4088785973d905e9c048aa7d739e2869df647c7d6267cb1bbfd504d7c85255441911b03df2b861a50d214f18b78d7c343db95bef8467429b20d78fa937408015f85e39a5af48c0058f6963c3e8f7632506d42c2f8fb382d3ce8dae0daa192cc0a0cafdba9a5d99dd0a20fd7fca2d7833071b422442074dd8ff69f4e14c7388c2976977a1135b9898c420058666af9618c50d345a6f79f96f1372f530352f1a6b17c0417fa1bb3ad430be63f7e1d9ff14165f68a3466d051381eb548382b874e14d9904e746a8768586823f45812546a20fd1afcc53732a5456ecb22bb8cceec2b938db652bc77f4622a0158c457645389399581257098ec31359a9bf0889e86424599bc76870f855a84a7b61c1b3b1450b55a49d := certify 0x28a311830a9030b52433c0584dbd219494dc678d77fbdf2aa8d31ed13fe39185a4a61282079b28a8020897ad92cd24618677a28879440e370d083df0885ad303a63404c9755209cc3429d57db6c695176f525401ce510cb8969c38741d4b2f84b029d8bc76c613f0c45494be0c14735c826f5961cee95f9d8ad35661867b858b3d77e71fd8cfc93e6d76220d3280254364de9783df3c53ba753e9d77778b43b92c5b7fbfb56bd9d0ffcc6d5e01119efeaed57f27a3433915f4c862b38e2563c643f693e823d0da1d3285ea4abaabc1202f42ff5851de51c7ca479b7fe32ece93355208f89783ea77d4c8a765d78b0b741ad121791363fef4b1a04e8138dad68728210928eb8cdef2f68c3c41540f886fda0f5a9b44b336c674db7fa5b53feec90b2afc346632c6f7b77bec5e5db4a8796c9fd501208287d9ea427ee6401e05cc404b5f0b55d0d19be72b0d48a0bc39577640e0c583158b56063da045e563ef78f9c5d8a4a48bc7d565e8b7a6a6e197ba173ee5b 0x2197ba236748a3a912a52c7c0437e06ebfca39d08da3a3eb16c33f602814de7158487b29f6fac0df7257549ecb24a6f5bc4478a48c9c04cd51ae9d23a5841ef649f6e05c1af37dcf79df6b8b35ded560dd51fa65b0edcee13a6b1c07ce84a9df6ab0b8d394e512a2ab52c8f955ee0523f4bff9c42901986893695e458ac92c1c6e9ba177fd45cba76a22d749c2bbc73476ed3a59495bf09d3ed1ae8154688d7d702d7631ba6d827f7b1af0f530c4320031e0d3bc8a9ee9d664d02e93513e4bca528547f820b3768c944b2b0f50f9f80d21b526103e63e9c97482016b403fab9da26d00ed00cda4278c77f2ac62d93089dfc974823f7b5ffc90ccb23b17d53755aa2adc64829e8ce7422e9aebac17e955616b1b4b854c5582b2ed674b15a36299c7ea943904f42c3302be9d85dbe418ae07e6e140bcb603d046c4a47f35b3131eaf5ac120f587772d73a888d5238d60036bb07bef1c35d492c20025100bfb1cd3a6c6f852dc29a7abb8e3af07563a7d12ae0c92e h3 (by decide +kernel)
  have h5 : Nat.Prime 0x4e547529190335ee51b2c63ccfd6eb32286f7c2c573a8690a3906de102849d8e3bae30e41e68d807d04753caa7ddf10afc281358d60484921592b693a388f58e655edb9e83aa9aca6abf986fbc60199eeb7630cd8850cb63580d857c89f616a8e0f9de63be973385783a3e47d5bf950d875519946b47be2d5cb6e0fc137dd1950beb7e688a58d042bf8070a9815c7a901fd26708e53a83a0c89b6a4c7287494ea9483ff8163d03b5170c5bea96f1a0d8bace0e7d9325400a5ab99b6fcb46959118e2c17970c4ac68f6cf557abbcc0bd75f2e498b31d742c4ad0e46ac8ede0c5cef56db5cd3fa17fc84daa58e0cab92c3481114578a48cd8f769f598836b8b0ea45cbb2b969785276dbcd2ffe5cabcbecd4aee84768398be45e48f95e043e54c024b24dae838c7b1cc3e9d3fc577fe520936c7cd70585c2e55260644f791395b8c70631697a14c5f6137487b1a9acd6814e16c7094dd9be94bc079896193eb3cc452a3e7b9ed52496d6ca4caf77c1f32960db9040a3 := certify 0x6be1d6f665b5ccf5fbbcc41fc1b6eea6702f2ea97e9a88d045f2b5970a357676c6a27340e0a87944420f598093b48748d580264c8c024a4df209597cee734a5757529fa47772315b06b37d19d4af8b96ce46598b7a7f37aa7bbf3055b14c12c5d6e79c72565ac5b0fa0cd12b6c1930b026dd9cae7a9b0db58b64f43b6eb5906572127c6ed77f42403b9a337101236769f39a51ac80cc1c043b3b1e9bc25af77c8fad42a61fbe4796bbb45f22728f323f07dc99096f25dbc2879f16a57bee945f26e85108307f0acb1096c3dfc3ccf1586ff6b331585c1e7e878e23971eeddfdd1784241dc0f20c361e739207fe69ff1a84a30b69cecb7ed3858a1b2d525defa4e359d6798de1d2e866595daba80f83a98f816eb2e5dd11a0a978aee50eb826ed73376bbb640c963620f12eb78f82f01e340dd27d3874da4df203e96fc637f7f9b45245aab6449190e7762f383e3dc6ae6cc28792c7b217bf89259ba35da0e699e72b7e57b57170dcace334f4a72a539c835a670e5 0x2576823cea0a88a3dcfa443cacd25d82f0651ac675ab1106f94c769d30b8cc71aa05e14184ac5129aa4fe2a1af5ab7827984f8096ba7f3ceb420f25f235ad7bc48c8bf1acf2628c89236380c9d45d56a262b8cb02401f7fef92f98c197d352ac760797e93fc8ca7ad60e1e6f08d93bbaac63fd39c9ae00295702152d50ab21ac8fd03f2d79d569718dfabbd1369a2d93f49baedb6502c9d14454a63d1d243f48655150d89b166715a63b9b4ad2db96c2364d2cddf0db87eec79b6bc8aaa527da56a0f970704ff1dc2c84b309c826272f60ace4315572aba26947727138d5ef9551ed0f21758e2087362b5a621d674cb9b8be33a79b57eb62b4a75bd3237be39bb1bd9ab2c880c294a248244f3f810555121bd23acc7db0a6dc96975078c9cc566e0f82ed106327825eb7087a8587160b98694febad2dfebde657fec06ab04a1a1859b426f6e4dedf7843a2f4754b189ba90bf94402e973e6f16165624d36590ef33c7f28a64788bdca012beacbfd2adfd1d557f669 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x28a331086249fa6ab3c28f786c93afe4f59a569bc1010cefe9db5e014c1e6cfd5a564ebd5906c4938dbe01289336d49d82f18a898688380709d12d5878477de4eff746502caef26e2381864577ea9b4ac2884131a1486a847a1e83d0ac52fba17d37a1b01f50d16aae6fb76fa494748414c5d6554fe82859e8a9a098c6dcb64b233f1c849c46338ba0f9d272f06cca55e58258144d6c6b69da132115c92acfb81f32cbafe509877c6305196fa46f3b42706a06e485e6c3495f316ac1ed497c9797f8ce3e6b54e0b9d2c8683af3b5035faf9b9c9095046a9a57545d8477110b5c3923fd1b9cd58b69814a9cc453258b3c5f3f0c5871072459189480e08740f25ec4aa31852516e870f4c2b8ce21cca920f435f9ce48ffd6a9098d6d9559ac5ae65f62a1aeee7969e5e62cf447c6e1421e6bb722de4a552f1752d643bf9a73032b6f3cf78bc36d2d8cb25741698d4f66d69d7a6dbd51b1b980bb75bc937b93bb1d0e5ad0e352135e9a5c37aec21d99eb3a9676b59c22a73 := certify 0x1783669e0ee3c87edd68fa2126b2ecdf55b154ce031835524a0c47237b45994b873ba2aeffd80132fbb92a0f5a219e7023d94859e51ae3d16650f60c4b4872c23ce9701fe0f3a6a91139812bc790307489837b2ae568ad40c84cad489cbc7e8ed6e7d3eec8c6cb424c0e593de0b4ce52bc05057091eb140a64db0ef9c00e32b70ce3be8f86716cc8115849295a9baa3e3f61eeea5367f3f2aba6361fc859fb54581f02625d0cc7b5d1870414a3d364310ebae3ec765519c34c8f09fc817b4579e929f32a86e2f7cfeba32ab563fd2ea46a8944617adba5c8ef048c837c5e1addc2ca666c5f40bf8f13c5b29675e6184545f157407a8cfc744bb4e9b838bb42039428587e557e8065b1f6ee7dfb9503e222549c7ad99177037e9e1ca82b57eea208399e59e273b93dd0a879af119d27e157759e4fce9a161a6ded0c2c6cb94ef3a46f31e415dbc7054181a81b97ad875abea0c5df72c42117d842f780390293a81b12864813c1189e43b3cfb10b999c0f18d7c57ffc096 0x63d4758933e2c725e8e83ff00e8faa931113c4787ff27d57f7ed90c5013f6047d25942c63aa762439a1634c8aed4d6ab55dadf6b41076da83ba3728abae8f8af74dda2f9a1e4242bea1a1c40aac4c4c5a8191b6ad79a17af20a2609a6559c7def7cc74a5a0dbb91640e70898478de143c3e5f5be7cc06875f8f291acc38392593e42a2d12c3dcccd31f09af37a5c3846b449dba1417da84d507f99908d70858ebbfc7ac8af660a9804e1e92d2340d6e9b4a1d67efa00d197b4d498a6eaf1ca229e542cd3a73d97a012677dd03be8a0bc81931ffc4ef7dbafb47c5c3edd3c3e54face29cf111831b6e5332d934b5def1a799518a3413f184c72c160cf9c23a9318cd8df8628f277b352424a84d949623471d7a0185bc99eb59ac4822610dc834a956745459da9d3a595be6798be5187818f1fba89d1d7f39d91c012bb0581e2b7a36d6980941bc781c5830c606637c3c0b61038919757e9643a3ccbac21196f6a4336fe9769c35ebad704bbc4d660d5b0a366c0f6e33 h5 (by decide +kernel)
  exact certify 0x18632dd5db6159f75b31e5606c7bbaa9a0a6fa50b903711b32c0257f4f97efb73757b16676b08e3e9ad64f0ce58f10f7db22ca7d842abce7c6dd774d15aa8a3e82fb64f4f3211a9098e4e180afac9a4615c8071d3e15f641909cde39b3d9a2fea588a1220fe224aa65e3110bbfdf449f1ebc6892fc7d510bb12d01b394d93e5cc6466b1c72976e352fe6815e3583c59b4042c0fea38b0c1c502803592cbf0147a568f2b7c321a829917f7c4216dabbd6897069e07c8b25ee5f65e8f667f977a06ad27e5bd6c8feb2f11c4a135c8837df75b012af56bb929689caf02e430771a75aaee769661ffe571929c9166d4ba311f002b452371226b431ea19d22b2d36bc09789eabdb4adacf9aff126cf82b2993c2e36a0fb066da068c6151322f29f748ded7b6156bfccf2f6e9a0f42c8f238490221bc0c457633410450a21e884dd16b050adaa8ae07d1f25a6f6193843b64611bacd296ed5f3b97d6815843816820992cbd411ea6631fff2442ac7432396c466300007537efc 0x9307b91ae9cb78031cbbd4ab317e3f1ac9db57e3fa7e6e66e422b8f8e13370541b27125decce73fc1f00c72b0d527b6847ecc5fbd46c97e7195c47fc1f5286174c72b64a400a56ecce4012c43b675c8eb359128e802ebb99bff7c12cb7d17c541621ad1434d34c5dabc8165de6de466a854995813b42d908e3e84cdbaf51df6080b1abf1bc2ec033a9d7fd187d00f1fba227fe51c4e6d3fb08987b378b83559c904146629fdb5fe7027b8e0e71ff7f4db7fc6a4abfa7d5d62c733a06409dba5bcdab1b574ab06e6f02625ac11d9d27b7b3360a4a60d36c8635e889a1f205e46c39db6bbdefc8eff77dff4f23dfc53fc53d0c728189cdb107615140b1a3c2515577dedb103b3d57e7ab45d17a9bab37504d580677fb9fb3162bd4e41c82e462e39d7e8e7e57a2d041321219ac03a457de8e9aa3c4c04772d1b5d0333eb199886b8206b5200335dc2edeb36305e37a43368a7df402b152f806e0ae64087d7ecadfbb6f7ed27e4cb5c53e75a2a9aaa2acad146e67037d758 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime00 : Nat.Prime 0x1ecbd9029ed8a83426c90999d40d7345ca9ed3ddff42ccd39612975d644248ca29 := by
  have h0 : Nat.Prime 0x5c19cdb2e4ef985486d47b := certify 0x0 0x4d7f7724a6de493669d59f prime_18562174012540593529 (by decide +kernel)
  have h1 : Nat.Prime 0x1386da0157da4f1b63523e8933fcf49e5 := certify 0x0 0x3873b11cf16df7a09cb5f868efb08f24 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x8c87a6bc90f0440a277e4f8a792bb485c4fe15b := certify 0x2be53deaff79b3c5d544e060833c94ee8fae58b 0x7f31d97ad0a5bdcc7024de9dfa70b7f9ec9c4bb h1 (by decide +kernel)
  have h3 : Nat.Prime 0x108a37b975d18d4c0f73b2f7a147e9748de527afce13 := certify 0x3016fbcc81e7381c921e86a8aca72e3e273082e2cc0 0x8f468c1623dcb2bdb45c03c85672e14628ab994fa9a h2 (by decide +kernel)
  have h4 : Nat.Prime 0x223e16d3be3260b5eab179104250ac851dada47c57768cbb := certify 0x1792018e3ba5b1cfac575dc4a8aa81d416ddb90f46f41ffe 0xbe942085a805292ff070690714e0e5f06dbf8a9e6c129e7 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x8ea56b746c973f3c2260d68c9d46cf2bc8ab2dce3ecba95b2fa3d1bec7325 := certify 0x3dbf3472e0b85c96ed400af35483946e0e740fb98add01699ca344797a4a5 0xb6331b98025fd0df1d370b72c6b25ecc5b5375a3a8a1ceb7f9f963841e9f h4 (by decide +kernel)
  have h6 : Nat.Prime 0x147a3f2cf696b653e1ef66ccaf93ea3d106fbaab48d4f2cfb1019d7b6c0ffe53 := certify 0x0 0xe6f650be462b4c4e4e80c77a8f42f166d32f360559d046876f9f5df38416e46 h5 (by decide +kernel)
  exact certify 0x139c4f6b52db8335efd0adb66f0952ac4ba549efd2554980c52ca33302f5fd4cc9 0x917af7103ddbfa17ce1fa9fd12d12f5d0d6d0a966a7db916f3535f84f5de0c219 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime01 : Nat.Prime 0x1ff43671b64ed1a0e0b8e99d31f2a643f20ef79e73a5e4139b0f5cacf092156a388ab30a52999897f4acd7f9562e6d3d101c4dedd792ad := by
  have h0 : Nat.Prime 0x1c71467182929b01025e2604f92f58195211982cd76c63ede6245244aaa767d9f5eb4d := certify 0xdfc8583d21c1d58f2ba8b1c75afff13e2e36914b182a62d3fe7decd5b50b9e848650e 0x152dcd5e623c8764aef18fa4debe7ea0196fccbd9dbfd677d0f5000499d48c138488d2 qPrime00 (by decide +kernel)
  have h1 : Nat.Prime 0x3c4eef2d8eac7b4a13d540fd6b9cb2fd3053e63e1ee166e7d83fb334c2ffe08734fc039ded := certify 0x19a3ba8e6206c22350241d64baa1ec3806a57b515a30c01d6485a96ae523aebcd039e3dd1f 0x8c61a5a2a53b7490812580a289579f85f9b781c7123291a5f3aa5544a077701ef8588698b h0 (by decide +kernel)
  have h2 : Nat.Prime 0x47c6a5991f58f50e765d2edea8f2339d052defc278bc72c59e742511e7605ba34d7f423e2a197faedd19ae1 := certify 0x342cb2f6f8ca0478f97afc59e2e9c4e154a978e6bce50145c74b9de37b6bc34b936efd6587613e4ef636c51 0x35fe1e6e29a5527f6d96644242ec9f017b447977134e2f42219fd0c44843b3b3c7c318f299f686cb1e6aa2d h1 (by decide +kernel)
  have h3 : Nat.Prime 0x10da30be955e3fcc0ad48b2ae08429422c4446311831339a3e18eb0f867278754039d8d4b97dbd1ca82139aa23fed := certify 0xe94746b2012c6094e9a59659584d65750f0cccc3b15492bf01cfdcd45c0117e9d73de547f28c2c585a95d72a468 0x7313b89bf44499ae7bea4b38939b9f054da7e2d6fa30383f7515565ea318c5b72a357c4aa9cc69e29cd746adc372 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x41800b74be8d51f60e1818e7a6a1ac5c320d5cd0d1073b9224278d3baabd32f6f26ed9a0daa45bc3a3c8c4d6d07d559 := certify 0xf54884999b1bf7819cec7c14e9ffb7a03e8c78fbcc11cd961e55648f7d1057cf93af33f19431266a023eb166ff3746 0x2f67ea4df7ec71376f8a77e1e6e3da789ca05215742856883f7d4dc20d3e014eef69feab064f453c93ee05baa1c289e h3 (by decide +kernel)
  have h5 : Nat.Prime 0x15a89141bfce6a140bc9f033b0ab7d768a11a6c2e0ff2b8ed7782ec1f2da0425ccf7100eda775370ff102d5a99055dc92b41 := certify 0x151a32d896662b43bc8e08ff862f7d4157eec222eb9e60aff692b35156598fe6abcbf317e1f17d38ee86bc519b01afe230da 0x8514a26d730b9fda8289b96773c6b81a977f3696bbd74ae21d3180ef6022b24acc0aeae72445b9e08dd189f0189bafbcd6c h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1198f6056bd7b63049941329ff8b55f0502e577e56cf53640f217f3b120186aac280697be4e0ee9e96906e6933e341a1323ef := certify 0xf1d73c308bcd8ab4f3228815b850488c7358099bfde2758f74346a34426ce561c6ff2e6c8351b0df289282e27ddad2eeb883 0xbc392347c9ee84ccf13552b667547f8771807f6bf0e1425ab138e7b5d9a519cd2c64429cf8620c435cc25dcb3ddd8bd2ffb2 h5 (by decide +kernel)
  exact certify 0x12e231d02bcb2a6717afaa77ba8b0ea55e4e1c25c8567b4ec6740aa9183668992436e74328c47f4eda1f0a00d239a9cdaa60e8d961fd26 0x7059375c5cdfd4038f574f3183a05040d6c7ea13057f5b6b56148393bcba52eb16d0604c4fc7905e52e3cbc7ecb818238faf60cb9fb20 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime02 : Nat.Prime 0x7eaa73f01499d994f1590ade9fbee834e1dc4358de4896b3f858c4a95d51d43a427f53e536171b614fa998496c8cc45d4d42f77d5235be070ef43e76ee69a087f080abcc984248d64787045a6b261 := by
  have h0 : Nat.Prime 0x9847d375e8cf9f02aef139512208605bcd8f540f1f2292ed6ef535a78d8a648150c95825ad4a983b7d99bfa90093c31228ffa55fae6ed049 := certify 0x1da19e0c28a7555c37c96fe9501225bf2bfd4f59cdd5a4d95023a3a1891a86fa734dbb42c32344ed5723507bc724462ca0a6b47094083617 0x34a57af4c7426178ffe5ee9e3826a3e69eb16581705c1e744624287f8b08773111230a7f134b56a21904f23fea66fb04fc35307e21a03c93 qPrime01 (by decide +kernel)
  have h1 : Nat.Prime 0xda5159455699483354d68cf0350e8a451d1fafbefddf0d2cadc743c009d06b6e0b8fd6a02615227a92c445e0e48fc4a0568f9240e2fdf01b7fe1 := certify 0x35f26853e3dc7a69fc93be04ccfe26612956c8464ac1a2465a67ef52878e79b0aab1c61c8647f4c7c89880712b931d0878ccaa19361abafe7287 0xc56a1c97d720a0b923e041200c307a7a60ecd334b6d1b435baa4406e71dfb5ca0828b7058b405ec9458db48250298e94d3129e5661fe4da66ba3 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x2c4d1e7ed772069d02f8295491a2aeff41f43839e435f8ac1ec89ccc9fd2aca58db3b5f6c897ab11ac1bbf02237b9e3941f179f41dacae046b6cfe07e1cd62e5ae0b := certify 0x95f1985a05cc1057f3ed00fcd9058fcc5bc0df04c0218e481b51fae566896e28b704a0ec7d65b30c612afdb5514f0bab9bc21472a3305993dc2956fcf9499ba8654 0x2698617756e075820d7e532f32404a9cb9fa42fb1c1028893f2010d16b4214ed99d052dc027772ea98b40bad13e51c25fb6cc7c338a2c2887f01761e258290da0bff h1 (by decide +kernel)
  have h3 : Nat.Prime 0x32f3f2c302eb357b361a4c0934408c25b56b536b1569d33276a7dbd79911de71a92a8f2988610cd2a56acf06431ad9b6b3124a4cd1bfeead5833c37cb5a8e63e9d43659 := certify 0x0 0x2e7d89dc9d5c3afa14cafa23d25e4ab915e8ec08e61d0d6e1b27a77b11a3c1f13bd4254981560c4b6b0a75c2077271b0240f01f879f59c95abfea06608a463be9018e0e h2 (by decide +kernel)
  have h4 : Nat.Prime 0x5e3a6ead429bc883ea048c4834799f3a013db5b8cb77aea4167e1e7fae7dd9887097112bbb850632e9a1194370df5b01febcf2a2a0c8e5ae9858ef4bbc9db8fc54c9c312a9881a790b := certify 0x0 0x46c4a4a974931f4ef09d5cd08cdadc28f12091ea1d5c12531874cdf8b37535db35902262fdfe3ab8b24384ae59c00ae94eb180341d2858e49fbb25f73852431aa5f2d2b92b6d2f5857 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x41820b587a5d0367679d3dfe41083a07b25a1fba1d1bb6ecd9643620c5352e255ee64f971f981aa039d49da754becbd7f8b6365ee4d7f3847bb4c4056c42a0baf535bf3ac890b57a81538d63b3b := certify 0xc47570ab519af371a80d93fe11d8466f2ca6e6776275d7753f940e5b22dfd9fda73159d280bdae476005e65c3bfb35cefa12f11bbb97f674534523846901277dc781f3c171aedf57fa8e0d6af0 0x2740ed4db84d6f2629b214501f09abe50d805824d6a14126f1a432f6e7ade62bdc2bd9f5d771218f0baafcbee452ffb54f5ddbc6100323ac98ef99fd25231c1b602c4f4226615dc99528c0c13f8 h4 (by decide +kernel)
  have h6 : Nat.Prime 0xe12f0700249fbbb3742c8519ff8c477a7515cd0fc40f44ce2b487a10a5e6cea07637b1977c9adac95a2515bf90012e9cf436bebeb15605d03e8361d3f2a94800879b85d1e98d192a5e3662951987 := certify 0x6ed07875a2ca079724efb3bc014f6843f9ecbc5ef9b7b94446c2249bc399c7ca6b2dae1ea93dd6dfd9a68c63285493d40e5cf0b185af097e3d7eebd0c0b97920e36b2e71bf8b248d23b91fd73693 0x5090e80224fe2525afb9bc08ce7313ad2a96a6f0bc9180df290349181894f1541c0203c3f40f9961855be3dc1642952f1307a21b16dd4a78ad1ae7f98f8d93f166ff8e95ea6473a86111a05441f2 h5 (by decide +kernel)
  exact certify 0x6c0e373f81aa3f057e7f2b7d6dcc6c7cb578d78cba1d918041784f59ccb3dd5cdbe26c2264fb75c2b006a9e8bb9cc8a7f5556fc2de5e61d98df2d8821c3d6e19142bab102f253cebdf74ec1d3d7f2 0x2faba4bd45097fbc52a8c0a022d3f064015a522807ecc23bd2f00d92fd82acef8d6648fbdb74276cec8ced4357cdfa0f4001d6e0fd10588cfdfd029ecf5bb64d8d32e458427357210b90c76410b1b h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime03 : Nat.Prime 0x9493508466310b8f131d34b30d93e261b74680656706e69dfa16ed69d63190531f5fccbce6145b06d29c7240b7940ffaa8f32c6e4302f67ebd1f6e825a09fd6fe8505fee424914c88e1351108455fefc6f887ffa7ea6561407eee2805b9a5d0a8699e621d3a7 := by
  have h0 : Nat.Prime 0x7611f17c31a9f5509d74b6996a7277099c28fd706049f466df8e3987d98640c5f2e059231bfa8bb406a46cb5ec0619d8e256a76b641b82203e6a5f1852fa7bd3729bafdc0dfba9c83899bf8ed1e79b8f76a1 := certify 0x1d3d4dbe874308ebb09b7b073209dbac6e174fb0892d26ffd73d7bc2a03ae177207ca0434693661f3b3531ee80ca7b41159c0ab111433729987f2cdac7f9077a815c77a87ab33099bfa77b3eda739d6ac71c 0x7336bdae30b349506a923e3c02e1904babb8feaf26d9e4da74f8a57e131aa5c068635fe3dc32280fe43821e4da7df628a133695a7bc3fedc493a5cde65218e1e5fa5eec6b050a2ea290de12537cc5d09487e qPrime02 (by decide +kernel)
  have h1 : Nat.Prime 0x25675be6c41460833b2fc1d6ab93f3c539685f6ec199ad25aef9967244f84bfb026ea7ce6d8786d9d085cace7f4a23b19f5f1bc91a3ec94e8fa88a5d87b64574d9831d1c8f15adc999f5d0b69ce8bf8b9fdd7e1631 := certify 0x6c3784324e47caa3cd660227a54ace006768b60a8a912986535109ae6f229d7f0435ddc1240b042677430e9d906f40549e3863f6effab912371e05ab86b7aeac2f6839c2226ce15f88d1e5d7e7d30212a0b97b916 0x70cbcf5fb3a77b76c2eb781a23214fe0f953f178c6eb6fe696b24d8d93a1c42e687dea45ac908bb2d9f06f3dbe08d103df052d985fbaebae7c917fd76e730e07e2914d4b6cb00a8e7538ed378416a90e284e5879a h0 (by decide +kernel)
  have h2 : Nat.Prime 0x761793e7549155b6539d87be0335de636e7fc74d6ebd70ea39af813e4640ede33e6ddd4d7d4f2381309a697b7155132791a28731799baa93b965cf504f89b9d6427d630505d44bbba883ab783425f3f25e7135ab7ebd61 := certify 0x4c270189a3b85a694c7d412bf352edbffaddccf82a16916f0e0c4660fba44fa6b9ed02da18c637d2af74673eb52df928fc3e6d9d81048510ee5e6a8b61e1e664738ac4d3f5e7d12221d43f5e5e738f5675bd095f8b4825 0xaa47a5ff41e2f37969e6c3a745384ff6ea784f596499df5ea4720ba2337e4fc8cec4726a6b4dd9532b13e4f77f3c06a00f6eb0b12ddd1eb123a3f675372d1beda3acd1f674fc76fb1944cef00449172ee723fa7fb25e0 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x2a70792722643acd860c9cc849275bebbbb5eb9fd3cc14942cbb1272613f557daa6f7b87d90870c26d777de9234536467674c8c3e672412a5f89cf011840f54d156e60963e7b88d8748d6930ae4da852248952d0969265df := certify 0xeed5e7f8b6247a502889ccc93f4a4ab543d379c43db09d062ad2fab8c9159cfd7863b171f2fc8d77047163b53dd96f460e97e6d642594506dbe54abee033c61dfff6326f1a62232b84fa005c6c4f952d888d34df00e6b9f 0x190ded5712b829dc87dc1a8dbbec031ee90c1f4d01daa51590412538009a908804cdcac85607adfbb6aae0c789de45a9bb4da9b945f3ec1521c6eb9abc547d252ffae37e439ddcda516cef626888c8e0aea8efda4e1c122e h2 (by decide +kernel)
  have h4 : Nat.Prime 0x55a2b85398a5dd72819be823dea0f195737e5369fb250e78dd329576de20d7073fc9a453d9ed9f60e7e6121161dc0b97542d6e70ba6776ff219ed3dc6b81c4319037ca958981705f60728e60204be6acd8f5a71e2a8002b849cc059aeb7 := certify 0x4a6b11cf0452c17b812217ceb96a2713f3e9eb6f28341cabeca6a7c09c18e63ea318bfe712182be79ced07c99acf2f0a51bef1c88f2c39e882a0dec77a16597b1f248a8d0ede456c8c2214efdd8ce94ecc6ff9d83b0eefd333b007d7559 0x45f177bf9214bf526b9a6544242f9863a0a0b541d0f1c811236a274445d551878265c1b0e4a40d7583c0d2137c716c23bc90c808f89845439d396bce0cfd5d7121e4200105fa27ac5faa9314114f005968e1be87c63596be3f5a5ad7a2d h3 (by decide +kernel)
  have h5 : Nat.Prime 0x544c2d724a4345fcb79578834f266dcf1db05a1c53387a3ef9bdcb2102a853ab22ca7dc28a85e8e3644679c91c549b2514f84576fd8bd5707d4799254cf5792600e7b7c6f308aba8adfff60f5bfbf7add0ff5680b9a65761d4716e73263b7 := certify 0xe38d481ff348812330706042696bb142ca61b5a2c2c822e3e554d3070b240e5a5c4ae15b38f1521ea4c57166c6f38892e1dac96761e3a073443e9be875d45b956fad77c3bd3ba2144f0f065629762812f2efa668bcf967f562b32a0dc32d 0x264c46f1bb1499e3c508604a0c87d22083350780164e27d8cebb3971daa2b0ac2a41d6530b5cd98793e24f2e66531292483d8758a146a43a2f3cc95d2263b301521147671622064aa8e9b15d4a7593b5cbbe9686f7b2afaeffa99564e3aac h4 (by decide +kernel)
  have h6 : Nat.Prime 0x444f3b24a3b6a365bbc9d5de7197f52f2d2e7d25d9fa4fc125414a6a34a288b3d68abd084f5c2bf84be5ca55b0f057510fd7312b746db05e11336273b42e3f91fa632710a9d9b45b8a3e57f30bbf24f62584ebd7dd3054ec2bda5c70519754e1b2a0c51d := certify 0x2cfeeaae91707f21573d162ef06be16474af0467aedaf2c67750cfd32040cacdff84bd8ff158b640f6ac2d84f886e5e292e12f3f83922cd988833f2444e7a1649ed7bf454d00b0efdcc67fc830b93e6433ae3242b3ae887fbce43ba405a361d2a0cfe026 0x3f8e2b5ea1f9242ea843cdd4a3f3d9dbb37ea504815bfe201aa702ce2fcacd59a0d78711ec1f0be866de9492fa2d7c26f1fdf3adb48f06da008215f2ae698de14865d73745ec8c2516b9dc768e99db11f92011fdf3fa433d129c7c0e9b701b23f495910e h5 (by decide +kernel)
  exact certify 0x2663daec578573f44a27830e2d1665f2c21ebfccba5d676a6c177cea3a0eb22473110cc5a95db3d840b98494c1a62cc9d130d10d0fe062e16a9afcd2b9bfea75c3e3ad669f42403df7e90135ccd5c821838d4b5ec7b5dd08bd1955e63d65e5a5b60edd309e10 0x119335aa0c8ac05b1e9a529608f02fc434daadcedaa3d8f8793b5f024275be26c1aaac2a94220d32debeadad4cc4e68c31af0f01c1fc3196673621e4a21f6bf99f904217592ce3b375c89f66c29c351cb8dbcfe25c776011f2c2adeef3432cbca683b1e41c28 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime04 : Nat.Prime 0x83539ea31ea8f0c74d60cc363af2e2903b253f6fd9da656415a48184cb43d40b70dce9dc9d894a232b9ce9f833c75518547e58bafcdcffd3c3abe04f6c629b31ac5de46d8af2d56fbd5e43be0f8d3dc9957856dbd2e2240dc59c30fc26bac082dc2d6e8dd1a7d07383042c8b366dc22e7255a3e7c1075226b7ddfbf0c95bf9f6f59b220c391 := by
  have h0 : Nat.Prime 0x23e9813b478e20ececb10c40db2337ad09cf5848fa8c81d22d5ee691b7ddfe042a6e6d2e04de09ae44bc40e8f2eb679280921a8445e12108d1db0beb26ee6500a83a869abadaf41f46545ccaaae0ac3c98a8ff66f281e9a3f3672c48c854db10b3efb7f9ddb6bec4f := certify 0xb3aeccba3c417a217243c5bdfdb29d434a249fe80de538a210713205b1f80e7f5b80f8969cbb6ccad758a3173acc4e365508787527f8ab91e6240ecb31a57b5c3431069c828d9b430f5070b7b301645556e2a9b489c05895f84c50bdc803b4a5c55ad3067532029b 0x218c1692ca1cc1c653a78cf357b2129f10f7176e5ce9db81c545f5123ee1039ac7cbbe1ba8a6ef3ad5e3e27439fac1ce42fb9f49d4f7a97f1669a2cc5e26944bc9fe81b580d653fec9fdedd6bd12b89fc7e85749306678a406acf17afcd293ed3f10bb84620ec4cfc qPrime03 (by decide +kernel)
  have h1 : Nat.Prime 0x19500fc114ac1374ed38fdca140c05bc1e1b3265661d593ae62de4d1e570f08ad4eb1162e8c47f983f9ecd6f2bae20d950550f3a54835c5c36848eb406b32f9577f556964b5e0c5ed819d782d72ebbf6ea5b2b62fd2c2fe3922f84b44a3ee6271b5033e417885b34c4e92a1c1f6d := certify 0xfa4335ad2d6f7fd58ffb95c2608c44e713e908c9153e329394aa18938eb2e8c3ee729a19c888abff211252961cddfc22cbc512d64d7d35e06fe8e26821b1c5f115e9e9157d0483f2a6bbc335ada43f6dc9c96eaddc334d826592e09e39a5db8649a8beaa057da5ee4d92dc89fc4 0xccae26fdd0c8d52cf76d006694b480cf62d78719d4584506c2f9177ee54592cf342db439a7dced85caaba2cfa1e335d48c8b00825ce785df88687819665a6f6777ef9f5fd68baf251e4b8afc47ec4a001fdeb34511325e3aa4afc0d0269291b47205f789b70d3170c317c20a88c h0 (by decide +kernel)
  have h2 : Nat.Prime 0xa340c7812e8a4c91ae3a3b5813fb8fefe5f769f761030bb1bb6bb0625386a532c644ca90003da6625ee1009796c58f29171c3c202e9291aa49f11fa668c105c4b2d4d1b607281ba0cb1c5376f72c7429f32af22ccd3d08f24adf0912723f2e479809eb70ff12ad4eb11715515118085b159 := certify 0x901124bb4d10bccd4b85e7d30b99a957a289620723c5bf79230c010985417522d0ff7587fa3377a5ab62f8f98c2fa81d3ddb7ee876c7448c35ab25c5c4288b005fd2cb78d783426fc2456597952bb67cb10027cd9ac952287a2fb9889d90f2a9e2165d3fd36b0ce91a87ae702b8cac643c0 0x631fc3ca2694d72bd6182bfb4f68b9ac5edeaf1e17f291244ff1a33555d6e99fd3f81f57bdfaeda3c94249ca934befa5be52604788bd57474492ac7bbf65058e8e0aaffcd55d8ce94140b741620c71a4e244e52f4fb5b9e286cd610378f3fef30ab877a491b7f6abf86490967c0844e99c9 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x29f6f99888a4dc5d2d9b677bacc8f8f8a06ad87cef2faeac4c87974bd26cfb2c7c7fb45ac293d8ea46d811ed3769620405b909c39cc0bc921838f437b767340c9819b42296442b08c3b2fb4eaef27cad667ffe70f778a912d1f1d4223f23653364190c4727d75068e6a74377f64926b63977d4f5 := certify 0x2822f7b7127431cc6443e9ca425fa8c88c6d31eb98e02ec74c1c0228c9f6f5f6eec5ad24cb789b4bd624a2d03a70b3985123f1097d9396b989ffd6b0de54bf741dbd8865bcfdcb4b33edf5cded9f55a60dbe7959805b5f9dd8f3e964b0e8d143b3c33967a19bebaf33b80fd1959f196ef5595918 0x15fc2e56a511c7478c52b8d1668a9413b1abcab21d445e67375e93e5eea0608f6771830ff584e4f8f7858c725cb3e3d8643f1d333b2f652101294604318c2d54ee850901ebd27bcb42d8914117b9c2a9ab3427aa3c2b7585015d5a98df3278df8f8d02a528e3807bbab57d704cc9904ba744bb75 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x1435990c572e7c7bded44d6f5c8461f4829905e01fd106c50d3d6b08104fa215e8a143415655413be3c34c4e80589e5acd3df5c2f6a5d7a1e6feef41892cf804704ede4f321f97fe248df2920351a5ecaaad852cf98d8da4bf1bd65afc4b91fc9d708af194fb96ca0c3055e314343a7999344f0698d1dcc3 := certify 0x0 0x57a2e07e288bdd728fb3afc17269bdaf9d3f4e10105b09f61844861c05aa6a69b35e63f59d09f527624e47febbf6b038dfabe3369713e4a0f59eedea1acc03834f7aaec5a93d00c654fc4b6b2876f4b7f78f90db37e986e4b5def3c041b1239676984c891b3d0d11c2f48739bd1ac66535b4b947cbe703a h3 (by decide +kernel)
  have h5 : Nat.Prime 0xf58d6ca45151e18e5a49cd1c6ba61707859209142b108c4be3d0f0dc1ed426bf1280f6c514244e433f69343b577219a2c9cfa1bce7838bdf9a189ab3846e2a8396b290383656b41ce7ea7938bdea40dcd66c9caff27cf210ec29ea664a97c2ff7409d5836f9da44b79683ef5d9e6d2e3f764a149e6deb81ec04425b94f := certify 0x0 0x17fccf74e8356c8d8a0b354094b60195b89965b772fe7570e6ac3fab59cbef4fc93c5c2ab93c995a0b0dbed436278ba8b5825b7a1ec47027141d83ef6e64c4a180c9cae1d8fad1bcced16f546db1e9de59f19d6f8b65e4d340d25bba234944a3869880c7cb773b5212ecd14808e992651ffcfab0f56b6aacb5cb6c7ca5 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x19d77767b24912051a42ea62dd94b288f78b07c307e6fd4fe89290b85fe36f6d22849fb82bbb5ea56cf8eff5e17459974739af0f2d66bdede0db656aea03f536a51a9cd1a4443e268d1db5190fc4fcad42df6e3544c5040aff73ee576cc582607ea466fce8690d33a7e1a5ca45868a886a74dfb6574b1ecf1cc154f81003666ff := certify 0x103a6c8dbbcd399b212565e5632873512cce74d787ff518a995c802b8520a2489448fad4fb68f2f11a6a879ed334357c12612f0a2bfdc192f749477a17c5861a45ec1127fe415946ee62e53b4f53cdf2a15d70bf28b220f2d264464066c51c8fafb7e01ae1af07238e71d9578f99eba13583a76c72c530c0b232965fab9f8e015 0x13d0b35e0ae30e7551533b515d892a6c6fd168de29d0f1894577deba7d8f066187406431c14155155436f7ba4650325281dc8e0820ed495c824396cafa3fc65907cda0d706c845c4cee6e09f94f133422ee3cfe6b439e813bae5eed1c5e89efca2131cac51df85ca79867f0227fe4c6ee4fc6be0a06c3dac9d578133f49975011 h5 (by decide +kernel)
  exact certify 0x0 0x495e035de1c06a0d477dd0840092ed3d099404595a2e7c3b0709c643d3d5ba49bf3317d51f67a158eea4da837ca6781a8ee561712eb2c77b48e427875ed96597655f9040b50c3c7b20407930aefa6f5e3530688f9b8b70c46c163b79b08ca73bb9ff45da49e3f1ad57095f3312894962e55151fa53d1b91203c17f6ebd74d44db99ae6211e4 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime05 : Nat.Prime 0x2cebeac4b2591929c758d19ce0e152110d47e904b6c3960dae02f01bc320cccb6b5110fc00cf2c3277089d0bfe0791cd538d6d21f2fd76ab6326f48a20daf2da01085496894d566fdfec11ed0e7aed0a0a8136eff036471bed62b37bc3076a19957720c8249a4774dc586b3904323433281cdeed5dd252a9ea3336366396d5f63599f0c8cd5ae95d85330e1925e27b20706a8c87b31e79c30cbe25d594c5 := by
  have h0 : Nat.Prime 0x1106fc731565574f453d59005b75f5fdc52e8aa9461319652fdef3f6172dec7b370735c138c4489bcd372ce7a36dd197b8c16f12f66362753bff8c1bf544d6e70ea602dd2780badaea98305e742bb4d044293032c8ca6d534b6b5e81d2dd8766b0d54c6a4e3afb0b4b57c8dd3fcba8db4aa5f2d1a2ff62ca2e0b23e0d9650815e300e811a3aca5cf445 := certify 0x7020cd3eae26a5bba2ef09051cd9672a31e8a8586d2941debe2fcdfb555d6e81c356bc642ea51cf82f0fc7dedf3b699021343d463fe6c34e383212aabaa900a2cd3a086e811b91d0754ccff772a9c3c5c62245a768348a6692c9f17fcfacdc70cce3350f49d4f10f2420b814c4b8386437779d12b5ec2df27eed32ada3b902ec3fc28281c2df74a4fd 0x98ff3b26d0bb79bd5907643592016a43a8695742a83171ac20a369bb3c7ae6388969ecdbe5c3f8c9d8ee4f2d57c60026c6115d0a8f0a185f717e1c7c1bb6ae0690d23f68d827f3d67b93bc7ef6ebb6e8f006b73d7361b0b1c2233c64653725fe3a01a7f33b0f74bad967b9242bb9b87ad422403eb21f26193ae2d59ffe050ffa92e5ffe1c662ed6312 qPrime04 (by decide +kernel)
  have h1 : Nat.Prime 0x9a93893fe3c14a0e17cce6abe6ecb07eadd44478362f5923561325a942b7e28e8db80593ae130f6c9363cce5387b7db654188235e60b81b2f5bb38b051edb30122441d676f20088fd60354ef842290d4d7d2116d2e115ebd415cb21cfbd9f51403ca52ecdb7eb897d3b201ae680479a554396b32fdc92c0d89e7ec2873f65a4ad2522ec5286320abed0b21df76d := certify 0x7c9c6d100051994e4f3d0f73ec9cfa7841a1c81691a531d5afe5f7f412aa10370291d1e99577e5ad947588de90a235a7b2cdd2afe5c596a7ccbb37cbef7e4d27d61f63919cac3cfe6494d4a93970889723ed8779b7877fe3b99ea9bba92e375793f1156f41e6855878a423646bece6c52eb177d7d57621ce8a2ba6589064fe09a0eae1a5afa8fe0cf3174c46c46 0x3eaa1eafb8940669882a5d83a9e4686cb4533d70592938aeffddf8d05c6159bdec1a417d06d3457755f7d7be7ba8ff4279c3a400aa8ccf0dc7b2defa8af867ab40924a2339c1bc412ae631687f1363c6606ea0605907e6a01429bbd33e707cdbdec8e59225c8c681c042fd2ade82f9d62dd75d44bc0a7c33fcfcb22be310cce3cce62531dbbaf5738250661041f h0 (by decide +kernel)
  have h2 : Nat.Prime 0x2561f458c17270e3dc5869a17ea2333560242c1f7036c8c7691c3d64467f63e628c49476d31f762a8476c7c29d05dd139dce7a40c56231745f287ff79acbbee0131914d5d3990382593b19ae7d5ba4f1da1ae5616e77391d9f9f6cbda5e4fc109a533fb9d659e7ae7caf8214560a645277fd7eb162c34009344eb93f4999e3a5cfe993545af04cf6fd7514693edf81e510d839 := certify 0x235272e8cb3d7337d644d5c2d27c80a673db0cc0738af38ad4c8d53cb84e1f98b4f6de0cba88c2a4be7a28a02935652f6538a777472357ba7552f96444c6aa85530a8a301ba6e3e4c6e7afe5857fc39a8871161b6d76324398c34aee70b8e02f2e9bce9dbce7998c406ed94032d2c6593932a6e7c260690087d078e2bc08f4dec04258324fe7110d573a075b08d0de078da234 0x207b4085aa2f3c0f08b424328351b5c46d216ae7a3d8c184f32a36db0e1a6ec616df7e76c87108ef4b4706eb34ecec6f44380e7ede25f49df081f2471d34212c29d1093305da9e2e3c07d8940c15ed5fe3b9e224f82ab2775c19927a79c11b1a24b6b5e3ca50a434c6a973450fe50efe54bd73cabce4617f18a1da95bf4521d5ec03c94e7b64a3c2d6cf8029dcf68fc7c28cac h1 (by decide +kernel)
  have h3 : Nat.Prime 0xa393e82ac34bbec9dad94a08532ceb34583f0c27b99f63302e18db854908b4603ac64f36928b704ae4257ad2fde54d3d3323845cae0c6f8f9b976973739478ec02e57d36f750f2965728ded41dc743fde123cdc3e03958e8f53b90591c38a1f211138faac418c61d73cd8aa7f7f68280739d13135e04f1489d248f734e4af81552f2716835763f39b51c0027bff5533ac82b3eafd9f := certify 0x51555559c268c877a0db8d994bd225993171e373aab2640912873b0bc02e09e40497b492c7d5a51c0ba1bae0fee4f99512e25e675cb8b0055b6a72d8a554c88fe51bd1edba7bd286f2215f646fd5faa304ab7a77a0581b14d37e9a78ff82a65d4373fe2bb48a7065c6478edfcb4e31b265aeac091c7e266e20d5d01626d4940c05a2ecc2ea9b4ef6de247e5e1e8773f148bf9190185 0x31e3c1b9719962dc71ad40da26f6200feff617060ff5f78b35fce22214c41978967a8db89621ee5ccee5de9af419e74f2e71d787239730e813dd074f3d1142506a0b94be77194b5a459d15a6aa5a97c4f36492fa6d3ed47122b92fb077c4b9bf5c819e3fbffb876d801c07a2fffbd3c2119a2840f62f9b4c99cccd4ece11f40cee9ad43b368be415f917277a0e35d389d5bf1f88962 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x51c9f41561a5df64ed6ca5042996759a2c1f8613dccfb198170c6dc2a4845a301d63279b4945b8257212bd697ef2a69e9991c22e570637c7cdcbb4b9b9ca3c760172be9b7ba8794b2b946f43213efbed39b9b9280946396d16669b771fec574925c454e1ffe2c682c76f34220ccf6c8d8b8c64b279303ad71c98c01ee69c2d9a37105a9cd70d8312288c35e92e84b21ad7c838eec15d3 := certify 0x41f0e8feb1b89dbaf9d492facbb820f3728daeaa3a67f93ffc89146a8287f7bfa9793b1cfa4c595f020ee5f0b1ecf1c45e4024fec16b8e9dc09b43d4991ce312f722e70990ba4d1801c933fda329375024375e1d5648446815040e602c9ed5ab309df30762de94859302585d05d41d5558f228fc2d3dba7e80cc6e8e0a28238a11ed4f9224dc8a09f215f7ec1375cb9b415a602174cd5 0x2ec7ba42bf56fcea39c8dcc30bd6fc9b8b22b68d4ce4b52c0d5c94676dfc57ab68a8a1d87618992143caca1151ba645695777caca8bf3097105553f0bf3333db9503cbfe65fa03bdfea21f002a74c183e40cf00710a8213e5c68ee9b77e952232d38dce75d00f6b41774f9f1a9495faaf976afb0d22989fc9853799e8f645e793a2f956c0208194a52623e714a90ec01ef8a8fe664926 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x5c0332980dda9b518b1a39a4aec9444d71a376d65869a7cb19edfb7af914e576210f8c8eb26e6f2a20551516aed0fb726cc3fa7421e6fec0c7852b50f1038404c1a1166eeb1d88749106fd370a2e808f76ad3a34a62b8d2933dfd5c242608a835728c6312e7010722da0e107a3350f1710d82cb478a462e1d3dfc65d2bc4e2ba168311db7fd4ad048774b517e10ed0fbf958deb404c367 := certify 0x25cc73dc4925f1abeda76be9b43e4b1cb8ef36805e025169432ef5ab8676317d8ddf7999809ce0ea478de199feee450a712d88349de300984493ec4dbb484770b085ff8033d014c7c22896fe09e32e6d59b5fd9552ecd66efb7088355684eac3cf94648edf9fe3011b67903a9334430a28a6450b869ef2718613a5adbed66966e49b21760e78525b3db80503f3254e5b3b531466643ace 0x40d44569cb4bbefc73ebe9f9f7d883535f90619aa82bb48c643aba7d367fad178a8ff5651e30d1feccbcb5c1abbbf9f4da7dc2311d2a097daf298af7872aa5089f93ab70026d09922de376fec2921fb32959ecba60a2fa0f24dc697faa1d112d9b069d3e5cd118d26a264da8e631d18b49d35a64803cb9bf9f46b5dd6dc31e547e3c1f0801527b3b94a508def2cbb81923c32b42f0b245 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x26fec35961352908e4cdfdec201a1e475474dc63933fd545ca3e3c264bdd99ff86933ecc7781f8de6ee83cd94ff00a9fcac463ba3aadafd9bcdade64446f8bcfc4405beb17cb5852e855c21dbb0bfc4cb964ff422df4f92b688a245cfa2d6e33395191648e6adadf78f314838be07826e67d3de22e4506babddaaffcf897b808671c08df0afcc5cb3ac380cada08d343df1f7af30b9d0dc110804d := certify 0xc09d1c107de7280888ec7a09d2194f7fca92cf20e41d4032bf232fd1907b9bbea1aeef9d0eb7179a357af962113947c9d6d0ac7b3d1d1dcec95b31a648731037100629a1c17257ae948609f1e1a4f349d372d62882c7b848c185c5ec76feb06f852c6a4e761edc0664cfeb10f9e45710b3f6c996ebe94ee2f5718332b3c5332b8cfbd71194c55032b2c499d6f5c356db1dc16c26806320bffeb29 0x26e99fd493deab45ce4dbee08b16cf6f3e73bf31bc2d8b0e1e2bfa6ae39dac03e243104e35c4a0d9518602a00e923f090b5a6ae9dbfbecee63180a3f442f424b8704a8914a969881bac038ffffdfec557693d20ec026fb5d574076f1b0ae8cbba0ca05035262c81f23bf0a10b2ac0ee6e4b654bb617b07abf4ca3879b9fcd57bcf5cbc6194c434c03b862fafd67e2d780d59b9dabd1361ef6e3359 h5 (by decide +kernel)
  exact certify 0x212b1e215b8840b4296652db1137e56bdcfdfc320199341d1f354f512c2c068ab0014523eb2f434820a88146e748d691534f9e0c647c3db1952b57bb53ffeacd1ffd78aeaf2a7564015dfb900cadbd52cf4227ca0c57c50c20479a6444bed553db7303491c78d5b879567758875fcceb3641a5d287458303e151737713fd24d0f11675745e1a0afe64aa66fccea0e95ece955adfbdf46229399c4d553154 0x4e4f472dcc69b7c12fefc3e0fac4c16206a929fdedbd802cfb50eeafba009e01e2fa1aac3d5b7de03ad913288e4e6c870b87b7b63e7cdea22ba57aacbb2b3225e106cb53df0bc92c7031d6356c5b7041b9f4f16b0445bc8c98f7acaa5e3266aea07ef5c54be8dd0cab5d126a9bf1dc087d08802d964d0f7ae7397017068a28278d02811bd5a0cab0d157b28ef75d3cf10e92e86640d8bff49264a67e566 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime06 : Nat.Prime 0xe313fa4bdc4420d77c5c1d0e9b9aa8e0e8196c048887a100361e3934a2fe937cbb7b156ac6144ac12743c107e2c36ee05468faf29b5926aca5b29b909fb4deea0b6f17878ad02058e7cb7bb080bb6876435e77d5e4838a9064744235ebb4f1c516dab66efb5616cabefad6e74c7cfc59ec6d674353387a7aee9ae9e9a2baf0c9e80d6f383d61ecb952571f7df3bcad0519d96ab449c2c15ebcb73edfc7f9873e61746eb9c27f8238aaeafaaab7bb02a94ea3f5 := by
  have h0 : Nat.Prime 0xeea54f34f37955adf307d9916aad03fa968e05e90aef0d28ac6f9b937c9e3ff8aa1eaa3ac44c9acc185dc24fb5883692cbdf53c45ae2866e7ebef31dce8b2a26257c415fb96adb3255961f3b5ced0b5ee7ba9a2822bf5424ad8e5544ceb8ca12c4353bff2bb282ff39dcc54e12237cc1b0354c8f4a5449dc0a032f27d74fa1ef71cb62f2e1035c6a41e61ac6cd15dbdd866ab9a92bbe74b44c0117c278f1d := certify 0x532ba2cf8d28f94f3d0e37bb533370108348364e59ea67407e6935c930de326719d99d60934d6bddb027f9a9faf0cfd82af39d40135c6126dbabdcc91182f297728ff3cbc96970822603aa11b712bf4705b6706349e3c744b63005d5f42948557e64432c101c66b9e54d55ac4d59f2019591e840683ce34f656ad73da2a9c1aff30870f4514136ac7a4b808f191d91f62ff66c9583058d065b8ff1a449814 0xe4e1860fa8175a28650483ff430c51046eb6978f1e95a89b781d2f4c8494d1da7b651aa287b72f3c0d1b77ad30a11acfe875c45ebcf06aa4575cd94fb6adaea7d2688690dac8679621c4b333d6d8c4c559b972b7464786ed4a64a852dd0520deda4eacda99749474a0cc4be728bf20a7ddc3fffc4f06d11f659c7d049bb7cbc2f623483cdc6993d1c8d5f9467b276162f93ef71c5d98a2a23d717c456c264 qPrime05 (by decide +kernel)
  have h1 : Nat.Prime 0xc3093d8edcd00390c702abad35b6c74863c155eff934d6bb27b737ad30f142ce7ffad0013951278dc7ad04ea79c314aff64faa4d41b22d43fcedf6f10cbc5c5c342348defa4ff3d242dcf53e28711134acbf6fc9c6928e963da52e4023e911d2d9b4f66c928f7090d993444d350471682afd3124389253bb8e28df4955d960d7963fd2026b57094b34cc90cd1d7ec8da38a36822b4d7d09a6882707695503d4a728b4925b := certify 0x4a1a898dc8f0b1c76a1615379e0c51a427aaafc8be3f1b9c58cd906e8084247ed5f4221db8b70af969562efcc8769e1860056189e0bf06c72c2797bee64b2a61a32a02fbda6595fe2d4d445ca8b973a1c82796947391f79b573c2a52465d44396cb08e3d9aac91fa4ffbb62b77d9695e6788ef2ab53d48d13483aad0a57c46f58b56167ca1d57f68845e1610c0a0a6721827f82e57078eb33970b5e7c25f4745a67f10537 0x94d254ecb7975afb1ef1fdfa178534c167c1304f22d757ec8c373c812231345109203cf7c42c4f534b15ddafcf568f138a2059e96c280d7cb00fa92558b35c3f31b2c329c9b693ac5ce43fb471897a3027efc27ed646873cba4146d2d4982067cbfe531c91d854fdec060eea28458b1da91694e5fe52d9fb4853da69a016fbee66ab6976e34cb629b1cdfd61e631527fd4863c5b295b389a21928f10238eeb80b59657ad3 h0 (by decide +kernel)
  have h2 : Nat.Prime 0xbde4bf2f587d8778b5c359a6648c35873b1ffcebe562b211b86b22f55fe6e64b8e1af305310e43c2caa935094b0d2fe45291108fb836ba927202b0ae31a664ecc5c35ab3193658247799a1c6c4e01600893164a6f0bf27455657e8845aff24b5d8a54968f2ea0bfbf7d7b877d435a661b0b908543938eebc016c99cb57830276caf02e5519d9a6e9f350903a8c6b96eddef5900d00aa26a3432f70ff91c20819d9dc0b66bf49 := certify 0x2889cf275c5d4a5c189b54bfcb73e950c590f17182b44b0559e4ab9cf4672b91d9a4d2fc318e75dfd7bf7f52e12ec0ceb33b82345a08eec5ace4c6ca14580fb727c827569201790761f8d22819b4c35409e8f128fb2a4963ad9d02747fcf7e7ff25b97b6157ca8cad949dc11ad6c37d53bd68f11326afa8d0a683feae9151124fd2e9fcf1039b40be13976e40693bd160da4eacd553e5be7c93398ec23648f641aa286cfd3ca 0xb5f7d10b516f1242d5b55dd57733a2221d67d904343b78e633573bc5a04d2891a9f5cb8655ce6583bb72e6c87499823e0b2ac891c7c50f9a2e7d5c7a073923d1d5c5cb022a12b4cb0223a77b661d25024f6644daca0c201aabe6ef374d5db575d1998bf4666163843de303cba43330690740158b7b0aa24fd9c84c53c10fd62a51d2a00ffffe274fb6bf46d9881a089be3587d3070ce053e7f7332319b7e7e8cc2a8792cd36 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x155a1fbcf817c36a0a3e7e50e0b13b1e76458178c244a9a7e82bb91a8a8e6d9ac9906867b14a232face6e907a4207a78badc5ead6c2f4e8925a386c5ce45394416b76a9f1770d69ad4bf22b88f7e6aa7f5af2065dd3fdb4292aec3f6afec5385837c05f30e2488b7c29bf29499f91e964f9cc945af110523e551af7cbc423f5f07c3ababccb9d9dcd602288a7f8a68215d59590969a8c1dd2d41bd2cbc67479ff7146393267ae6db0d := certify 0x815e29e0df7190fa4045d1846ce1f5e0adb68a2728cc885921950db3e68bbf17881606379e49a4cb2a9cf95a3d4851a96738c79740457c1a284418b6800121fe5b8f7813a26785b9525c4ebfb2aaf58d3a73e22c9513326d6dae151a380826f0cd4e6b30acc91981f1252c9c6a8ae2688e375d4062ffdfcbf07228f776b393f527e5b1aa8dbe3b3b8c329f13905ae466022b9ab77e4a0d431badac20e99d9de6bd5cd7a1ee51fecb9 0x3c2f47ea7585912cc19b4d416373e1c7c62b310991321d2753fe80bda578b35d7f2f75716f2c5581d579c4bc02444b2be1574d05ebbc7c1d7a32ef74750c94784da969a80c554ea168fdb219a3cfbef9cded5539bfb932eb1da6d1ce1cb0ff3ca4dac48c29ea29f9f8998fde8c25ceb85fd42ac712aa000b9980ba3f2140a021dd2c7f2422c306f236a7b5c2f9cb0d4269509b4fa4d399887f85a452c7123855f106e032872d8d249 h2 (by decide +kernel)
  have h4 : Nat.Prime 0xdb9d46108f7bea59d9fd6515bc0ce420005844fb1da0593a8d68358d8cbb8e33dccadad904ee98878c4dc12e278c4dab6170378b988951b57cb13f60e2e2de50e1e5e314f209064bdfcf280e67642ee028658f29b6c48510a6df1375d8bdac072a020cae845fc64aeaeeb564408d585878b9271f862c50c44841a79c06139d92e42b399fc265812b4acb1e5402eac2e5232ca0e1aeb86cca6b006071a125be805c5ffdfa35018179b29d1 := certify 0x793eac017886216e6085b17d14168d6e6c20c1cae4c97dcdfc7cc425a21b012308011b73375c1e48403c5d83609d25f79ab593926809be67e2ee34a6f59739c85b2915ef6252992539770409da330c5246dbf337d8989396548ba1899debbc67f0d112fea7f9b64f73072598d73342239cfc5bc1c63bcb7f7eb0ed8c42988a0c3379e10e2e21f6804d15ae3a6307609dffcfa5c94b91d19ead3d6cc92360da3b29ce7b0673b4f2e19fe23 0x727c877a36420de22ac10558b0ffcca94c551e49c5ad91ec42115638ea10e0a567ccfde6a6271077b58b230cc7c58289b07225ea33886b0fcc8d72659ab1d35a5922eefc01bb46290b41897324349085d66eec538ca66c94ef2871ba6f54a063565d52edafb37f74efe0e631f8e5eca93d7e471f38ecd404a0f62eac290e2c01d44cb78938729263339026f7ae0f3d3fcb6b3fd7eba9284f1be82dad765f1058042ed509e76342c86c60a h3 (by decide +kernel)
  have h5 : Nat.Prime 0x1886986b31dd98bea5704f8165486b1925bebbf54719ee50993f296ac42e0f7917ee0b8ecdaaa2ef426d18f78af0703bd04ecf8bf1d59205d53ff8bb8edf84dd4d01636130eee219c0614596071685c8ff218e1925f7fd7e98cf4b3caa08e7e4d1c5abfc0f4ac9806e2889b57d7b63a038bdbfde106d170e7a9d1983c8797e50e1e1660c80eabd60d809f7665198c26c76d90c434a7570a87a60bb2cc127a6aa1b6bd77cdaf348af71ce60f9b0ac1f := certify 0xaddc2ae543ed1664b78a51773e936329d00fb00cc2d806fb293010744800c38ebca947c3b740d0b78f14965a51fed6ca923532449cd9ec0429aeed35e4ea3843cdeab2979f06e34afb81b1ed41da5afdc576c2069edda0a60d86b92afbdd0e080bcd037a7e4a71d67829733807fedcffcc3d1074c5311ce94f35974d84d794d798c3844f707f1fd7d7c9117481aa81085c6b69fbfaad2cb9418236a04a8c689effa59784f5b752d9e5cae80970387 0x160de042de07fe1d9bfee16232fa7228f5da2a7b297663446d95194af4b792d8f8ebfc5b310681081868cb82edeb65f0c3245dae2b960dfc28eb72105e9b200734192c71e49f2b3b2c0f6eb50fb76210cfc0ba5a32068e835fc9a33b269a7f8acd903ad47211f285f74ef936cdc4efa5e5d528408378e824cdba4d4f18085a6d758186ac738bfd08292ddf165b8c4c7b7e96238239e36eef3b5b653b48a255eb50cda769b0ed74c35432bb819576d4 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1886986b31dd98bea5704f8165486b1925bebbf54719ee50993f296ac42e0f7917ee0b8ecdaaa2ef426d18f78af0703bd04ecf8bf1d59205d53ff8bb8edf84dd4d01636130eee219c0614596071685c8ff218e1925f7fd7ebafcd2463944c13ca07e2936c7738fb346aa142868a65fb01d7474affcf55693ea616c9e3dc6a3c2a0d339f2deac11cb98bdf34e800a7b78205c73506056f72476426ecee33bea1c6599360d20264614e777441c39c253c9 := certify 0x13555c5d1b520186647c88ba24c5a12b7633b3fed132cb5192fd6979ca0a46d2ba0d86ebc36a42222a4571c729a6efaa6c51db28301adcfcb2cce4831c6412576d2176f21cadcba7612065eec9f6042375a434806e6ad0ec76f6bfd35f24355a0f8f61f539d6fd10809a6945847221cb17c9c9800e64fd842e0ff90edecd899c28990480572b8996804bd764484ff455972d917fa9c7f62e32ddd6655130cca205c0c10b53ff307303e2c26eb1554fa8 0x11bd13648656735a6ad1db9319fa86631de0c90af174e10d0c5bc009a3175e263fdc06b485dc95d7b06abcfd0b6e7f4e0f40f236f00bc4d75742340c85915aa48a63e71b068c036eee206d567b8ed81d36874d68a706f8263396d97ba7e7e0e45374bb3246e6092eef123be4c893d5743ac991f31d37e49cae9b4ff566d2a3faded77c7d8e92cb3d38d2e0c566241e5802df5e4c6476789c8fcf029d4a93a4eb78112c70e3b3913f74c6b017ccc65c5a h5 (by decide +kernel)
  exact certify 0xbd70238f3e922524f8b28e1cc2df9207cffbd257dcfb41aa6c8ba972ebf6494bf65ffe40e3b3a87d0d0cae942b38f0a68dd882fc05c9ffd8f387e7ffc6a41884968a49cecebea72ce185e469603dd23e355b273b8d7940deaf0f65d84fc49ba334790e9143a25d40f238ad080e71de83f4fbdfe766752196a07462a73da7a18614adecec6e4f5a3065527243e848eb2bfcab2bf8062d9c4c948721b2227776fad56b10d0d32fa72c50708e5c43c8392198e533 0x710be0826f6500de8df1d725fe42d0aff6acc26839d82007c356f4651f92c5c41396a627a01cbcef512799e2a02bd9c103888081d0457a77b293ead733fca17e99ed5ea669cd9b82744d83528566dfdcd59be89ab12118da77c0a8cdc8841a9972daf833dd2f68f521177fad4611aba309f969d8ef962547d8d900dd9c69bb8c85bf067d86caee95ab8aae604815bc94d85f6ff7481f488feb020de99e60bc7ecc49e4a98ce4cb299a8dab35a9d79440d6ddcd h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime07 : Nat.Prime 0x1353c531ceb0566b2f6cdcfc7e2101827855527704b760790bc8ce5673c35f23041e04cf805b8c0e70d79131aa4967978aaa0c0f291bac6858b8af3c9c9b506ce40e6de9ae81918cb186dcbe6902697e38eb93547cae3638c0a4752e13d7053259ba580a222a2a0ea1e3bfac473ff22be7a014b58f74c3c8b6a50d788bcc88101ddcc33150b9423889603b648fb3e2f66fe8b7624c195da5f67a1af34c6846d4ee52dc75a2c651a0b3ffc85ab2bf1f1b19f9de4cd6c0367c1488fa9883448287fd8c5b3810b56ac81578cff05bdc19 := by
  have h0 : Nat.Prime 0x263c73937e00c370267a10d29492acfac9fe4d0e5f9113e08459e167564e50c4a8a1299c067f895afa4b78601b8d90a84355ec3cd2fa5e593b407ec969b4855a7e9847989198b7473ee37d8590d695409d4d369944002bf73d1dc4c47122f0c1db74e7267626147523a99e06ab7d139654ce195224e49e18f2eb752b436db028a6bd899e3c5ae9d8843fc275d8230decc75d913b7b01d14f07b9f4a629a22778139390066ca7cb44d91d2904213579abbb64169948529d1 := certify 0x0 0x1934facc4ac1e6593cb9e4cebdee70a9209730d561d7baeac2a53f06a11121e818b5f06afb4e597d139af66f7c08a7585bd3b9e3ad2a1166f9a6816618440d450c6691d363fcc9dc18ab524f60340ef8870fd921da50b33859ebe0d5e232089f6551d34ad603612541d42c416091cb90a2ecc0b94e4e690a78885ea36b15d431d4646270e3af3bcc364ac0e507c80434ddbccc8fa70d1f2a367e73dbf27be2c2bc3e745524783b16e12d3125af135236b05abc72a8b0cd8 qPrime06 (by decide +kernel)
  have h1 : Nat.Prime 0x2edae9794eddf8a37b7f438dccd2547503513f416d92f07a915d04135920cae85de4188a8060123b2f7680123db3e9e6c0cf9af397c627803aecb56e4ff49f62ba35c37c5a1b34aeb26eb4f99fb695151469afcfd378ea7a61aad6bfa6b8238b1243ab3228cf88d86081571de7e282635ab8fe00039f46a43c410ebd5f69907d7ecdfb64dc0c1f92f77386e4c3dd2817baf54ed96a58199b57dc898ef2c9ef14218e090735df57d319a01930bbe07f360e30856816a14f1f5f981d1 := certify 0x0 0x638b77dfeed62c9a7efe24a0f0170583be6a717b6fbe5e23b8cb59246addb38f988ab7c80e563e554a368cd7bf575fbc53650de7a39899ef96c66a27e65559a81523029092d45b75bcd824c8af7e08fa714ce34cba6eccda7dc0fe2bb8114780e019908276e9452a3702534f68fd7d1a36cad534697150ae98defca1477363624cf11083c11dedb8da02f0492a3e489aaa29e97fb872521b4f28aaaa8679fad383f45073c65acc6e74d90a4b4426ab3314c417c8850b11b426bebc h0 (by decide +kernel)
  have h2 : Nat.Prime 0x14fdb27888851153bd63939396b27a362bec76069fc6c41be8ff5bc36afde0e6f9901fbe8c630a2ae3d366802c0489d9908101bb010e95d24265eb87db71e7278acbf603c59e102a038ff8b394bd1be9e19518f36b0d3b8bb3a13914fc009ae4ef26df9678523ac0e88716c71ca90115c5fea3d4dbf920d4ba7ebac55d5d55c387140e9a6e7f64045f8cab0e78e2f542e8f5241c06d1b1904aa2d4756462d93f22f6de101664a055f3549733b1252c6398ac9e55bfeb1f1e0a6c5d1b57 := certify 0xadc4e3c80d7f0eb09bc51d29c2e047758518e9fc89a7975d19a39991f143d54321ed226c2df8413fa574fc37c6d086aefce0b621c795f07d5e961d1b3d1dedc09cc2880303581d368fff37f4df827746ab4e20b208335ef4b72a07be01f409211c573787d81a9ac8b25024abf210803cdb7ea70b6eef7443a9b4672376be33adfbaaab764e06bba66a2f0c1d7533b5dacec40769bfc894b641e5b74134e2fc6333c6aab5ac9558dc80fd598738dc0d441904c8517e40f92e80a9c1be7 0xd9b42b68708068a909e320a337199c490e137b116caece37d0ab01cab6198988f2688f11f399b189f6670d8424604583bc610f21673e620d14f46bbd639536926edafecc4981b54c53990816421ad24a784002532585cd4b4e4c33d7fb8917cf2b64800001e8d7b2e881a7b04f452c07213574ea4746e63d9ed4d989f78e0950a2a8e34fc171f4ec367dba96f8c7f616938a237b35813b0d66e97ddff09539bd347fb94432365e398c363f9611862b596263c447ba7afec0da8b0b704 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x445eeff7b53d8d16a76e1171a211fdff67d685d960319eb7e7bd0473532ef2ffcf997665b3adf30b7033c319ccba5a943bdb3d73cb3e3998d791c2ced541664f57bb0fd702c059eb1a609158ceb3e613b24e3167aeb6dfbffb24fef7feba3c590adb9682cd7decfff187ded87f98b2076a7d2456e394adb0d90fef3e8a0d00e181728418aab1754eadf500b8d49e592cc4d036085588f58de83fe6f5a05bb3770116613cda181c3c31746f7f7560af9ce1f3f4ad7226fa0a90988c391479cdd9eeca0da4cd := certify 0x2f7ac721a6e5b62ed591829a8aee7208d402b4aec3121b00fce3d7c2484986fe790205fac835fd6fdf3eb94076cd61fd50b341d3d4c71e80b7080facb1cfedbaa5fa3104c97119046e849ee928a635f120750a15c135271b7fa6b8da5cf7c07f06b4b4bffd1410d3ba8bd0ebcb05a504c3690925d255a9fdae4a2f68b8d9ca394511d28456d6b8ab4716b093b58a04040a34b4ef06b4c8bcaedf92a18aaa443edc3c16062095792d2d13487f35fc234df0e6d11522df93b7d5b4eff1445d69679d0fcfbe89 0x409e8877d7cf8efd751db109cf961737e7ff05e6abba9d81b3af0fbc6cc0eb486ce6ff29f9c10b20ad88ece61ffd8f90d1b58bbdf51b1022f571cd8a65c6df369b7db5310f051ec8b1252d1c3ea2fff905d012511c0ad022b23fc1af3b9cf5993b01615d5fc69d18dfa5a08b2ff1bf4f3d1beb8c9521fe3331fce482390b1c1987d378c0a6fac74e64b7a462a73dd5ebf6fda48b36a2c5c47cf2cfdade164ded035a68f97e4efb36e57c935e49db0c70531bdfc369a6fb72a9d0bde9307c21f6f2b50b6e55 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x27cf404b27b0ccefceb6e6686e3d15ecc37cf80324f92d2734d5b0b542fb3e9c1c607dfb897366ee6c8835c4394959d793a1be0a9370266fa8f2e6a988deac375d509b690884e07cd743a61f0e440092370c1cace1a4386ffdceffc6b0d5aa175bf19e0060228af0b99c8d77e939b9ad6cd69a1a6fd0a642d26b6b7b4d32cb392d65e73085079d388bfa04db675685a14ac48a1df0068ff1013bee52ac94a7fc2109b17fc35ecc592824f96b4476ce92b1aaf4b4a4817109bd242f2ff7407ce5a40164099a8ea235 := certify 0x171085d2ec08cb7ef44fcafabfdab4d885142279152ea4422ef42a94272a7f04b8b7d94a445d4d2c10b85cdd749c79072c40b1247293f262842a034f9328bd787a8e17a3bc4ebc9f50badf6fe90bacace54ccd2bff3d7c307aa75560f298ae7ad87831ffe65b46bde4c23b81d03f327968439408d340e4f5469ec0ca87db026b945fd44b38c12bf686bc7b1fe6830333c00594bde5bf7e1c9d07e3318a3076f57647a09296cca3f790122665a66a0b9017ec89f96236e428fcb0717a24c0b6e31280838ee403b9de 0x1ded8f08ecc4ddf75c222e2a42799c25af7aaeeaa83548336b4188e42f5e614c3ff156429f7b252bbe438ec104ea3c6bfd328a6c1125f0267f642fe969ecdf6be36760e612c9d3bc654de0fdc31603461d8692387204cf026b9d05c3a803b67f611f9658c97753fba5f692e39d033944aaa716915e2b8c4ba2d6735cb7ca05d0e30893a82912b8eaad816e147bcf3a57ae78ca5e81d18a8aec12fee7fea8e06cc0bb3809cc450ad4b1f2f14fa1a07f959f2fb6441003abec8fae7899b6cb5a288c09bdc08a65e7fc h3 (by decide +kernel)
  have h5 : Nat.Prime 0x500b0bab9c4bd1ee63476b811536be674e86f2c2828529b38691700e542f1e40ee665b0e92bb92837f2456eb0b96e5ae1d0c03154fb64ca81e58739bfbfc87904995a499cd6afb45c2ea3ab10d34e68dfcc2505ff2a7aaa1dcf805f2c5697ac07b93ecc98c6ef15d8847fd8ab181375640e08fda2fb798ab830067fe597c6eca4080e36264ede5e649a821af19f07e38dbe33b228507201286b566788f19bbc26fa8448977bf3f6eed72041114b99c2a72140eaf58c6a6655c509685fa241a6482763427d95e8f20edb1 := certify 0x23897f7006cbe1990d551b443b91a29fbb8bfcb51f05af9fcbdeaedd9b51b99fc33e3d0cade8cd2f2f1779ecd209d0ab797ac03987ce013db3d5f1a78f07d2fbbb7a07a913c423602a45e5cd94d530a445968059f88f64e9ca81ed268021b10e87a37c4c16aba33cae3f43a07da92bfc79cb1aff82221f4e3023cd80d8d197b8a611e6242a742b17de33644b41cb572acd541ea7f4d0556ef77de705ac1f6ad4a6fe9418125bb514643b5c3150968b2862ce57d5a97af6e02e7693e2d6a98be63d59fd73d13c6eaa811a 0xd443911660b1ed5a177ee62def90eea2ffba32ac24c93a97302080dd99a77c0148997afe9934f116017b1e2a45399c1c0a8825a79fcdd842479c031fa16d20c3f89cbda0213caa92b1d79d5b8645491c3d0316525d756f2153e209d2126ed22e9a39f71b426f44577e6b4b1e1fbe7d103265f0c61c3ba50effc860c2472114d352e7dcffdd6308255d2a589d1689d17bfb1f56fe1f9892f40c0126742b81ae807e6a0cd3a8df2ff89757b0d04c3de4dad6e53212d4b2bdee4af030a4f16d83a1839013bf58230df45f3 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x35c7b5693400f0782aec2422c32430b8f5cc06dbe09a17939b39e51d159a13dbdeef5b4c868f6f76189a9f26065cf3bbf127166cf7f3f600f6e0837101b02db490da3cf98c89ee0d0f610211d6497e96e12b572de08096e0b3dfe1e463ba7dc3c20685ace4a1d9334e91a4fb80942832a7c29755f466d972658e224729fa73494a129bd1984a427abb8c6b778914efebb030a30ec44835c9caa79e43eab53ecde780c97738d73440c30105ace7f1658e6820a7575b0fdd1c9ec02e6fd27f81c62a741dcb7b688b61cea73f324c9d := certify 0x183b8e22181cb6414f1f77a32421779b9ca41168f1076542e3d1bb45d514e5fab6d78aae32828396d756efd84b542b1bafea1566a44f086c965970e13528aaa8c116b0970059248f77c51423bee130ab8c60d0dfc570f61f75a5cb935715ade5d5f96409d4dc5fe65fd26df76b2c914b2f9fb7e739714268e3b1932595aea27a169cde6e522416be8859bbf6f30850ee0555a456bc482725f0d8a12f44abc21d9d25cee42f5d19d440ce1b3b18dab4f7ed3824796dcc63bd3e997df7032612ecd66034d26e76761964d553d50b62 0x2324c3f0fe8c88eacad88b2c68fa2ac520b2344c86d6729472677384af7c2307c847f6eeab6e28ff929b325a931c3a93bd87f6d6509a5337d623af5996c5afd236a22143c66f514ef49fce319827ef72592720565959af69be5277ce4024ad8b944fa3040939cb3a36a9d60456c823090edd5b63b211a1f2e73668d216bf01dfe4e04de0dd9c43f9503d5f12c33c3c486e3974f4767d50e7a6686eabde81b2101cd71704326b7ffd80c0d13c1fb84564f4a1e4fa7cbc9f94d2b259d868f3e65d7ffafa4b9f4e2e7f70f5c58445fd h5 (by decide +kernel)
  exact certify 0x892a93fb5ad29793d5d5ea3fccd191b86af06323faf9106e69e93a598cf24d1453cf42702fc8a5389e91bc676246bd507c3cd4da0048db2ecc11572678439bcf2605915c97d3f687041912b7a8acfc2c6674b00540fb66a97ba7a7603982a6438853a2637aed1e7c08ad0bb866acbfd58c5b026cdc4be3b01e9899c152233db2ee2239567b9c32489d0f9d5f3bcec75e76d5094bd4d21a8037a1ef2064a7f319967b143c169ced5b950102f94eb524d6e6e1da2b9ee469baac94786fdda024d611b123ae46fd023cd9af71459386f 0xa31d3ba2adc5089f0935462798a2c20374346765828d7f9d7ca9fabddfeb1003a48761f73e65316e1ead343433335213121ea3043d8aeb94d9bffed9cc47758944860c7cfa93d15c8d05c523d201699086bcc8ea87c992a9ef65253d4381160c4051309686bb661b604839b6440e5075aac08c9d248fc0ddf581623f150690b6056cac31b603b2ac5f1c7f6f9c17089b3e8def43253489567f178a9335c60aeb07be5a7efa167466e01c09b7d2edef0a2ca80f37f64670364247db76b571df0646d1d3b1d6622f25c5c600ecdfed0 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime08 : Nat.Prime 0x186858ff6c9f3fe8eba826b3dcec7a66804e19633f94346cbd816303ee24103d24b9e65122256dc96020e922d27daa88ccd23d49e2c9e91f97b5f02d3d0332ed0b4b7df2b562184d7c1c983dbf572a2c502f0a63aee85ff3a74ba648d90faa63ede41c16e7825b0a86183936fd6f8d076cca9d425d124fa79af2be3cfbf2b86235bbbdae23557c9592b2957c36b6fa3cbfe0da98ae0f17a778c2c684d613af87c23ac1c53b5eb7d20b791f8152db83ed721b491e3a7b62c85b5376bdf990c25013e7cd50a61894265f986197917d9163f6a4c7e6cf48836b8506a8b423fe8adda45d467 := by
  have h0 : Nat.Prime 0x113a0135a21d1a2f7f1195246dbf7dbffcf64ccaee79e210e28246291437db4cf2f955a1e6460a24ceac20044b84efa78eedc74e8b1c2aded7417811bd67eacf41d383680e54206d53e346682312fcdf3f5730f8f959add7538a3e6aed205cab66ebf35d8f5bcbca195d50f48037a7c3bcda90a9102043ef36b2e587fab6ba438f08588d88e3dbc9d50a1f8606bb7a133ad39b61036adabe368c5856a587a667ae72905c59174824dbe2e705961513a31fc7d89162c7fb6142626ae99477277f7bb1569c4db443e5ffaabfa15207e9e445d1b1 := certify 0x2d7f6569c9bea938f0764ef53cccfdf0450532d79cdaeaabf906e81ff72d1d077eac1a5a7d5c3b4268c3c484bd74f62b3bf40544faa019bd4d51a36de8ccb190d6c7f1feedab578957c0c22e973880c0585bf600686cdfb98b9ceafc97f3a100f8ae8980c91cd4cbdf2bf44e8355e428a189614813ce553a545e5ad4b80693544cadf79fa94c06542905c5489190996b9d0eb5b6b2c79153be9afdf703ce56025be13c2e45fb39ef271135901315ea0ef0f3c4e73fb16042c9d0f9a8f99cd6f8e6390e527410a3e3917ef91d658dc34b766e6 0x1afb30e8cd39ed483ad7adbd49d5a2a4bb365f378872067a75eb87d7943cc316f2090f64eecb8635455016342524c5b0fed773837960f68225dbf6d38ca23e145be81882323f42660d176e6ac4a1bc0ae82eb40f37317b554d0f7d596f4d48d6a5c6878558159f81210ffb4fa9ddb9c46c51d31c019a1333b4fb31cadb2fa5a903318095f8148badc7158b810c69c6e426b6600a77654b6966a777165513f9265270effabae7b795864861f44f9aa592a71f94a4bc1ee08a5b3d6b646e7a02a309d591521e108540b190618d8b1fe56a6fcd7 qPrime07 (by decide +kernel)
  have h1 : Nat.Prime 0x44e804d6887468bdfc465491b6fdf6fff3d9332bb9e788438a0918a450df6d33cbe55687991828933ab080112e13be9e3bb71d3a2c70ab7b5d05e046f59fab3d074e0da0395081b54f8d19a08c4bf37cfd5cc3e3e566b75d4e28f9abb48172ad9bafcd763d6f2f2865848acabeecb00974197842455d5cc2a7eca149e7855506c5fdd0518cdfbd324af7030225655882320b00bfde6a94138052ae270373dd7e5054a42ae8d02809626a988187e7d0115a5cb563c978dfc5a1f5b4d73611e19ee2a1658b2f5f1b456efaffbfe96b4ac5e00205 := certify 0x24da6b9c0bd93ab3c3094d3d323ea6614f144f61901ef3036752d00d1d5e253b8bc3a815a03dbef1814010fcbbf973ec9b9a26325c206819149c8569de650638babb5a1eb12e94e24eaf1c839e56edaa5a0ae2bc8bf11e7d68ed0d3b97a6757b1413584bf0b90783212b968c0f04fc3cc2c6fb24d3b3566e8d0c14abe9587f8a250330b3f66840009853ae14ccad48ad85f433e49d58667e85314324127fabb65cde39d814752cdab0e7532162babe50dce48983e8cf778aaa2f6be4268b65d084da05194ade0533d4526260d32d442f991514 0x28c453c0036f2dd4195643af7f4be1266446ce7b03d2ca5e4d5e7c1a04e13dbd3b0d138c86f2c02259ef3132c1873db2f7164ecd39cb7514b21ff852cfad9b8b069768b190c024c0ec734004061dbe87ccd890f92e55b6a07e83813fb31af0a394bccf238636bb9e2f616f47c1eab9bb6c9ad37c80028ce8ebdde0dffcc4b922e3a5ec33080c3e9b196f5a8f2c6013a30699aec0d76a33f125c6866fa58e9a4d626f7806b27f6a5ed1a594fe2a27a134515837921024c765c1920a65d9396a046fb101d93ce5fe3c8e1dfa2ed54a709d7f0b70 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x1cba0cbbf51344fec151080410696c93142c6b76cf0dfdf0449f46128b043dd6598a22dacde9c476b213b9ae4e72028d39b2a60dcb0ed25456a5f1403232f3dead9b7f551266d912e48ac0e566bdd00fb6db2ac83e93e27b177ebf902bd5363261f8478bd665b0a4d28194865582a408e9e644b5f029c27be978c66c0cda31be42c5435f195fd66da6e6b57e38cdbae3c12bd48d0cd970cccfd10c45e3eb24b3421a872df84f9c2bceeaa5d4dc3d620ba5a8a169f43cf4cf3f6260616be4a3f16ca2e6460537d47f00abcb9741250444dcd56316d07977b81 := certify 0x25847c303b1ed412291a5ad72e8c1a76882ce650a03d046d2c2df13cdb0ce08de022277915ba1619642aa675305869a418850ebc46b32035938afaadf9934194a69d9d655ec2eb8b945aca17f693840214efa818c269434c4775b6f9e05470947d734e7cafcedde6f5f1410122e08985c6cd9828040a3fbc6f4cef8d8956ba8d1d01fa9a91506cb8947bb13f0c229163f58f7f01579bd7e11093898b3b8dafa271d13e3862ed9442e053da35c4bca899e690a25d764ca45c8fa4d54757c276be2ca97811cae726abe8ff475f74400f40053ff569106ff106 0x872c446c3d02dbc147efed70809590e07cfd96d0e9294a9a9dbe58e72cd422057c6d11ce51eb8972af6440cf4e894a3eb16608b06950a335a55e7739777086c28d40bfd087daf9915b5c8500d99a2555b3e5bc58db40a5655d7e923381a9f3dba6a9204665809d120fdd4e009f42ace77050eba21e37a3d257e984f41974b0c3b0d5e8ad94a1c115055e164a50292be1e704f5a482f874be8212b78dd05db6824459bdf67155163b2d491ba7b5c595da47c5cacf20ef820cb67c856eaff1a7e256b171d0b33ad2021437f49556627fe3310af93caf3a1fb0 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x72e832efd44d13fb0544201041a5b24c50b1addb3c37f7c1127d184a2c10f75966288b6b37a711dac84ee6b939c80a34e6ca98372c3b49515a97c500c8cbcf7ab66dfd54499b644b922b03959af7403edb6cab20fa4f89ec5dfafe40af54d8c987e11e2f5996c2934a0652199fdcbe9552072640ad68f2dcc22188ae356283e627a512e60e9b54a2083d7fb1e61e87d46fc242068495b1007d146ae9dbc7176ff35bb3d563c482f7ba3479a2fe77bef52c00f9e0145f09eaa86ec5cf1574eee91396b44a1f7b71f9528e76fb1428c696d4903b87ecaf98981 := certify 0x549df835739133f214f6aa083f22f7e716dff184aca494e0c2201fcc54f418f93e92081fe0553a940815f0dc17ab63b37a3d62b053eda2935d552dd04590de180213b4b5185c0c14e864aeb3b7a8cc9f39307c43267875690ade40674427d663c22ec5733e492eeee57916f3524f46e72e7146762bca6c056b842076042598cfd675eb57c5419952f2c14f19b8cb6a7a046c025c2ffdadc73e2e52df1969b279f31392cc6f03dda6647afd31a2abe4d5ff0d0a2e03c4bea77bca78ca3a75ca60e1e85ead28af660123188abc89fedf2f31d473e750a8eee9 0x5668febc2acad28b4d862c81671777ca19092ec5a24f0ae2e83d82b9c9e634b4a57133754e85b1262d01d5673ff4dcd63b4489d0ed9b06443f89fa21be6992ed6d5213d3b9c9087e59931a801054c1b78be838b3f0c243b505a4dcbae3cabef3cdcb1b5ff142e1c17a8b929f0ca034daef3a96825b2e37a0e14a98602dd3bda0744a6118a6e7b27d6b5bff254446eadb45a231db9e4344899a2b691aaff417737df378a5caf11db76716d921a6b7cdf0191ced53393db22456184b86e8b92005b481e29ceb857afe9d114c59718f93b7bd6a2ebc604dea2b8 h2 (by decide +kernel)
  have h4 : Nat.Prime 0xe4afc8a7b837ea5cdb0a0603fa768169cbb4ad6ecac7aeeedb08c06055d5401586c57f0041015b13b818af44f053f2f82ab5819205e279b98dd8fecdc09f470b4ba3c4654881e74a3a85e521352a457758f8345020ca5e114f45ef14c2314f768d91f1efe23f7f7bdc19b65309692bb4c0c2661a5fd8f78854e7d6967d9ee7b9274b3cf0c88a2d05dce9b74615d79a47e04027f35f4b8c35d3c0b466abf0d35cb6b19d9b362e48ad8378072afb0c4e728b8f6612e7b0cae5e5a7714ff6e45318a81c5c8040f666e0eb15af3475e3fea187caa7e9f34a4a6aff801 := certify 0x0 0x41edd0b64ee6fece3945cc4603b4ac940d168d9393f92a3bcdad79a00c595f215c2285153f1ae087a7904924b8e309779e6acfcf334259e3f1efdb84e609b9b9219abafed7b72426ea24d205524a3abcd407c20b53c77dc0fac6f0709ba94a96f1d4e9d2c2e6c2eec398bd118867d7c771f00b3eb64676bf3e333717b48fae1f53961083b6042e0fc8183adb82d284beaba33e3c619168cff579c006efbcbd9f162cde3303aab06e15a2c53ff5ec71490c7cf63a3405019c5eea6d2adf31b40649ea49ad8bbf9101b422dc8926372024233432378f7aa3c7ea724 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x30b0b8cb97690e4988ed169d79700f7211a42f393b24eab175d92f7b895077b42744a1d201404bcd2011cb9b063d82764148dbad1f1ccfcc1c7e038834d828dd22836afb0d377deae56f38e9e719761bdf294f44bc4a2d2890a3f285e5105931049e4095c50a23d53bdcfd98cba3c01add97581b778d8251b35ff462e9124d544b84061776ebfd5a2a292c395d8c1b449a5d4e6a62f0106272917a0f1a6a1d3b4d66fe1f4b973fc3be83776582d15d8df87eebf760715f57d0d3b89856f17d520d39d48412068de7f0f92e572bc4c02bc8a531df60e1f222b57163b32500f1 := certify 0x179ef4395b6cdf98ef07d85a157d0ead7dc93d0734a34e68ec56a5402e7875f47658214539e62f76455473bcfe0053c93b836ea549c66429741d5fda62957e667ec30b7d83ae956a6f55089c14b529b43408b13c584a5c1b9ce4a95a620b94d93318cc692683c74fdbb15cc9a9cfc7580b6f6541a756c2169ef892a7438dc50fb68d2c6812a91bf5a6602d1bab6d287b4db86c10fdf81d827b4380102805e40a81929226fef10e03bbf2e0769be04e245b734325eca1db886da38fb2ac65bc5d3da75d0d536e05f2f198bea29cf2dc4af820d614642605de6701cfaaf469c4 0x300a1a245dec258744967319ebf936306fcb611fdb384abd3c154ff26e7f6a28496bef5a6acbd1e738b48cd538e604b88be3e57901578b3b89b01543cf6a61e63e1ab0e297b0a79e0574987fcd0a9b7a70f55704a18f2e4f5e6fce07c05198dbe26e58df07edd1fd1e1f13c05ce8383c59c8f3917a409bc7d2ff39ba26feb454b3982dde84332b6b65dddcef0570fa8f02ad3e03fe08f0b512c53318fce6de5a1630746f8dfe2f21bfdc425acda302571f2575451ccac5618664d7d9f7600110a3b1dde340a1ca93df60a5cb655ce4086b03f929c1403baf6d0085345bfbc4 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x170e7f868a81a71e2759e26f56d5f1438b26d305e70a95a7e6f8cee48a0d48f6b06409bef1f7e73ccff1bef29b62df712b48f6d37e6228bc8b88ea70a36fa813e11aea395928b5a89b072ca05a1036f403f3c2055e60b553bf192caad67e44622d3d818061c7a82fba2f718f93c6e593c447ee3051584c60b23e082884c3b0ec6216e18247e82bcb68f0f0325015d7883ea9fbeadc010398267a8e89ac70bdefa8072d06559014624a3498b02ab448a00dcf3b0f9932789b0b3cd3c9a9a1d2306cc1f239bbdeee70778998f08ba504db16613a329e86daa98d67fdc952f2ebdfbfdf7 := certify 0xdc49f2c396a2b9512b5323c5f3fb71ff03602bc774e411468519cd5ad32080204610d6545fa332f802a80962c166aa8573fd0f8eecd31bd964d5419aa0e0fff94b75311e6789cbd1efa25ffb19826f4cced5b3e9d04ba449374abb7ce31f2967c1d0bca791ce3da57e9b69391526fd606a881cbb8f10d4eda35779423dd5d468011d6d7ccbf45cc3a632e847eb502646dd9ed0f10dc68733daf804f1e1d943b3a3fe0dec152205baa249ed560af07fcb606f323673be201748a0172cf19729cfaa3411978a092045fa2b4431d3fdb503561df7a8d7537ab131438c5335d9b142408a 0x237d88bc56cf7c3fa0f70f3fc66f5977024ae4e4f0db7f5ea40a9062437460f7ae9dfe90dbbe6e865f3e33b6fad69e21f5254896a86948132c1f243946398e336ccdadd4b044aba931bca2eb7da9cdac3976db18fe03083cd5d2c7fd2b7793ce9bfa1116a04309c24accfa7be1c1e71b2ec0b138f0fb72d98f162c128180d69d2522ffd07126a15f6049ec52bb7cdab35bbb2171448324e96f2e2d91d767a91d7593f202764213ca6fa9a75eb806b73ca8547a9a9620a0584b407ee26a0bbfc654d1134b3133245e0a9dfd5d648f94c8c7f8302347fdfbcef52d2ef69296c16a1332 h5 (by decide +kernel)
  exact certify 0xef0eb9a290a088d44fad2b91f950acd31d80c9ddfb2a9d761242f3ca470c83fbc21cc8ef652bf23496ccf616f1179234d7bb1430198231744886a7cc1ef0f1c43f85bfa6dbec2de2a9a5ec3a4cd7ecb348c3e57940b56e0ffb7d36ea47e3d200132b603f919ac79f53d7a60ae0fa265a9c14bf13b679692ab18acf8eb44bc40102792587d8a4c9961c0bc0cbd97ea53c6960bfad0eb4e159a92bdd57b5de1f8f0dd42da3cbc7e26ffe8c473ce40e5b191af9f674e348f9a8e0b467f8919af5beb3a7e3f926ba03f76e910915658db872ca9b3fc8310559dc8b30462e6e853e66f97987 0x175af7faa0466fd91dbcb1bcb8e170bd8a9d0d0ea891ed2a74f7e98206add40e341008126547d3d5e011c5262c18f769b4621ce48c76b11569b2661e75f81ea3e878159360d14a1d3d7ceb963ad7b983e668594daf958ede9c64dc3728f5133b6658687007772f0f5cf5057119b1c2789757ebf09fb5b6ef7175c87d02d638fb12272dde4789422017e9e0a02bad253156e1292ae067bcf650427445b8311ba3612dc77828b498456805bc3c23930f4aaf31684231dcd2e360bf363146b90e9d042272bca00b25a19add01a2380320e922c1f5c2f8b1995583b02b51020e0cec2f7eca6 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime09 : Nat.Prime 0x1323cb86e1a49084348fa930a2b98d7ee36b0714209f8ded76b12c49072bbf03b2d4d0c02c1b715070be59e6a870e00c573bbb85434d9256db7089d45a950db0245d47603c7d6ade478c9d5b3aec450e6c54cfceb9b4df7480ea0763170456e309b6f8b620a9ae79a26281e7a4ae84538f20ed98a80c44cc4ce373831922b27164c6ec64507067a6e22197fc3189ca7f115cfc7ac096d9e9d6d765d3718052cf727edc55ad1fb56c4d6454a23bc63806ad5e5e327e4782693b3ee68d22c87ee072264911f18bf8aa4e008b96ecc9f9cf8683ceffbe1f0d572f6853929791b21ce7c2553af9cfecb220187df62d5c4e225df2ab587975c831532def6074ba500500e89cee1 := by
  have h0 : Nat.Prime 0x1a529b7387cb6b62d26cc2f652a60140efea7e7246259a598b9190f0f951ff902ddb6a598975d555241af5a2475aed7782adc851b6fac84865abcd937a1dd5a5fe02faa7907e07cb1c89e5973bf90bd1ba5a8a11f27e4268b63f18bbda2bf4a86163406a5557238adce443297ea279cb66458c34af9de64dc5c3747145ba6b6684e4677ea92a00a64103da85071f2c6de9638d1f3c06747426f2935ef087db065dc7df676159cfc4e7329fe67f2fe6040310f2917b193ebf95d067672ef236539679a14a81d56618a2eef1da62fe5a79ab5a785719fb6df24fd5b76dcfe140887364da451bb200cc9 := certify 0xfed3423349afb3dd4e3268111c7172c29a06c68010fa1ca3e77f5a656f021378cc9d034069fff6365fea20efb1ce2c9e850cb2c79186ba4f5eea60d6663920337d70abed5dbf83d271582f02a1d53d10f7f1f8153bea6a11c87080b8c5e4ad712abbd8e64d604fef28818987b07d27b255d1e2e2a4150be4f2bbe38634bf48089b55bf76c97799e4b6e519f9b4e72d22b3b6093bf0882ffe5b1ae2baa69e18198157051e20e23796cd1c7bb6dcbd94b84f0af7a3fd567d196d33acdb5aaf62104b1ca70602813c2a01ee3f0db76d4ff8ef3bcbd73281f824c6a0e45114c9290c70b35b0ebd905fa7 0x4cbb970ed5889e700db57b9503677c9fc736d5a8cf4b878999232e35013000d4924b625466620f6159e2da7e2b2a0a9e0e2943724416f21ac660aa6d8f8fa410f16c30f2180b1fa444a2b349b264b64045f04f978a409e21b2699c85379f3da9df710222d8da509d30ea16dcbd73947a2164ee8bb9dc82a5a8a7bcb6dcbe9ad984cb65bcc0e9457856b4afec671f196683df9991f5f4ccb7f9fc17151c0ee5f23b81dd7ccc13099174e97a23064ce8efe8a65ed1b68ef66fe193bf08bd8eefdb9eab87fe885787db5c9bcf151741c32cbdc30abcdf83f73eb1d9e2b0631182f09d3cd44cec4a193e qPrime08 (by decide +kernel)
  have h1 : Nat.Prime 0x7d3406ba6061b268422c5e4485d92d0f27b39df6d1c8ca216ec9c6a05ecbdad0006d40a16fc28ca14dd91b35732d15c8c28e3083f42206c1527821842a407dab5ef37aac618744f8d35f236ef3cc76dcbdb6775189f936a69c275db8de445260408268f731a9c67c96c6d9b8339fa706f3f4b9e8e6ba2380639f4429910b0ec1403b11486fe572967953977a82440cf20df7afd8419f567ecb23372deb4ce554aaa51d4a4e4d5d3264172a52dd5e08c2b1fe892d116dffcec38cbedcae7cc5183da5fdec08c22342718fb0aba80080187a61c270f4c771d2928d4d2f636955ffed9432d42eb313ff083923 := certify 0x5fb5a59c72803733928f354e387549fd1a234e2ddd8c8965eec14c0578318ac77e7e23a617b943ad8711dab48ff8c5c1d3077c1af991d04d55c7a46701848a0ea4f3e22a31bbfd694ef3382e8b5999e774e2035a6531e7a41b427903fc523d7ff3a0d79a83411e10257efba7e538bcdb57d5382fafb640e5979eb5e022b5dc92d47b1bd787d394874ac89c91eab14f568c606fe5d8a05184512f35320f6b5aa2923706e99b495f05c827429a60ba486a2b06591dec5b7afccc45602455454bb31a0330646431b4efd87fa276067931ad0edbe6b6a8e6948ae48536a9c00b83b6e0e60f26187adc7739d5f1 0x3ac8336bd47882b8bcf5da35e21b8286fccb29215bf115f697d7db14610fd116e235ee02a69b139124b870375bfae3720bd5cb8e8f74a1a877bf8b8e0d14815ab785c4bc49c87843365f0d80c3fb55cc91208b27611f10eef8f85ffc28a76eb4d7c528371ed01c745e0514cb4073e5255a5551e2bfc83bca037566d8aa036871d5d90409d93f10ad76016ce3544786d501ac4579cce6a1d2b4066a215d235a2276ea7a6db760e649f11d3d51e8add9ac05172c05c57c9d323cf929235bf610a315295ddfbe3163228a9bf1a5323a2216741ee537d734339cbe6262d052b63543819f87f881607a512631a h0 (by decide +kernel)
  have h2 : Nat.Prime 0x111e1ceb7b2d5b64410c10e35e4cb129126d8e98beae73a292259627ecf5deea700eefd61247993a0da4aeb84ebf29fa729970a20a60a6ec6e466c9511c6d12e6dfb49c591557e6e04e601d82b54f4402deff25025dd1278c75961d04663574328d1d459cbca3623089d2fc42f0ed3d5f35a756ad78af1e5b8e4f177effd046114d16c702df26d4804efdb4e4f223215f530ae43ce5b95a0af42ff79d784cc3ba6f1a996d7b97f3ebb2e6c5ad55be1516440206aabbf485b2dc5f0ea8689fef5c36fe206318f963ecfe7dc0a2d65f801baab1f2a0621b371920184717a5f19dc06b99cdcd59e364cbfe0d997 := certify 0xefee484746961dee77cc6a135eea8e42a47c0eb16d93f7d054684b0379a4a2b2cf5b8dadf77b22436446656beb4b07ef48848d57e96a17407a33b33a55c96fe9c6bcc4cee48df17bc40ef1f8a81e8d7d23d4737d52c8c38c28ebe715779d4783bf9c36668c291b9c8ef04e9e6eb987d98d51d9f7f53afc37b9cc613502034410b832fcce7527ede6f96fee41de02d47c55dd49fdf591b50f20774f6f0e95422ad80657df75c24a62c3ea669853aad7f442d9799389b9fc51c4ef0e1cfeaeff3c0a3b8cecfdebe46b24c4ed4c679b9d06b1065be0bce46f240cf8dd16d58d410112d1cb8f1083b8ad5340db1 0x269c57fa2b8988ae5224a206ea4ee9d2d7aa507ad70d2a2f5f9c0cca916745508e7fb5ea1dc55cb10accf49daee595943aef3ff880f6e359c2ce88288537fd2bfb77c67561e53e10d254f9e23740dd0e6347218fc39f38d78f1a15bd2c58539da89ece8f95c03538b78234b4cebfac07fba26af4919d4a0fc2afc223695babee2f6e4b5fc2a0ac89a4f4b106f41d17674f5b1c0dbaceccba36e2b77a2e992313d3bfb797512d91a3302a9d5ca9f3ec2a6e43cf0f2077f7873f67f8bb64436c24cd29dd74205bb954527c687367baec6d389868bd0f62b280c75e4e35d44b4d390ab5a59a4fd3bdd926ec14e h1 (by decide +kernel)
  have h3 : Nat.Prime 0xd69bddc5e44e62c105aa6071a03804f1aa4188bf2da97bf992dd16413c18169e68bed9e834220f29cc852970fa77c9a1fbfd04f1ea344b9add1535f1a1b9ae4d68435d21491523753a4052fc521f59f95a0706e365bb650e73af8d76794069dc9cc7998c12b796d7086f406d0e116889febda911988e758936ae3d3b51aed51aa6400038f08ad0eea9fd64718f40240666c581527f953a4b27897e12e5acb314aafdee2168f950a603691ba300905ebae20943efadfeec5edf940fa7706a58ce7f99b527fecd0255f4293bb89944af29280604a91cbf38dd998d86c570a7d01967f0535a074956948f3f33066c143c2d72fd73 := certify 0xb752efcabb7245f3d2b2b22493de211447a48cd724d9858939c17af71b68a14e670187ab1d221e5b5030137ae58a0f65763e54d6f138629f8dd7d4f6f0adb9202517f3659bf099ebf0f31c96cc78f4b741c7e387e3d47d0280c3205bd6fa55daa24075c8f481c9833f790416a62cdfffe3d781997e9c0d52a6abd8864a6f0bec4bce612f4cc636d66dca6fbc1a74b868dfad0739929779f97f826fd3c3077771d1aa830a01b7364195c25279bbae1752492566431e82ac314fb789a547ab3bc3cb4d92f079149e966b6b4f4cc04a2b63ab06fc4dfd2355e928217c365bed9713afac90e21684c1dd608ec2ac84738e7b98ab5c 0x9a877049db2656ea8846fed3263b6bb665288ded83e7a8f07224328f6045929a6fcad63be368fb598fdad281f065cc95434e721b9ba4cf929e7563c10af3b639dd73be6b14f66249ddf6b5c642fd248192dbb99448a6551075080889c04c8173e47a12c6cb4dd7f5a41fa04d80ce7bc3733c872f05c6bcb34d6e8845a408cd9ce6b60124c865a5a8f12f43c13e754e2835d99c6d822380f3e70c23efb34376d8acaaea3183360233ed240401546dd3f0f7b837b7e0bcdc0e97afa2f135b7ac7d284f65e798222de8e992195fcad051d39ef1eb7609c74bc59f0a43335d3384d3f069c201394db6010dd324267b147ccf5e4ba4 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x1587ed34ed92b93a5b8082e30651fec6fad3c9272625c3f71ef2fc4e95766eacee843dbea2d2f6c3728bd0135cb0ea93a756f772013e3521ce7433c478f8aff3b618da24e9e405e9afd31a135e813337db3f3a79ea61d7f87e2d39d245d42d5ee91eaa70a494b93b1cd1a157b0ec511bf035a9294aed32dcbf2361e898ca65328e8aa61271b93eb343eb76506472b9b04eeeacef5b91a9d5fcb635998a60c601e0a7575bdc82ce9c7d5e2acc782f30e3c8b5c54604189865f62c09b5964b20721d54d36acd0ec4b6caf6d3aeddbecca318f85f0b188c8ea37fe24a0dfdc99cb50f1b5591b6cb3459098a227130a02300d21299a355 := certify 0xcd2f3385bd47f0f52a2c0179ca1e524f410371980a61b360e507b6a4e717fd78878702b586dc39a4a201b7ca3e2bf5e7f6c7333475dc6b0b05ab79fb038c6aba66263acee8974bad5713271cdb950ecc946eee6d7f2f5258cf4771866aa62c8191b5da5e64f86a85c3cc05cb8fe350cfa05a5797c82e9491371ff93d94d0ecaa447f3c71d87b554633a1ab4b8b5f85cf39c9c1bdc67bfe777ccc1290136e9bfb5b6c9e90d6572952a308164d105a1be5e0ea8dd41eab080bddbd078b9d14bcc953b0036622f1f998417757f68e10abf20f34b94bf98f07ea0c412d6e1e533b23185c598b0f25ed3b891bc04a30011e1ed0c33f5ea 0x235798f98547d202761f5234d20bd1a5645190442c51f96547816d5274e7eb7e49f094ea87874730d8f4834eb6fa61219c9c168792864d04455197d2f9f053380248f74d102d6cb5f85453cd1d7ae8e1f1888ddcd7de979e0baa86815b6aee4a0c63328cac4028a407ee28920ab3b5c2be4144a815356989eace52927f2868f3f7f6071e8c913934ceea54ee71fab4cb9128d2ada1328b4a1021d45a8ba5c878190c7a050b7e4e7db95c28f10f3298c33c0ddf0a1672d4f9e15ccb3ff30cecb98830288fe191cd7b958eee4859cba99eb98936179ee569b19b0b334db0a4dc3bf068c3ecf74b998a66027f2264f2a76ed877a6ebf h3 (by decide +kernel)
  have h5 : Nat.Prime 0x5e48698d98ae54bd3ede17c2cfdaa2b97a8fa18bb208b8a5472d7146d1b305e3f46b56aa0f7c7cbb41f456551ceb93004461671b4e43d94f491442c87ef132976874fbd5f45b296af4786226733a2d754cd97bef58b24df0c487d667c36645facc20384aacb3862c4a4c1fa278f2eca0251af467c874aeb956d827af51593ca9eae4e74e4b6dd89d0fcc180076ac1ddf82370946f705985f65cc3bec6b5bab0ea7622f9efe55ec0293746570b3443eada11c36590402f9d8d4f61eff5f2b87d53be7732bac0a092ea26407d2ff29cc8f966cf35c0b96bf81bd6e7af802d50b611bcca3893b22515c00730d6f02aa4e13848d892b894fbcdd41 := certify 0x275a47a70f67d397afc7221d07167a281ab52debe61ab4be6143d66b98cc92f398ca057efea97df45f12d8f5f5014e8b218b2e239d8b22c0e874fffb33ffcb5e04f70768406493cfa5f43cc0f84ca07d39093359441dff5f19fdee0e056f20ec2e1736596bcc3689f114095a9401c9af3bf2b4b14c073b803b6414ce112531aeb62bf8f5783623884829a0acebb08ffca8ae4fb1acc49785a67a6f4cc7bd976cfeff06a492372f23810717d08233bf57b9b914e1e58ba8f7de7a75854b397b541f270cd4826b961f0e78c8c16a21b0db23d959f037776a8cda61717d762f7661c9333250350ff4c43b180848383a259abe7e8184b3584e1041 0x551c57623e9b1fc35233c5c2e6dd95ad1012f2eebdef25dbbbcb369b5245430341addafa3625800fdb6b17b4ef67be41940ba5b2adffaaca51aeea3e1cff9db4a881bd97fc686aa1225124b7ae8f5c4a70bec8c4b4293a87800c77dcce996db19e575756c354b34ee76799c60f301acd2992b90224eba657f1d480843f303dc220ae1b514068e389c2c4a2ee865075d6b6bf6f54755bd941a08f4c66af434945ddb9086b57ad338c1690bf318c5b35b3944c68f49e5cdcc6d6ef2026d9bb9c892406d8cd89568f3e696fe9a1a51342637f93aa6ab7e804be4b5d538ec6968a39096a14ed8cf39d5117a92bf7c0803562b28ad82a52df7bdd5b h4 (by decide +kernel)
  have h6 : Nat.Prime 0x17219ac5ba72655bb5aadf7fab50a644acfa3ebb8d7f295cf27f14050b09aca7fbbf665b2adb5ddfaacc2b9868632f5a61a2b24b74f259f319d85ca60e69836d11c7d0c02ba8bdf8bc1679d9956035f45baff31af2da4ef6dd13306a4cd8f1013eef1ff88a544b63701006cf0edfa0c1f152a8edee3be2b306d2be480db80cd088970350bbb549c965a1aade65755a61fac60888befab6993d604c050feb1b8ac2b6ad58fd909776f76b1b7b70d5042b5f4c4bc62ddf4ee88e81752216760c025f1431561287fbe4a8f341ac5349bdb174b3074fa248254ec3be952d9ad913c156b78b77bdadbe8e1e8ea1aca36b89ae4359162b07b48b41382461fd5 := certify 0xcb31814e1f39b7af164d9b1c92fd0d749becb5a39d5654f1020a2fe2001fd3250aca5560a7572af246cfd7da6a2870e65d3631fa74deff0ddc6bb45634a05ae2adfae9555d5a6f7a59ec1b5b92a3ae2a2c5ad1f2437746e09b9ca3535a47780b24f46b63582d6c3a4a122a41e5d8c210cfcf83e94602dd685782bbec809d5fa3cf47dcc229d7671502bd90863109f51d2a29f7d47b65bf65c9d6910b8a6b9f4c034d97dff6d1b194e560017ddfee8a97040af50776405cab67d7cdeadd831828d0b75e94849ded887704b3f0883bdc4d6212b3222797c16981ebf6968998de00a8caa1a0c62d67cd86fc95607ff8089942a2567e1cba5f5ab2bc4d2 0xa7bb490340d752171b9cb0460098677482dec5b1c5c591703d32b16489daf9253179a59ae2d3d6adb3fa21e10073d3f95d9ef4b1138d820854d4f567360a9cec61678facd66e415fc03a2c7930903548cd1af42bc19742d46360a397c86cb27272d2e57e6b6278ae72a6eaff3cdfa4180625ffe93c675b9acfac5910f566b0a19edb074033b8092623d0334e8433bdae65aeca59ab5cc577b960e5e749383d2945c4462491e5a80e4e16d8d2fdb18b9d1c31d39b0db6fb6f9205879fd48596e814e614d13aa8b2e111f64b8c5a64ea7d6987f578f73f83ac9b3802a1788ed5e67247240aced71483914190193c4160b473da9326cf14e0c6f3e64c66 h5 (by decide +kernel)
  exact certify 0x753dc3bea3a565f63405671222166edec18877994db86b0b7c5d9c9dbbabdd2f9c00885119cce9e05834c33d8c5e8facff9bddd76d5adb14d1741baf1cc2636c2b271ce33a9502d3f6253f8813421d49ba1c680ea9f4bf5c493cb58b03227c499f4ad88e4fa4d5b8d1a6738e20501eddf3374c984520a5847b84b31d649efa3ed9ba2d9ad6bd3477122c6c15e969137a1c8627c62f07b55fffc00310b2d5796a24568203b845c9d93fa5ce064cb81306c95d1f51373c264d6e2553605128019f3733156bc161204ef6981d7b4aefa9dbc43eb476c850ca253122109457e0633fe5c39fbde02f0145816f1029afe1509409463a905a273ccc6419ef518700e6929369685f 0x2c3a1be5cbaf6344962641dc583d223b5c17c1599d20a7accc1a033bc6120d939376e14e80d978dbd3aa3447865325937af5f00f8d47e11fcb22930e9dde61c2e34dbb888a2fc64265bec0ad6eb5b577b04d8cf419d07e955811ebb0c8b2caeb20e46c319b9501aa24df0886a4f00860612afbbbdde61aedad41e1718cdc91a9c2ec83dc93a84727efa040c72869a67d235569ea1dddf682a7742ec54f07244b2ead52e78b3aa7ffa15e8cbbefe5bdf30df262a9cd83a19454dfd995dba4b94eed485f8ad4094c6f0b578948efa82e7a375c7ae02f56405ae988794955cea8e53cb892b4d3a5b04246d541689f390dd058df21762ac5caf8fe232068ac20df76917e3bca h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime10 : Nat.Prime 0xb80eb038019e0e4261e5c70f054c4556b43c71bd597faff71689c249319abb713a36c875eba8339b9b48f158bbb0a196f4981295e77c8e0097da8df42247b249bd627be360d1b772273ef39a0b71eda68f28e5ac991aea568fc78c1ab8087bb13cac94f71a2df9d38ae13e3815ce1661a5880303dd7af9a064127b1f6f44ee72f77bfded282bef6c496488d40fb781648441c3b85559e50b9ec930cbb4ec77328f4efadca79d3daca489e14e227feac52fec4fa0fe5034a9ed6af663fd71a2d5ab77cc5d0799ab919a6d4d0a4838368fa64a8ccd4a149fd009142e464fee32d9dd95549395dd5b25292236ed7486af26b255bb5c1947d84d69c3717f23ea201ef49b2198e93c7e5972bfd36f4907ad99431be171e501e97936b003115f1745d083203 := by
  have h0 : Nat.Prime 0x1d1b7032e11b98760ba266f97a815c606307ba31720e4111cbc01783d5779d329708802f75bba25aa79adcbe24b1fb1b8873d2f05cfe827f96a2949d389a9ba35a473a6d2871af82e5b185a7d6bb42533b8b5910469ec2901fd1d728a7677d85f0bcb99a922b67b9d26cdc43c74b55b50662e09006f4bb6aace068e1533c49fc6db4fb837310a5b63e83ac71d0687dbfcdf19a836dd18fa37b879ef7ecc8c442a5a0cc377159b40a78dcb82edf0aacffbb188409e0cf12677036b98b391ad6eb68ed835d955d38985952b0d6c262703afce67b3ebf8eb83a5fbc809ae049a812c42f77eca84d51d2f27f446c317777092ca9a48bcb3d58807125ec41881cc0941b6931858b4f37 := certify 0x90a882cd91022fdd8908e9ef1df0f414281c124b3810d46725578373231aec2906a558394a2abc2bcac0e745f0c3687dac6b31f1f666a5575b4b93e8ca47ea836bb4bc7f0e9ed29f7d9dd0b03587f95db033d6660731289f612b96659ae9f41fbdb5f8e7b86d09c4c6d780fca48ca2dfa2950e2189c488baaad1a2cc3af3cf3bd171bf2709a28aae398df7d76b575e0b7757051ad9b5fb3d531c1c47f65dc0d53cd46182e28a33b994b653b682fb62dba20a250b2a59e858a86e11c6c7a1106c51512ddc37abaea68f9f470abc0f226885334d999a4cffd527cbc9f9911c8f676c793b211beff085cf1e33b5caeca3d2fc73b06eac9afbeab173c033a507212569c5f254101db 0x7433476b4eac0d7cf018bf6ec75f2cec212c3ac2956a4fa826d5bbaa32bf1bb386fc56a02cfa7fbed76480892107357100fbab8c45ad2020f37d65170224025f505c8365718d7fff9aabf16c27f17d9e8c911814147781581959e9fa0cf1085c17e3a5e86f32b618651a8826d0910ebb81f7c7beedab5e468f2031d9e0e94f170580510e132fc33890451b91976eb02623ffa317815a4ff4ace8ef296c6c499fd467273a67d10cce0eef22bf38467606bcd9db75a20cde1573e31490d296b8859cdf0e2fd423372258ff1e239a611338fdfbd7fb6c310faa689b8afca833010672fcc71efedb89902d4514d7c100131ef76bcfa664894f52919c9c0a7042e9ab9e78d1b68e58a qPrime09 (by decide +kernel)
  have h1 : Nat.Prime 0x9fd56bececce46d7c05d572e9c76b866ce99909c2ab0bd09bfdb6a1aede7269fe2ecead7c7400411f80666eb24500b59ea718d39a5c542e915f7c183827a0e3f4606d1d84cfa674f41391e2adaff0ea63484107ad8879a44048757da967454cb4423f1e437c5ddaf7c43e7a14feb40c7447dfdbed0953047ce765d4bb0dcb5e610de7e4199454325dfe9316005fe8e719c5e0ef93220ef661286d6d3aa19d6998bd7e19132f34f4b703add3c289c4738c44370bc40126c9b3e913100bb357869e66d2b182fc552fc456692c242fb70404a244337ca6fad70bd86e3ed36eb1db4474b6f401d81db6fe4690f53ee70355508f790fef67168066104aa9171bc6ff5efb9f2ed3674f8b0be77 := certify 0x3df1f6d979500ed11c7eb879ddbeb7f51afe4b5d2c2c080b0463688cdce77e5455318a6cce7ea15dc361e6b63c7f620a4e62c2c4fbb9f29e1d4d343b959c41a9c1ef10b83843718119c5e59e17d2c443da4f67470c5c762e9f3fc5b717d285f246636ff6496613a91fcce9de25ffaad9e602831e5f8c78d996e6b8a4e63ad4b25699eefe5e46720522eea06bfd055e62b0a315f79e424aca32ed0f9bf7c8f57bc378293faef647256fa00b2be7c1803bee5d8b74b8b8688c0eef1fd1268d17c5cdf00e7343983150c2aea9548fcee112ffc3f0354388bad74cba3c7c844bddd2eb93e323b23e68d50bc568174c59a701c6b03b39e30e3616a6fa5b5f0d7fd7e8c27a8ee0eb410ea4fad0 0x4c2bf382626202fd771eb33a9cdeac18aa327397cf5698cd1f0d1db7eef94adbeb7f7641d2cde6b35b712d97c0680b3eab49bc61b64492d22df2484e0d0e800aea266f59ddd836a2730c0f392012ab6c60f1f30400d8f965890a674fa1dfde6dee5456ee03bdd2da905a970d7273f1a6a21d23d93d86cd968a833fe963af067913323a6fde38155cce9a87139ac1f3087e3bc02e5620198437d8793dc2c921f3b118319441b5d5f159b503c2f447cfcb21fdc653bf9c53af93394deaf2e2a22c7cfb1fba867bb3c7432c245eaffc252ac221d035eb6c79baeab91bccbeaa2f70eb0f2fd15fe596930798650f46db53066b9280b641bc5a1aa3c4ddcaf6b2d7cbffe6ba610a0392f11a73 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x19812ead8d8a3b1fcaca00f2afff65752726f2fa5c63a55d2d93657c91aeeccabeb64f2a0c2345fa4446590594e28e0cb23c0c319734c3e918a5719af1b6a5149e9703f5826a0bb2ce7bcad1658397acdb54a40f733bd4d8ab233effc136aa7d12a4b697eb3a90bba1dda7a6be843d7d600cd4f8c61173551048e50b7d45fafe48f879d06c92cb2655a091f312f49ea21954234ddbdfe231a7d0cc8a5b565c39e9d7062c2e8f3f7c6736163871acc23895c01b9a2da1aa8131e26f3e48b2a58b696df8b468fbadd6d3b742a9c878aaba9601114f2b63d8a39f115de20e543cec984ea7cd70ed0c4dfd2d1329c198585e94703b53ac29ccea37035e4143568de3cfc000f5907eb379292abd85b := certify 0x17d736a3f3d67b2075962473e5b2574fea9f6b4b650b07744db3901cc3e22431c17b16db8f04c1cc99256ae987d8014fa6e3cf09ab476b3e203f4376b0385c916b87cf2180f3025f8aa740fb600afb4a0dfe8b70845a2a5603caab564a8ce8c63a8fd06928f70015a079114005791337cc31054f1195c529e7c065f0e1e1ab6fa524d2b713ce2a5f0e7f46704813d36caabc77f5bcfeb93c6d219e4790d19b2abf1f4503436c0d6e34799abef7cc586f909b98ece4417773f525105f747483bf48f420af42b7b63cb6f1dac1af6653f8c4d2a92895cb13410a9b6e0175883ed98cc95b66420c6890b5cdb6039607cfd8edfecb8d6d42ddc323e2449aca1c949c09deed0ad625d9e44613ca5ce 0x1684f0ee46e76454ab987097a83d56f3577d69f289f56d4a2e6baa92639e2f6532325597589af7cc2037550aee4f79126da5d0111fda9276402f3765fbdd806a5d4de4a4fbe1721689ec6abe4090da18a05ac392a88f02d176e1c91ba821a8a06277aebb884775e84e0bbb025fcf184210c2f6e6c39524d7a057675649b0f896906d2be97c83639622ed222d3385bcae346dcbd42b61cb235aa081e6cca37454b822addef4078b23d0f5f11b89099df6a3889f30863612a479b354e5184213557345732740cd80e7f1ed4684871e629d43801c1ba32c1186e73c89ba64b12a9a461d40e498fd1772407528a61c8b4fd2f83df755cf2ad684d9e4462cd8e302782ba4f942e63485a3687254a8e h1 (by decide +kernel)
  have h3 : Nat.Prime 0x62f81e07d81efa1d666de0648a149b7e69f82e975914f26ddda330674125c1377d099b70ec5fa1f2db5563d1642d02bcb9d3205bccc62bd65d0421ec86b42633aa95baa21fbac5135445d4de6dec63ffd5391f170451f42934a1a84999c7fbb82b3ab2665465b75a0b3d2fad509c4baa1531d831454916331272716efe2ed5203e729cad76ac6c69a133388338076fee27ab02d101598a526f0839322bf4d7cd168f6764954c59134504fac4632a63ca41479ba9eff1d4738b9624484578d0087b49265f1b94662519c1ec970eed5f0b0e786e2a3dde8341b6072f907b1361fbd79f01d97a1fcc4177105fbd30aaaeec3ca4716f327311fd79e8726d9ac88299d0292fee48fa9a436928909bdf06b90369b49 := certify 0x43cb914e7880fbbf40de370758e6ba0b5f69117c715799c311873a7fcab70b159980ba1415f1de9d11391f3697c6a3b2841c3349c2f303a1b8672c9d60099bced4d1aeae9e5ea49c8616c0db94aefbed3b111608796dc6abd1f7ec1a7da21d528118a340fc15b6c31ca876666615d6e15b14cd5a232c85ed20dc79b2cdf793a461f831a0ed3f4a399cc705dcb45d4ce4ecc65553eb8701cc5ecce03c271c464760053b56f195da8a6af6a03c7200ef75f3b8ee61b6f40e338a99d588e3d75f419b3016e8e5fdbfabe9b3fb14d284521e25d4b260a024a2107ee31aa605e9c122deb9d533282478380c79c8be0af2d76d90ea55ca3ef0704b3b47879313853d6597dc31a0dad64d34550f4bbb9aa8149b3e5c9 0x4242de7bfd0f1b309cd1bbf0b8b313ef5e55b59b7cf0e413f975878f0e799bf7d51cad54d919ac42d40ecdcfae66ec03235d4f1cc59795241abff5d05fde11eab241bbcf4057b41c82b174104fcae165640fead714bca77bea3f1ecb7adf4ad25d4ef83648ac23dca654c7f0583d22b3081043566c91714509d3b3d76572b78d42453252555e7c1a34c624c1f12d56af16adeb6e906b00cfa9c50054256aa83a999b1abfec3ac7195e6d6d52c547014d1e3320f5e98661cdde22c4523141f6f73bb449cd9338d4094b21a59504b84b88b8e33fbdd6b1b878084c21f4708d816375d96af06759aaf998d38d0ca925a40e4a64ef4bff74a1276cc152abc712a1dff102756d704e46599cd4adfd4391486ded08e h2 (by decide +kernel)
  have h4 : Nat.Prime 0x5138cfe54005ac1390c7bc5f82b1d97c46c7857c854388d4da1ca5013d1f1409a1c59a69347c9bd066b09be31fce507712209c565695c289f4661c3734ac6839f6c6d1227d3a2f2c54f12f2a6b0638313ce4d8dbcbb3a1f8b1098b34270c773cacba33d8aad359f10da93ed8a45fc4b89d54e004af74730ff9eb9bc7aeea3f386e3fdf44fb9c9118d022fa567f1501eab1d11d83f4e2b88b67750a59f2b3fd1f65f89e9e7993dc1370d70ca61b884de4337046fbdceeadc5afb575b7b8d00b7ae1f592214d53fe8e698c0e962917cba8fd4428bfa8f5d1773cb4f3bb7ef9b5493c93e98cffde1466c71c5f8b37d27891074b0501cb764821d97bd982d81fa21d751ef7725473063e3c316c1dc20667bdfc5023f0d := certify 0x3157efdf524373c8c3ea33eacfa2ae1c859e729046f21be4c183d309a93b14471d740fc06724192610515e2390fe65c51846b2ba196756bec9b1aa9f90e09da1041577637f3078c1994212b8d0d84f7c7b0eb18fe6b59c80cb7358a7969031fcd045e7345f263118d82a944e274204ffe60da8b7d9252eedc86dd5be815cfb3642cb823006af22906e06f1cd4f74ec92d2cd9498374ba8daecdda405730a53ac7f45147960fb38ea304a75eb22d49ac57de923c14b58ed5614c251fc7ac33b6f2e66f8711b0fdb13a109b44c0c20485da821b1b2c4a90640a9fa340c15255c19a499a6066f9e4d18467c9cd610e66d2ab91121323cc13021570007023b017a9b258cc6382eef29fb06d5f63ab4e422a24e536aded 0x322bcb33ceb7cfd754803ac679a692a851936a2d93452b41182c48adeaac9c5ae18c58ee0598d3f5ff7301cd70c1aeabb3eee4f27a3279b3a54e558e98b03a90a270af8d340404f952430189330f12981fc8c9a591af41d3f2ca1d3fb38299afb66e75020c742faf2eda747e9918f2d2418da602e0758a38ef91c2e69592d1fa7b4a4468b887f3023444d9871042b95547808d1d059b0b39e8376bcc3d157ce28f10392457f40d8a10caec02dad6b56c6a52347247068e9b6910d5b307482b5391d41ea60d07301615b8f266b33f0dba6ef78cf0b18fc3ab697c909ce2c1c2db0293fc0f7f17850650f051dc09a4133076a8cef2453aa23569e7fe508669fb946ddfa7d58607baa00938817edcdae5544739331cb h3 (by decide +kernel)
  have h5 : Nat.Prime 0x9f96a07b70cb251a7178731fa9cb72532f120747a9d7b1da388e48356f18105eecdb4264b620d62679c5024b437e6019f49e132da420413d0f34a170787ec0c9e3e0a4eac40d52b01ae5e3ac58493868bea5a617dd3df33fa3d9c08378b97e483761dbdeb7a545b8a1d78a7baaf82b86bd21c42934bdce14640def1558ae4237e09f7fb08a60a117c0f4bf13c4f2dec99232e4ca57a75c0fe79d2fac905c1f7c837bf58260e49cd9023fba79049341b3e97f7c73a3a01b8184c07aa50bc26713895671efba13dbf7b66ec37e9ed0c51366aa95ea5a7c7af19a7967a8beed974a3041d8afc20c9b5b02e4805bba46ea3d06a8dcfbf80414abe9d1c64f0927ea699ac00af7bf55d7fb5bed0289f80090f2ea6dcc2a7e9 := certify 0x2bc6adb34349e95d5acbded8385947297577cf7393bf3625fb045fae3e4aa68d10acc8c5d602fbc2eacea4fd025879c90a6fb789455f245258d37b0cd0beaf55d3e5e59d937a6ae91b9d22e4510cfe617163a3d5d637070d95d3d25484af928fa29aa6930b11ff1797bf74f8c874a143686dd116b4ea2524aed5a9b7e609c9b55551f1be7f01caa194027e2ccd705b96e5e128cf63d4b12783dcf8dc2e5ab258f293ebe5c338462a9f6fca196184b685f0fb104292d1424900f32306b44fb3b67f601e69da27d6c27e140ece87345e2b4021af14a9a05db6ef5d659fc9048dabd3b36c11dd6d8dc968947de916bc4b4ae2fd2239639ebdcc6ae607f68c6dcef354eb606a8a3f81ed70f81a734026f3d01c35ae069a1 0x9e7790af0e2dd01918139dd0034fb26aaf6843dbeab1cc12b83093470e4daf792b0c893b88017eba68670f93bcce2f79813a1e28bc2cb7336c222f210f739adc887a13f6ceb23a866d60704baba8061f188d67472f943afc1d1fb568d563f0f69c7379abaf48744abf16b5194cf541612790a088754a92ef298eb4dcbf3d8b110f7f334effce36d7d5b12b289a7df22e532f1f13f5934a2f9222b52553ce6aa87c2ec88e82b5bf6290ba234ef92c55471706316b01d72c903ec2407461e475d4e15c0a7f87c45d5c45d0a29c1913c046aca3ba7517a5a01715510ef5721a71d53450f51ab5ee239021f56f101d60c88c4248fbaa2cb7513972a0fb8e3f5e5940f11211f0e0f7fa69607fa02b858216b3459f95f25b h4 (by decide +kernel)
  have h6 : Nat.Prime 0x2ef408d074635c7b9200c8cca07c0aa660e4976f81f72dd2828f09f8f4b1dda934ca125dc935d4da3dd3a1cc0ff18ed16091d87d78ecf12ea3a59df6b69ea3e7c266f86fb28c74c3153195de04f284d9b4c4d3ceeebff399c92f64a3c61d8828a894019db1480c37e5697c1d7f05fedd466d632372ff41a4d5c89dcb8b9ddd8823310a078cba2e11883228b777362473ede7f10d265248992735841c17a3c656980e1a05c5b464cc14988fc551f55c9a96aea5325e67bede77a2d5dba3620484296a84fcbff61ed1f68c4a9c3c6d831ec92d00aa7db3cb23675844ef03ea4d108d4a81fdebf737f273ba8148820adaf07c7c9ba5e7dd5b4bf2de0b2699cd1220c8dd77bb062cfcee4b6eeec8ce1e640a52836c95b6490e68ebe61b795 := certify 0x1b6dee9a73c76b4206ae214e7f83121a5d7719376014f3d9f61a1b874d0b47a98d1ea59683b6827cb0ead10317e51088807bed488661bc10a46704d79acb66d82655f7d69737f82aaa2c1857f257c5b9f23951095a31b5c90d4978a8a1df03e441496bceaacdc8cd21dfc9cfc684ce1e26400f3b543ec993559c3f5392df551c4dea4d055eb3bdefe9445aab083f3896cf97f23b96cfb9eba5e360583152200226f6daad6c883fb6adbb475cef9bcea59aec17dd7822fbdc3dc0d7228213fecdf611fc0a4d6bedaa4740259eab14c78ebab83387dbb66a585240e9a769d48450c1f64891b639ad260726d2028147adba1b96ebaaf8d3661364d02394fecd31edb8ad548dc781f096b4596b668e8b88864be3118c8b85ec4d3c41a689c 0x107d8df4d45ece9a6cb6de8a51dfeeaee87ff202fdd8bd3d906d1bb1b19344d5b34613568fd055dc98f513ddc428ba060e819b42c5ef9101d42dfebc8485a5514aad83b992569faa964059521ea070b91ce7faa16973755fe64d581da2f07c194cb80b143c20366e67d743461f359bf1391a5c220c09230659df52ccf23a9d11f19724460f4a84994f25ebffc9ff223120e5a1beac5fd3b96d0c44a1c3deaba49d17a33a8d9eb673b4523ef7d5a7c271d0683e8716d803a9f7c62743958dde1f5e3c8e94d99dfb87ab67a196948a73c287310de32bac130338a58b40a222246ab8e8aa6cb559c2c5f46c89d0c3b5f6aa659eda7decdd40e656391d1fb3235cc028f18ce5e94d20344f199a12af5630287d7f48e314d4ea3930b418ca7 h5 (by decide +kernel)
  exact certify 0xabfdfc475476f192d6c3d1a9033fc56417693544c46d8fe2434cc50d40bc2e4915e7b815669562bb0ca053b1f7bd996516b90e1593998dd9855db6dbdcfe02e6bb8043dafe4970f37219bbcf0d988b212cc771e673f53f65f48a64d4250cf7382c0d443cdb7e172332b67b8e5d64f5ca4f800dc005c7b7230753981a46158dbbf9bf7dc53c8f504f2ca49ec2f51e9ab4bcfe08294bce21c0210f09a5bd96d924ab01193348071a9c613e770008dcd96d7159f440c28ba50a8dc1562934413500a76bda2e9132e95cbfab338e49cdbbb43c9da6e6356daef6d90b69f1ba73be7d79240d539fb18a0560d7c497a2666053fa64804f223ba1a345721b55100d6d987663563108682a4ff766f4a4e16d5e2307bfa1fa2890fd4832d48e0f1d25e731afff1 0x7dfc1538f003bde78b6f9e8e7906e405a9d519f2b55259c2911ca43642280ea323c45ca391a98428a681d78913ffb61d7932dc99e50bb52dafb4ca4574e9ade8105f938d8f8b29900db27c06a53331f2563ca4fb4308817541d796eece2cda3f0e7b6768c856d18daafbcdf718283754b8b25372b7a192864d8b216450070842da42749f801185a0da5cd212239e2ad6fdedcf91024b87aeb99093658c972a6f0de114de2d0a5e04d5517ef500a4c084427a1daf027947091952d7cfc586bfa0e25dc00da35bcb28f876ca7578c70a3c5a514a1cfaf53b64ee19dd09185c4a079e24d857b641e48bede6c26fc42d2fb9010fb8f79ff52da5f30b7183d40ca9383a3dc858d75ba65799e5a0b6a1149e59c6c7022b64dc65f9a4d709b064cf204af75b6 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime11 : Nat.Prime 0x45d0c4ffdf87c913d6ec868ab647af270e406e90c3ac1240dcfcf6a2e93b455ddee3781fa90d4e0d1575ca3eab6670ca4ff359682aac2e7eb11d89b2b97fe82929a047b726c6969962e359815a2fa3cee5cd7251ba39668cf53b6aa978da2d95bcd43e0a86ae5290f56481e9bc8064150d537cddb4b16b77bb378a025a13682e90e155eba1130ce389b3d749ac95bf88381be825397976796af7c48e330973c8b98b3e7326630e2bb5ddf6f6b3b143446eb70a8d62d55d55792c43b7a532d7ef9637120617efc403be6e2bbf8e2c85f347fd19b2699b0d635f23eb15f5f019be0effceb84cddd420fc09f1b77463235a94ea9f42457419b7e7baf9c35a8a4a316c9630bf9f7bb1c441489165133148bf090d83a8e67a43bb7641fd309d8eb8df259bd1885cf719764374c7572d5534afeb9a95783a1b6f7faf3741 := by
  have h0 : Nat.Prime 0x12d56284b13ae475757ccbe03cb2a946104142538994aa54591b54591c101524c53950a9566a10bd12a176dc2ea2f4d0b536fa1ca26a418b4383733116b9c90bb02a1c36105025b763397ff50ff23e8626d0cad28586a89ffe405a6cfc9e073b2fb72b201a51a28218ccf8bc340e6ca32303266d27c8386bf911febfa59da959618f2d444cb87860c3b15d6e0db1d0ae683553aac19be2bbbf33d0e182c4472db65ed6b466da150613c3247fe5af684a9e8f62a2e6b92bd825f82f69b0b7b41f1a88a3e55fd86192cf8de3c177e215a22d370d5e71137f61b540011089b26453c000d3303be083dd956084528b019f50e66eadecc01dd0267412f53f9ea133327994b5c44bd3ad68478b76b7f85d2886eea97e746bdaa1b8671a5ad4cf0c9d5b9378bef1f629c01b8937 := certify 0x186e2dfe5a87b1f8f321a213e48c3774ae4ae2a04801a94efd7301a7adcfa1c532d36c8453baa52ee349e4de08951a08601bb101eceb4d49969e820484cf13d70674aff1eeab9dad0b64837d90f75cec0e08d7e7cbe1d761030d480098b66f6db2db84260e202ac1b44926c3d49cf8484813d9116814037331701ffc716bf9d3b9c607e19c2eef6462f225ee313a0c2fe591c096f82daf6093092f9c795baf2991677ae17c6fa739b7c62c9139ea5c0898a6c06dcfc16d66a3713436f53132f7c00959b796e5faed2a1cbc9356fd0c2a0b878d15464bede3398f269161def08749075742c8e8dee90d72b13c8a22bc33b8eb8f0ed1f40b5d439b2448169f238451ee3ef78cda283d230219137cff43301df01021da42b462ac8c381421a03bd46530aae2e6001ed66e5 0xa4646ff5605ff19f25ac4333e5cf5e2a8e71d3198eded2921704c40c4705b6212ac931eff1372b3b2a38d7ba1dc6acc7ddbd1eb6e466f7c9cb1d8186c8e3c15c544aab0ddfacfa0fc2bd172e26522003b44b28d6709cccbbc7468b1b63e5b2705ed6db77b738928be17d2ec42661dbf2a21e9ab937cf6b07a254fb8780a13dc20f42c39be80bcddb9a28d9b09046ad6d8ced63b914e0c83a8c67dff5af4f265ea17defbd5a8ea9638e3c0e13f25844259c58149e2f82b7a9b44a598aa397f4efb56b0d3d16e51155a1db1f7348e8e343719043658d1b08c21b36bf72bef8824b8e057642e99291ac6f2cbb2a0e13d5bd7e858c8bb31540692e5dfdd88bcc9106f4520f29a62c59e2e8ceff354d4afcda6d2d7d95e421de2d773e158756c370df4937635611b8e3cb579 qPrime10 (by decide +kernel)
  have h1 : Nat.Prime 0x4b2fdf4dbb891c0ceb0835e932513fc5b4e486c97f3f7ffcbbbb1abbbe083468cb5ad00406fb6ed2d0609883022e8d5933717a7e506431a9f786c5ddf8b9b09ca9481c9fd51ff6921e1f8cd455a9159b8ef589b4710f952eb904e8ff187ee0de487d3e2a2911e6c35f0248ff57d195b345c69367c4d1513f0c55d701172b6a12d37996b6aa4870924d3e12fd5aabdf184404e403b0e113f39aa074b9b2b46faa83fe99029194a529624a19c0af76360ca36ebb40f349f3b2289a1ad770c238b4ee3977d4b5be5b4cfe77297b8b7209d159f1110c5df9f9f233af2f6c3a9aca0bf53a43e398f55797e1b70a72349d110c153ce76842add6d6ae8e1d35c41bd50d30e6a8d538ddc629dbdd3491f2a9f1cd8e90d3c0557c090faec9807d7f5fb25560471405afb6a26ee3e38f := certify 0x392bfb3a7f3599ec5c232dacf27dea77312793e4bca0427c5f46d67a33e7e42efb0bf36113ae2a884bd909a3784639036109e0b5b62b7ffc3c4c7f1907220ed15f6e85f1d719bbb861e344839b096e6ccee922a522af9d515b24415f792a4441f1233c0ecd4ac9f390e65d979183278c706d49eae8fdbeba1e011a04c83f763f8c87a43d30919933fec1bb7e0b331e7aeced557826b658fdb6c56e1b5fd405c3656c1318c0f3afad64d0c92a722840ff4ee1f4e4952b8c5e3f43124fa12c36236013e5b37716f0cf1a0d6b078bb57c4de661b97151a442909ddd2d99cf2923b650c184e676b9937e783369eb1900194ecf1558839fb01eb500708909d42281425ee9ed34ee7541c71d288c429c7d82a80653c0aad6dfc3cb3ebfd497ff407065cb5f11ba2936b3f5ac18a1 0x2c9deb8e0fd103b7b4817aa21f2a86900610cc01876d0ccc4e7cc7673ad51641958be25270ab0eae79e1d8f6103e9901b298b36f518c281e4ea730eb4b70f2558263d713726a6f15fc7d896cc9bc8d7af966203d34b24768cd68b176971d2fe0681609f2a1e6f455a73bf24d28dea61c9b060165e27fdf461f31022ff3016b9efb5b2637ad1a67ea358cd674dff45fcb7aa0c7062e8c9368fc77f057fa3dd5822f6c7aae585b77718ea69d11143e1b255e505a3c50fc82b870ef97d818c800d27c687c9eb427d37e3214fcaeb42290465a644e7e3eac0b8ae5ca40593f629ac75e7dab182d107742398d4267938f804d219ef1abb8df30c0f21e5c51c6b5b1d9f7877a752220c35e8ea325daa78f52eb204fbd422e8922f36b1101f2c75e140be6b4d1a815f23c22ff157 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x114f5578f55ce0e5395c33e96005949e94555cc803bbae873f78637799100390e0513843ed5b82d3a8d93d1ca95097aab947f02374a2112f116c972dca73401911390a170c210bd443cf637c22789d698039a763fac7866871b891643ab3b5e52cd0557fd4d48f109aaf96ae4947d066f5e0678fb3dff0a473e7032fd0458ebbb58fce22add40d6aaea87a7f340ff1aca628e03e9988b7a3b04ff44dbacc9700cad79af1328e8f18eec326dcca1f122951573c299e61c2116c259d815d03a9d5aa21c78a4f4d1914df2f7bddb9c22292cb7cdf7b1c84e50b5ef389372de28bfac8ba67230d10a9d484a58ded8ef456bca51686fad8873528ba3f3be105a46febc9e8fdabeabfdc1c028d687ccb959c0de7494613e3023c3667afcb9c0a2c8fab54b67e7ec959930043d0dabb9 := certify 0x54fb727c7ccc007552b54b5d890e64f9db432a6ed031f7a09a0d9f0d0684813261feac3816923241090c32508a1604eb200268ab1fae2a41439a3acd0982182494b3d21318a52c28ac7d3581b14e63be32797757d700bee47f4b9603ce018bebb543a281b9868d39b5c923e67e8de6622cf0745b35ee84e71f9a139030daaa5ea7e26d7724aab9bc9a29e32a9b1134d14b8110d66d54274f9d353cdafff36bdd9036d42e2d0fb1eeeeedda9c5baae0a77a944bb18016d9a9b6e3fd9cf92c8626113a591222460ee5251931841d6a8a4aceb24679839d5fdf1e3ad3f8730838bc71dfc1804169bb05ba1ab29963ac6b20ab7624ff8963db4e42b7d1e5a31e9ec284416254a966287d48b3d5696e1732870c16515ebd29d9bbe1673cd17eec891d6a70fd17fcea718fde38cfe0 0xa504cb64e2219590abb4dc6a8a7f5ae692544012420744ef1452e38af980c3b9d290d493cc07a508170473f9b266a2c3b3c3ffe5576972f0877bd95eef050d83be83dec7b9697aea593355d0d22ca98daf385e43fd5fa08b0424fa864356f59e2d48c60e84b2e3d96a232d289a65592df0aeb82ab7c31a01c33a54a71572ec9f92601a0f31ea6d958fce6579f1be21eb5b5086ecb98552adb6b44d16270c5174b92fbb1eadc833142c848e7e1a80449e934ebb8ba71f284e48c15ce8cb0562b28057fc4d4549362780fdaf17f5112660f8a80610e3202f1ff23df48c639c56dec9d25cfee3ef043a0fc89ffbf3d32a3b4ea6853a431f20cc2271d27931546c3c125b44da3c9952f313409fa1fb0447c5e8b94826869797778fecc4f15d485e75236fc70766af81bcbd463d25 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x518ad2f8d2029b120021d630ad8bb9d7b86d5095dd09f5cb70df4bbc2c42de74509acac7889815fdb745fe704c9ebcbe45581ffbdd94d667d41a24f7bed0c2e235d04d068aec89fbd7c16b3b0b586432b4ff5786aba239aa71397db281c1826b898795cbb263a0c2ad5707969b07727b8ce13089834cfb5789562c54942232bd426d62020010cc85ddad7b30c98dddac1829cd3f13fcf863279fea41624960b06f54231787552ec83fe6c93e4839003fa37b0ab827743323b952149af2abfab48b358fa868aab5f2f7b7b22aa3156349f0918394c5ff52ae5f58828911b96e8f14d9bd10efef44f0b6e6149269c4562649b21d2d29fe3e341022133f98f612057399e4b1b92c719fc230a075f5fa95b76dc49de99ab2dd98c6c5ebc0053226111ccf3d4c852bfef8b4150acd0f0d45 := certify 0x46cfca1e3fbfc8d528a8c8b23d26a34c3692a2141f129a641b0f180ed025dbfad811005fa7493371561858f8e32feec2b93c8f2a87b2e798112b975b175b51a49730d8b2371c1f05c0c2525673b3782bed1915a79c29853d6c5643cd8ab7af9dae7a05b14d9796fe0fb6764a1798bd60a89600275e7fc17b53e6f224ea34a73b61eaaf8b1f869829338441b49af3e64c4192bac920f7d1e63500317f4de7d177f714ec513d228d124562338f72374ab75737ecc7fd665f0a9ddb80792d33f6f9c62ad51bcd7069bbb5db61112a304e5bbacd739e918a59bb506503b0a7e5ed5b9739068bb8cef911a7b887cddf65cf349ec9e1600666e5b0b33dfb113f2d8f718ec10c925d804c26b9e2ddec8bc96e863b09f9157024bda7b1ad63c311d68bd3f7825fd76281b616c1205e2103e1f 0x448ab27093376f26122a3be3a7314d14b3e701a3401be79ea31164efdcd470719e540bd6fdcba61dba808e420cd1039ebebaf02a71485a5ef5e956a2dab5a8b43433e7578d9be656938d949a2976c117edf5b5677abac24daf48af48d94f4b73ee9faad55d83b2b76fb92240d1f272e2800bd98a3ad81e4b2c30df5a0a94a502340999c17347c9ac81e3c051ce36374f4b79a46be47db4138f5d12c451b4715999ea38360a585792c7d05cac8f88c7089ff0ed4d59b462b00e24fdb631fdefbd2a262019248a9743434b620cd315192470393082588197eced808e6975b225d43f0bb570b378c0f10a719c01ebea92f0ef2ff4fce327b51f561e0fa87f68385b536f32eec4149083dd659724fced0d5ff9c16319d3641c32f585461aeb8387a1254d15758631a8e4fc686b5da4d115 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x1646dd02d9df963d3ae93e73ec695c155ef25d33f112e896442600c0b85784a5e6c549c5e2e10c820041af32cdee9db03b11c33cded8d952fd81e4796eb1283dac93980af993fef23d41673b716975df9a5281f95a83a1a1004ea4c6f452cd9140e27a7c560c17bb2f3af6a2b4fa58d6a0ccc532914ed7ea3a14fabc5b3817bc9455c1f66be496dfd23f94d7a41031bf33d9eb826b85ec1b71526c176edbc4e2af5ea2a33e74145b54a7b438a7de6947469f34892bacaf4c8a6ed35402870487caed037bce6fd8424c6c42cb01a7a36c238989c7e080de5de7e8a20ba955eadb0364504b50fd6d47dccebeed4d5bb77c1f5942d5a40e1f1522ee2c0a990e9f3adc500b9b4227f5af734110537c616846b732200b06778c7d4b5c37deda363d47d4c00f9e53adf818bde949bf707083ac1 := certify 0x0 0x11085b15afae85c7c29567feb0535fabd026c4eb888270b8d0b6f280db9ff1f75e4134f301fbdc3a3850345feb7717a871be1922a8764c743bb5df95b124cabd044d44df8ec1834154d14c8ad1634e7b054490814aec832bf6eabafb37ddca60bb13e0fb03918563b5aadd117b566ea103037309558245f35719f48045ceaf52d47235bce242cc62b65688b3f328e6bbd2393d5bb2cf43af8ad4a9b1bed0114680d9f1084d7e4967e1fad647c785952e191dfa96eacfae62ca2418821c91ffad3a47887f257d998ce5a9323b0bd11d43f59b26be2b07ab83cc9c88a290040c10144bd3a4349c68ea8deaf2837b8ec2c9567841bc869c654e1a8932d8dd53b01f1b8a004c6da8291dfc74fe717c91cfe09084dccc91a037bf398272128782c3e71f8ec6d3d5de6d8f6f4230a80dbeef51d h3 (by decide +kernel)
  have h5 : Nat.Prime 0xc5f61c68ff95dfe4315052bd4431e260f3aab33c4ca41e4952fbb77851c73046b7df53067163ba280514e2efe2a7e4fd5d1ad41eadf020c65e26f4e3eafecfd8c6988fbc42518a26e82a8aa48664670b1efd13873e5cd04b9bce41930caabb006eb94b8e231e711014767dd50030e40e29141e040bcb86a90d476c8b4185c701a580b39d6cc198a3e445731efcbfad266f946c60547e87b4d51114a28fed45c2183be5eb6b3eb785204c0827b25d36b5d44ce1da4a2d2d5a02ac84517e2c5bd647ae7edee54f0b3b491f58de51a8413222d95702a298433ea9f1af242c4f170ecbda2e6797afc25edea8ba27f3995d1dddfc4e52421ee1014d89bc8984c8f7ffc5c007663d95d6c854a7813261d3fdac85ae9566badfd378c4824b5ddf00b67e08ff3bb2be1c67088c5f9aed8e64e60df5569679d7 := certify 0x948060724a347b4392a0188dfb0416dd5f669679fffd5c2e9cc8dc2c42e508e69c41f5464c9df48533b6554b0814a624d6df0334c2a9f04488eec12688dfd4624410c1363e555b205c0963c066d8c1019559b5a4c5d7691db574f944690910c7c1fcd69c5bebe87d768f9a4ff0f48daaea589c82645a45522364cb272179761523cdac124926802e694840fd16a49a599c618c149ad33da26289a5aec6fc9cb0a2cc980af10472ec549f202d2b25a062ce3c6cd3f05143c0fe526aec16a915263708904a02b8843380e98e5bd24665d8badf6583936c1992c4d02098b30cf55dd91ad3c9e82e6dd32028b563d9a1111406340c452443e7be8b6c3dc55530e65a8a0114677cbb5b4a3808cea6dc26021a031cc0c93901e50a0734129daf71d5f39d045257fb2b96e07a8d2796cf6beb23f55f2bd375 0x39c3fac7360a2e7a688eb2c5b119e385b210fd1e07cfd7a44117415a0335c8b8be4b0d35ed4216a8345071bb4289b4b8bd38eb2d833d4797d672fd94e92251628bf71008919605934f17f653141104edce3d504c621650b44129e8a294452cd340ce55fce6b976ab493369801b48acebe5e5a140a3d92a7177e78fc7f4ddef514381a1b2b5b87fd05ce1a0ad60e206ae48f1ca94c32ed354c49023610e996616b11bcec334022c5d68bb4936633ad01de820d7a707973c8048186cb23ca81862be59cc81d6f5d8c5852c1fa796ecb6dcb2b83e3c7ad739576e0395cae8e5e95cc9b28b66111e312ff299faef61517c25c8a038e76661ac4dc40f4326cc48d9b76940f9af486985ec0208648ac1dd0d17904d8b5873703908c804127dca6cba1f2c64636524152b551621df98f93dcf39ab5ba8065 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x64842071c906ed393771542beb87697d48f72c7f29fcfcc40c75712ae4fb78f5675aa221c36ce26894210880cc44ae7d8ce15864a622cf3f42f44d2c164cf300766a1cab07a7339b1476224aad004cc169c381a575a86bd02507eec41aa07440a6a88012e73953e9e978e0713a17631ae7e7ffc3df4e6ee3582ee42757046d71883548eb5ae5ce79570eeab5a3d711eab62ba3959b4509573fc7dacdb78685fd17b346e128c3d76a26c15680395d586357db3d4e8833894e80532710f03beb789ec4594ac195408de43d2b863633b9ca5b562c74ebde46ade48ab7a9204e18ac9e4a1c1804ad77877fdf4706e1b9cfea65cc84fc86311cfa2b5e1e1cd778864c252abd6bb2f4c8f05993d6967bb8a9f8c212cb119094c908e5e8bba5af5669fb07f7a29c7726f4e6505fc05e3160b03402eed409b47a7b7 := certify 0x322198db97159c25bd0bd5cfb327b2961bcd80dc651388fbfabf8a94bad7f641ee390055f699fd489d234fc455ae65e9cf49ba9737fc91d2fec42813849a230e54a7dbeb7b306485562db4c379a80a41d0b6acdeaf5727e3dfafd0bec0393d3a33244ce8f3a752060ceab63022c4602297cd66ee56e24e26ca7e3872658c849f1cc9f02ac40e45aa0b4ab103db0d5d5590b6ae3ab5ee8a0bb85eaa279b661aa5ab883f780ebb9be5848f68a1811d599c6d36d389d2de7d2c8b433796ab998e6d97cad30244e520bdb14e7a3e6beab7e2b010f0c988421cadeb75de31816e8ebbe2525cc9057578c7d80b6080082a797e79c8da3d0eb050a3a1d08d21ff632764f2b19c68902f137dba5e4e90b257b27fbb6273954ff39bcb5f9beb6fc310ef674a8a6a352771a2393a5dd01b7333e7d0b71ecbf7d9eaec4 0x1ced8ba6afb34b4c6ffade2d3ebe17c77f364c62b2a60c0fd97f58e8a4245dfce2e73739097944c540d20acc24c250dbe6be50f64e13746a481551f9331f62103ff414e2103ba3d6cc01263b23fa1039183fc4f1c236b29a12c73429c6b63f35e7d477f8453248be7068dcc012854228020df3477241614f9392656386dc7643a5538c150db70bb3d4df4b8d7f623eaf4fb3a594e2d1aceb39c09e6a402d7fa10322e09d7ed9b362cec2a12d97a415c1170c7be465adf20e9c124dbc79c73ee88a1a54f16cc2dc1b2a772cf5757ab023384bd85682bfd6a243402634a600ca6452c6b45ea405e935c3846aa7ce8680b1fb64ac52f0f5157136c571c54d32b9012faa45cf5add183ac2bcb009ef526f0d25bb194986e6e9e6546571deee9e8b31c8c502926941e24e5b5bb3b9e56d55bf40849e28892d937 h5 (by decide +kernel)
  exact certify 0x10a014ad5527b64090b50ef156d6f1f5918b1a383ba9fc5419c724f8d86ef119ba9d12c08ebdfc10449518fadde7739bba6f56a37ac5dd0a749025cfab2663911306d44fa54cfa961a25c0de2fe28ff1a6d347df70009c0899f97ce45781c9ab8068c752de4ebaef45f9cc2ad8bf107dc603721694b9918742bb59c976ec15ddf61dec1c3b2b8b9b5c69ff4874047bae4bc83dc98911db0780b4db16841b64eae8c71c44746f3f9ce3767fe3e08ed32ab57a80e8f4d097eb2cd1be080b7c4760ee208eaae8280a9ec2193fab58750bd23d02dbef532559353f29e523185d7be89dfa7598fe41240e0d3cbd8c921edc360dfa36c340edf145b060a3299c5442d628366e43e77719d6827fcec0bc2bd21592c465b0fcda88dfd3942348314f6666797e1e722281685a478e5dc953a020d1a46d7ae8252d32c111da94 0x35574dcefe54c92e4a93a1c7f0055adc5d8a5bc2e189856ed2393bdcd727e0d84b4e01743f53db6aef2fd5f9aabf5038f4291b4f87034cf0cd42a25e4197989b2c7905232417be73d73edc7b517d9a8ee0522bfc3d413935cb7779fe6b70d0c7a6dab8addee7d7dc21819faf101510294fe4ea2a584ab517e3038eee8ad1cf6255b6313b743c839efe0ba5b7214465e0e63beaefaf65d5e05db1a128719a098150a572f183732185932bb83ed953eac8e0e16aa6623a22cd60fddc0e1c568bf82dbd5711373f7ade32938baa0e7cb0420f4313951a714bbf1a159da202d554845c2d5157d29ef313da57d6f5b112c514cc70fbd718f3fadb892e17cbc18feae4ffe447122448b0c9b9e4721b21e9a9eca1d83737110da0ab5331c0580e5a98be1ae5ccbaa24cdb13a4b677a0a005ab4cb91e140a31348c649aec19 h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime12 : Nat.Prime 0xf65a76f2691182339e55ebe822a61ae767939e45516dbe73d2864524fce79c2a56628005e2977ba833beddd3f7088c3761f1bd7e2c77be8550a5eed6476a19a1cb3ef6bd44d571b5bdec012fc749a30aa79074cb7e13c32aa46f8a2037c9f179f3dea264fde33dddb49b476395ce5c97c799ae64a50a29d7e3e252f127c474c318b9b3b21ed072744b208c533a2869a5bc81ccf6fe4f94917e17d51bd2d1e6abb88f1468b79f295faf42323cfdc4b5c0262a84ec6fd66ca6adfb47634266d2a84b28572922ddc8942cea5bece56acfc1f2276a95b1a5cabdf99d784dbc2e8162d793f621e40e5039ae5b429dba8914f5cf46b510544f606c5e22f2f1abc7cbfee4ea65a2fccdf968a8a4bc526e0d5f702e8f2751aa2eec3a0edaf059c1b0c6a0d8868cedacfab2d1a54edead843ec26ed18f3941be6c90f0fe27790b8114b3620b5e17c0fd11db264cff94d2f03e4da05d97c9cebfcf := by
  have h0 : Nat.Prime 0xbf76d941f6f451e0f89a07b8c883f6c80b859337e19e14cf020b7c2225bf1bebbf11b19e538d0cdcc1aa57f47ded9fb1d3e24e613b86d242519a1170b3d8569f62b81eacb7c6fd6206c19da64d64462b9717bc5341c50accf148423363fdd6a37529cf64bdfa714ea9f8f2871183da77fbdbc59fc359cfc90addffeb1326d8e63432f7b1826c4e88c1d3c3997bdd6c938260085495eeaa785aea1c7a38d6e66ce415dc0e5c3ecb7bcbabe87831a81835c6c067cb064c7aae5fb3282d436cba94a43976dc3efd27f92ee944e2179c2da5eb2c81292c0c4219ac0981be6aee129661fdda07dd24a17d05e44dfd228fa63a897269a5a04277d96387283c5e2bae1346c81fcf757a0b520d1e449e263a1004e7026d4d918e3a975d3da3638072fbf1cdd0e60148db7ad8605866e6ed1183624a59093591d1ef7953852f2fb := certify 0x6a1f53baf7f730363d4ebd5b31baf5976238c3ccdc404676bb7722b5ddf57790dc6e24f2fe31bce5c15a5b53a0b76bf7c4f151b32b5079fbf25dd0890a09d703c0c2f4e5780e8656e77a3f20d1dc9d7656e2cde281db99cb533ea712b1d76476479c33a3c09d7886779dccfdaf7941ee4dc2b42b4550ee86e7445f089dcf9aafe497c12a428e809116bd5f312ab0d296b0d959f86d5e596033351ff834cfcd53b0da6005a80e83e86881d8da63534e36ae7e535ab86140cccddfe671e79059cd6a65db711b6dea5c7ce5e1113850614e33c253156e04bfc0dd90bae139d00c4729e0c92b8da93e11966857cce7168f1984bbfcde6caebee475e24101cc6a3d93dd7f7f9631d6ecf50f0b9f610dbfd20af4bcd8ea41a3836a074d610826101dba8a039f9fc6f35f59122827bd117783de64d01a293f90f91590154ee60 0xb4633faf3aace7342e0c9fe734952f749e27986e21bc904f03ecbef59fcf0696f6335cb4d795882cb108fe11d2bd8a38b466a85f2893f25b383aa26cd147860112fd29b3a20dfc87faee0e0d3fa0f38e8ffd042e7a737d6c0c3306ee20c4126ccef22263bce314ab11383b57dabf07dc82eca4ffd7cc6216dd161581118beb4de88814ce242782a6e4306ead2474ed9657e6026e38fa79b4899ddeba05ad4546e4f3391a97c1be2114ae8a4dbb57ccc97eee14cc1a371542c278e1dc3559e04e6543ec60f34dd43963228b209cd8506e2fb924445944cfd5dcc6ff2f08cdf7d20e7b1f7c573ff84544d975f933fe793b68b81271342d7cd2294d5698358f3faf01e20c95b1f5b0ad8838c6171a64e31fb0f16ec1845cebbc3831086d1ad55cb1529719ce2313865faf913ddfdca9d7725f08b4e2f7b8908fb039834d qPrime11 (by decide +kernel)
  have h1 : Nat.Prime 0x1a20497553c3e01a7a53eb3872ff854a8da19f0ccad686551bdb2a8e1010a6997239282db51438b0cfff9a77f0846b00a0ec266aff444077e090478115fa71e47fec66feb95ad6f1687969f38861bbe4a5b41e7b4905fe4a35b9e66ee5bbfbeb6bde2a65defb92e2852de6d77b12f4184b64c303b2324f131fdf9fbe6421e9ccdd33506852d53dbf3105aedb13f5deca7a1a2f5b683751be34666a9b5f5ef1c18186468127afa5ee3120912a0e1c7277d682d52ea4e856e91a214cb324ac8b5efb046b8b11d8fc3dd9fce9144a30e7a646bca158d618231ff57aae73414fda48c95e36a9aa9d5129ba782694b6da68c0ccae74f09150f376640bd7ffc1a94690c6212c86deebc30a6a656b4fca5ce70394971360c689f3d04dcc9e942d28dcc8acb17945e59d3a12d2fa55dd13b798d90e97aed4d39e10d10d2e0af056cda2194fe8d := certify 0x14474e5283d18486bf3da62d81128002d0a881cca20bc3155c4f7326bb0b2731e41c043bf9e035e4ea5001601b1c2223104567854e671bbde694dd75fe1465aa675b278ce4662b930a908d1ccab38631b30182664d26dd65f48beb164585c2e412e88972f1255f4ff5698b58ecc4a54ce146ad5ab717163d72e0a83ddc52ad3ab8d3948977a91214d8ef1748739864a8c6fb26d504fb6c81f43505805808d7557a8de2e2c5edec25870199f27999a97094163db0a22bc6697faa8787fe88d8ab7c3950498aa5450695ffaf97564196da997bcc9453f3686fbb611f4f48621e4d4f43eb4ae60a0462e84df415d5893ffd9bb38dc4ad4f4adf4616dad719642d3e3b92a90370c3bf88d1a1c3090ce9dd1b2a4f4faceb78f4779c720e35b9d2835789de3162a3dbd33b79f4611e5b887fb605e2bd0ac468aacd5967e1496d6c7ce286e84 0x8c15147f8ed54c0cd61de4373340322dbb6a69694e954c90158b603f230dd54ac5e91d353704d231344957e5368b56034a8e53a02881a805a4a9c9855026c852168c331a4f9ecf19fe51804cae95148b036f5e3a5679339e1c90139ce3b323a5c578d66bbfd564eb683aa76477f443f9cbef4872f9ee0e8fd4adb9ae05cdc513a2a072dbc9df47445e4013433106209fa5b475e67fe3eda70fb2a855857dc5e0e43b4960e52f3ff25554bab1781a847e707e18fe753a9d8f6a96c49bb9c787403ed84c52466d93f5335f140d1f524d1f254fa3e47f8546e6cdc28d67906fb18db9db4036da9403f07eb58d865ddabf56466399da93c6ef3c1a5f2d7c6b2426e01b1a7062646691e84280f1e106dd4fc862f3f1bdb9fb12e7b214fc1cc6c6af0b13d90a7dee8a2b12ebf7a1a7ab22f705319ff01dd6fa13e52d95c38abf2331d7425a h0 (by decide +kernel)
  have h2 : Nat.Prime 0x1e2283bc226bf399cadcfa7bb997e1f7c51ede2d748d4c486905345583dffb644f0ba93d3ab63e8d44f9e650cebbf9f828edd51fc24ce27419138e80aa46d555d7bb0a7bfe94bc3372ae50557bae60046f6f60a40b6927774dcfd0e4cb542f2788d2f8c302424405f8abd117fbed64f7157445b83f06dd4927fb46f7b5c257861b22883703381cf03af40146850900ef1bbaedd9424f0692820b0d7b18306a7d98113230853fab9e637f152306139feda9859345e5281ca50631270c1958b12ea0e0cf23845814cc49de80348a98db97fcfb41a0190d3825400c19f5f5a8a93f030f284ca51adb58839a3e07ab3050d21bf0a875e9abd8cded7f94e5e982958d2d214f4855440bcb4753bed1a8f8476b545cb42d21f617b1edb7a2544200e26b0617bea6d47f4bd7198dde276d15e6d4d60f5fa1caa43f4eeb46c06ee3862f0d0883cc2ef1e7 := certify 0x5c15b9f5f243147651a267b5949643bb6ffca746e323a4f4e869ee551a6a4afe99d9b243d5b2ba315e92a37b4d11510e3ba8c31716f949f472370734b8a9a8a1cd6c65c9adce26f6ad3bf6bab3f5ea56a249115089725b4f637a578082c2ed96e399b28ae09f6621df97726e7141fd806932472e2410b426d60c8a2fb169d83bde28c062e09a17ab0cf26c430e93642179b582611e54109538f94913916fd620a2d7cf98630f1f2f111ca0df4b51ab47a686254546a0ff83fd84788701e7ecc42e6d2e23bc4077eee704ac3d4e142e0b137005b1c6b8f6f036362e0208e75ee3caa9a1424d1099b98061ecccef73258163748060fc929e9b4abd0f78f48b9d22065adbf2c7cfd928436a787ec339ba9d22b38fe6b966e18c12ca83e20397906eac8e3127963b569792f33b11c5119c033031c380af88a712425239601bf7b6bfa514fe391fb 0x982a168a7f7277af5a903c791ee1bd66b42c720985595a53cd9c0495239983bcf370c13fd7dfded94bad653b740fd2b7e24f5d6a399ee3f85bf3b403530e54bf6cc01f50352358b8c42808e48175e992bce213cc783faee96b6d550c95f1ee07d6ed0c526c9e8b8e74cebe752bf3a3f3f1fa8db09d5d6c869b2f39044b85cfc4f1e4627ab1d82b151549155b92c05237135785332934d58911e189a9ee12c2bc832cda2d982fd342ff3192d5e06ec27c6717569f38725d16d9ce9cd2e1e75f436a3843f12f8a163cccc079d9c45c2b7a1044511553fe2d23ad932027fe9a310a54445b7460c64e615b00104f39aade3bef418a1a0d08fde419cff769cb2778462c7270ec839b9dc03232d68760202e9dab811925b0b555ab646edc45b0e05aef0493f2d11990377e29ae4a85472b12c8322ab4f479e9912f960f790a33c5c6bca410336e089 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x116ead06ea4504d54a8c3405a7b8f27b877786dc193cd75d60c17ed9ca7706f1932261c50f9949e012635439a591593e6c3431b23cd2e01d133c1246a1d054fba6193ed501a15bfd3e7282706d399ba2fcd2f4ce716a52b0a9a30c2a0437893d9d8c33df75ebe38fd8cd6b6720efe0309739086f50b4a96d08590199fe34a5c7afad2a3e5bd49b2c7f4864076267f8fa71a172c45695cd302b2a630ac1ba8cf03a824d91b25a936b440430ea8bc447c810aced6f4ce99a49f97c2bcefab18c0fc3a2022a92d435c18a33333271132ab196f765f719f2222815731d731df79c43e9c185a0ee1bdff31e3389ddb5ffe44a5723866590fc5c0b824f22a40ca24f64ddf86889b0f10228447f861b9869f3d1b8af3cb3a188fc70151500e53c510e2294f1eed4fe24599bfe32409cb6ab16b3386d4c269f915678be5a10af134f1a6533f421ee39b28a54b := certify 0x90cee706fef48d65464e8e07de39224726a997dc194c17cbea562385565bae563211298500ae46f1f5fd931b0def5e90d882184d5ebf35254a53196470af6f43539757b3ee6da894777f5ecd67c693ce35bdf05b9798b8937550252f14255bcb188847cc6e54df6394ae1be064907b3bc3d5ba5ec6cfab3e0b19ffb657007b8a87c021b1c2b383c53e274cb66ba7d397fedae189aac3081ed19af91efbca648c1af8dcc087965cbc9b2fd6b6723a78d0d611609b865feb75e7be97be9285c3f9bd4ad154826c1735f05eecbdee57fcef1d74b91cae3b8ac75ddc894755d808d983de966096875af58f3a3f61e727d6c3d38a4d99b0e4b79d4d084e2c9bbcd35eca68910eb3f7bc24dab04b58d643b79f5520dcb975534ec422f73791302a494ac63aaa74b792153e2d2f989e57be15e64e2dc2cdf6b438936604cadd05814bb9cff407a3d49885dc 0xd2e66eae852d56288ccd94d9ee99faaf8beb0bc101937bf6a95bf7dd50f946c981b8eb804d541b55b7d292b0548be7ee6ac1203079454c1db1ce4736588aa6d806be78d7199816104b5e68656a29690df7ce3ffea5075870deefc30224988cd77347dfd4a0f21b5dd517a4255f6c036618da437f17f23199f3f8348989843ec3038f0bdfe2418e5d702a3334c793aa109fca85dc9f49fba4a24dfcc89800f606b9d0065d35988a57fbacf1de85caafab5594a21fe7bd4a2d3a5e77a48db1973eccbd6ee5f03f685b65f8e5b5d83efac2969380467ccc1abe6c8ffd088fd778bff72c0e815799e06942884e326f0d16d77d6971db25eabe82a7ae6638273ff1d9cdac7db8f9ba077c96b433fb5e713cdd65b8a4241e3917e3a76bf05ce024960f8411ae2dd4464f5a3587866e9c3d4d175650c2380a9add6f913346715926459428e3d0f69a7df8a8 h2 (by decide +kernel)
  have h4 : Nat.Prime 0xea5db6bbb81969ba8efe706707aabe0444833559944db86fa7916b2c8dc1bd9a4fdf7df31a771cf43f36e99a05b2dd92fb3ab722093c148ee558deb519faa28a4055e87c3aab1e7bf250012b0075402e828d2ac27d4b31369ca7d0c9e231a55c20dfae6587a01eab2d03bab5bf10f855451705268f48e0d19efaa14815604fcd661a56afdf1999357c3b7ed2474157990d3050b723147b5e58551d0dde0dcc52b69d565d89b131b40a2ba0fc4417bbd7bbbbc4b2b97ba0af85288cb31444764387b2a0cf1c880e21603f55ca5250097a71ce4a5115c020aecbd720b4491c6d6d2cd0c8b80c4b1dd0b5f0e555ad370ceb76983856a8737e97094f29627efa22bc9b07ec59798e8ddaec23911c15e4b3cf3d4df6395cdbff49c7539a0d9c431878b0704f1eaf2e8338eb9974373da4f352ebb7a17b050ee2d0147c875efc2edf4361222b48ffc7baa2fc8d := certify 0xcb79bd292ecc6184e00d405f4f6f5854ddda57a64becc27882e80217c0d3e5b84dac66d4de7e260b39a01ef86b634adc9af85141629fcb99a01d46bc1dfa5f702ed391bb427688c7e951a02ee38fee5c7b1bbaf984f1eebc08d9c72e6a85060e6e1edff23faea1b775c4e295531f361effd29bbae6206ad863625cb0fc49d02d67553423894062a0fbf243a111738fce7188f7d69a29f7c3971799fb94a0a7f8f0b32e89b43c3bda566391f625429d11f31433c02e0edadd9f7b931174809fe4d86a5d139e344de638b9fc0ca4fde0c22a0e99943d0c714477a937400f3965952c5906414f316c21b62989bc61da5d99aa49f077373fb3589345966c721868b3fac37f20c10f7b6a28af1527ac5ae6759b1ee6c107ceb18135f4e723f5a7eaef2dc69412d92025f6c1e32222fbf5b811dfd8883a45b6aa6cfba37acd066c6af946de035f17c8563d1985 0x2b4ce471df5333f3b4c265cbb04c03845b9dbf586583bb2a1672798920bea8afa386b6ea8467b0197550487074fbe4b7f1d208bb4cfbc6978ff06ee5c1cb9ab5fd653f92d2a0c9056ecc6805182b4d5c84abdabfd592e97b4605804c20f3e3d0cfb95a78edac8aadf78f446adbd227ca16e8d2e2aea14e8b702c3cdc722fca8d3c7468be05893e92cdff42eb406fe5f6642098b41283a02303c9ef5eec75b282b57f41b83249556e3cda31c7da07121fb999c2b3e18e2a92ba9568fbe88c76e1123803fb0e361aba2102694e5f3101bb9a5276aaad3e43bc22054c6d869773e407810398303b157be651ae471fad1c06cdc30a857751661fc1c72d0027ff30a38dc8296d63c4f13a0e233d1a6792f0ce79dd54a0033215dada2c96ff9cda1e7b824206f393a282d2a9a4a5af6b85d23bd46c8cf50edbc87d9b3b00f622ca1aa5c782da580fe5c51335e5 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x1837c8f193bf6a016999d4060f210da48ab779724003b5df77cccf31757418efcceb3ec85c2ba560b0ecce14aa5153f64196c34ed23f74a7656dd66ce0532d25c415153ec841b637bd0bd5804dc9b96567b4d751752cf06c3303a74aa5cbd198f24f77fbdecf92471ea51b677028ee40b01fd1d5c4748eacd5c10ae4d897ed4c6e06ae1805e14c839c613a9c1b64c454aa11bfc746ebd182182af16cb2426b96710859fd64457801a3e2d948482006440ecdfc3b59d748f3a98f6da9fd9d47af6fa7cee20db78bedcb3273b7b9ce877be16b3abd74a138dc8cafa4e63318d469eeedb1e9bd6a52dbe4e472300e6e3f453384b1cd6f1d6ef1afa5851e493ab48b7d6a9ba0708c93e23d34685e4feed581e881fd1de8b8215c6986684c11dfb5ce5bc452eba6ca277ee8a2ca348e97eceb8884f0cb2f15e614a015ecd3d621506f50bd534217c1bc5aafaa63ede39dbafd5208ecf := certify 0x75f5b3c220e8d263b7d924ea180c322f621c484fa77cd37046cf81f80592b0dc221d32c245d6f70622de05adee3a257a654f4d425196de6b81067cb7cf3d68061af2fef9c142c94469bffb4705729e2ebd40571bbdbbd42f5e2cd227325ebe0cb50829bb9af3871390d1d7831862975f1d7b0d11d3952c4dc89185d0c234ece05525f45cd28b2b86b26424738010d194fe6d9b5054d6afd9207eccc42b7d413dd18977937d0f622fa0672f4bc7f73474e75e212ce30da22d8757357c5e99124308511c9c5c2ca2b1c577f134e7d69a2f3c5285e77c043f881c1eca62ad4bfa08e6c0c53aa31ca37b772eadc57cc2bcd70da99ac9bd8bf672892f5c91c11666cd20a141847687374bb60c3cbffb0e3f9f9768fb80beaceba9dfa382f696cd83a294dad64e8501f78e53f76df4e085f727cb9e2b71d3c872b79a31ea5d6ec41e82a90c38a1bafdddffeb6c8c1ea3ee88a3fbbedc 0xfaf626d8ad0d1f5b94e18ef5cd58e5871dced794fcf81d5617eb8c6831442e5bb533ffb54f3ffdd82d0e2e1b8fbb38625bc37b45edd7bc38f50966958fa7070948d3fff2877a9ac7f344ae3e897e9aaa1a726bdfcee366b8fd378ac6aaed0d0c4fb2b7f0c224cd3766d9d18b5dc7c235be0fae7a6f2656e4886ef8854bc283cad42e58b066d248e6aa1ea4aad18d2ec1746c841b55f799132ab76506a1ab4dcaeecbb5977d5e820f13d1704fc8c5d1de15ad5067f8ed1dee399e1765ddbc9ccea6a47da3aeeb1b7a3e39c1dd7cbabe765ec40ff48312f0cf1ad47cbb55711393de3c8b870dbc71cef8904791aad8917146f74718773086445a54fdf7506b3e106ea47932fba59d8e331576e588523b3b446de9013ea4deca2d1fe3749ee63d45a48e41da57686eb05b82f5b9f5ef324ead18d8200e244fa2b39059636e69f77049ca9e7d11fbd28a40bb5858f85f570147da92 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1837c8f193bf6a016999d4060f210da48ab779724003b5df77cccf31757418efcceb3ec85c2ba560b0ecce14aa5153f64196c34ed23f74a7656dd66ce0532d25c415153ec841b637bd0bd5804dc9b96567b4d751752cf06c3303a74aa5cbd198f24f77fbdecf92471ea51b677028ee40b01fd1d5c4748eacd5c10ae4d897ed4c6e06ae1805e14c839c613a9c1b64c454aa11bfc746ebd182182af16cb2426b96710859fd64457801a3e37604942ac59de7afbed157537eb7cd84c0b96100ed19eaa9881018d83c9b96b8ca5d44bb76ddb4d9b11ac3b314669d6616fc6b7059b33977b6317f9267d8732e2d1b37dda70353a3ed28e9316141a7c15ea2495b3f1745deddc818dce12cc8d72fc7006a10c10c33a970ee9b67c5d7761df4509e22ccceee424d0cb2936a3b97a97d4db19a42c38da7885edab9f816e5d0982f898c3e33978d794fc8f23ff2156bbf9a5d8ba276067d17 := certify 0xa67939dcf750918053d687affd8f7ec94f8aed8462bfaa5743596fa804fab725bc742be4d45b5242245de4eedf866a4b39ae308f6b49fd4ae8f55e707e7ef917ef63b41dcb6c4bd3280ab55d15491142f646c4da082b1a801058a442b71ab243be3409db2d9a8cbc6202d5b38271ce36c7316fc132b32d553f60c29dd9e4014a672a4bd47ec81227769e089c126b87b7632bccdde84f4327fd71fbc5b872bf2686f0a90e5a303f51f8a2d85808dbf306d9f1545d626504f2e835b79d3ce35547bd6a666ad25d98817a4d448322395c3de0682d0443cb4a89e4a0ea8abacba1dc3a1bb5e5e6a425ff544498ec0a3179c691f0e13d3433e3f92ab6e85bd463fb0ae8ac2b2f7f9a36da65a273ff1496fc5130b78e216e12c2ac7041b6c796654a1ed3a48ac3dbd104f3cfa5340ab3b1682456aab510660265f3df270e881db2d5e3a7c7f214a2697d816c4d6059116ca8217aca426 0xb210e3af23de9eb015733f863baba8d149515d0e3c8b53eb74eb9e22c06de53d1fb9f95c3599e9c5c9a0e60db23bb64c1bc91a7ea96ade2bd17984514c0df5845237f0d94e54a499f3cb28e2a6cb9676f8272311584c2270a026769a6df54032fddbc26656e56a6df42b62c09894e0f929e0d93ef9d3c63862c0f74881b45288baa8bc2736e7cef43c501ffe0f7276db6f92f563ea2c2e4fdda1f47139386492a46d73edd21031a40aa1cf4b2e9fd7e61be940c04e204bac481b0545c63393731a076362ec679f4ba0b47edc339624ee5059ab8273007edabfaae073bd1818b92649918322285bf975ccc73915591b996e947b8b284618d861019fdc635ba0dcead6e57652a1a781149759acac9a85e3e3097f655f5ecfc4f37f6d7ad2a2a5a1ea209814b9ec51917b7c56786f20edac8bed595e5071e7d747d5c3864aa382e358b340cfaf7f582c936764e4e01db11d2fa1853 h5 (by decide +kernel)
  exact certify 0xd4e9abf24ca27c4b0088c8c85f7354231043d13951239ebebff8a819ce926fbbbf8d853a5844fb809669065e121a4c2fc0df94a80cb3ccd44962306974783a15d0427569475e9902d7f1841f6120e21b8b7736c194d83a8ac9713a4d8bc04278208d988a63320721ab42cc64319b40d496e258025cfebbbcb4af965e0d95399af34a9512fc03fe503c5e42004d71bbeaa3923377766e297cb725fe4308da9b4d198936c49a9807481b7fb4fddc171f15da1b58f3533fc33adab230ede0d852e08dcdd8a63a8fefa478d3402f717969b147ce26a94ae48299253847f300eab02696eedc7285c5fed966238a427dad34a7ea6811213c9a45a6502e845ee7434557ed413b4a9105041bed1519229d395666225b395f0fff409c4d8df0ef6b0f5755510fc3c96c58c852b89f8b143fc292ef0ff32a9d231ca3e8ae7f6bfe6da22b3a009f616a87069b76d4b6ef96c6086cc8cc22bac508a4 0x407459b104d5fc13f96937a87633c5ca16d7d93eada1d24d1880ac63ae0e3123f1bfa2fe6d11cf13e3f5dfbd11fbd644ca19f523f78b6747141f8c0ca1d132ed98f3e72f62f79dfe3c1da10a7f66eab8376f68da167612f234455d631d791fcd6148d998ea3e6db982d994188f601814f2f44e7eac7e29e6ae424246f0ffb92fc58b4b489f2435a441e29009777d84db6ff9f4c39eaab32920bf2a8940a96a12f249c4e18bc125d8dba38bd2921db52143222a61dd52fee53c2277f79481cab97cbb628a144a3aed612426eb80a3eea3d619717d03191df4e1ba25af9c642346e1b82453d2c33518befd6cf16dc7cfc4c09b47fd4135d4cbad4b298569a57c937fa32a94dd5c454aafd6161a204f6322df563c8d18b968c990c3864b736bc3cd9fdf3ab896c2e64a34f8d547f247bcbd8a001413a9490e54622cef6e65455f402b2d3eb2d09dab2b5df356e3624419bcacb5df90030a h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime13 : Nat.Prime 0xbbff8b0f9e5ac07e9b0054a10449e99963e209d1832c14f004bb5268f78b68bc63853cc0bad6787e95b7e467140013943887cc7681bb5bc9f5fb8cad392b79e9b8e2ac63a503199eef2150df7dfa95c558dc5b9c67443d9b94a5343aeab3478f9e8792b7936b50b0c8c13f7d6068f59479bc385ab2a50999707c424e907c7b808699fc84a613bb77758bb83c2925b75f42ebf1eec99712e29dd4adcb37878d6820757a5de897c08fb6db5b6010188940e12176597e27f2d1621a16c0f5345d5edb15ab66fdd3a4b81f30fb647338eafe055390460131bf56a8bcafb9afd46bc8f5e7d21e3b8f60eff0bbd74466c84fc661cf24512044742dc7c94dae2a73977469217fa8288c4f8af55faa1ff6e6fbac8e61da8e744dedde508d322b4f2481eec98bb4dfdf87bb8519755fe8fd1db9234d2d7c4a8a4fe29b670b8f417f3457d46d20124901e8a0bf96d87008871b63f9c8530ee7a83431e08efbd17f1394b6fc590a410169a68b3d513a8371961a9e491bcac809a8d := by
  have h0 : Nat.Prime 0x118ff2fac7fd7f882e09a0114c78576aff224608710e12d3c1c2126de30782e204a885a06b674c90bdb05b505c5c5bfef2bb7bc23eab895500ffd446c6975053c8bd3d16fe28375b34ca1315a7f4ffdf82720c5381bce8a9ca38f398cbfa2576f1a29f13b31973290e2011d6d96df619d1fab4aeacc3f97ba3fee269b115c152e8833d0f72b25c28ca5b1200eee5618810b040dc9ba12c575f3d32f13bc776b1bde83334771718b3123e78154a1ec9b901aa77b2fb8b704df27315b9af65415b471ff92f021c3ac8d85f4310ef0e1930cb39a7b94d474cc55f5148b587b1f3f4e59cd6c1f36acf7b5d3c6aa243b2854b2d633f9d7e6daf3763099dcc5ef89f608d3fbae8705c4ca9bbff2c9e4c9354b634e421ba4e2373b7833c74ec055d1c3ea18d893a9b34d8f1b3a9cdf7ad4e57f0f3eeee06a7073c2a94e84614ba1c7fbf0129107249d5779b772f95515aef63279aec1c53e081399d := certify 0x81770baceacae9efc736e2d4c9174b761450ecdf87b0a20239671f190242e7aa2ef41760b62b2ccc408d8cf5e1f94d07a1535ffea3104d201a02dc7c6445c0b69b0008adb4b70b7e6e0ab953e7344bc9b7056a6344365df237205a4fa22b71416255d74a4bfa56a3f2a003c4bb46bf8d185de66dd6bc4906131315aca8c5b6f2d37f8288b07f25879230fa2cbacce3e62651200a8fcceb8ec380947a7c3994bcc159c1b39d0719e9d0aef595d062459f9507c81d279c887464fcfed79f83fa23a6007db430d9811ad25b11fb58bfad53fbb4a03834c5fa4ca5ace807d94474b774c8d92e622725868acd6530de2a7d0535ced346dc2522b4e7427202acf70294fc1cdb669a4b4c85f2bd4a4f4f4c4f528b31df5a25ae1dfd8007c5cb27659d5005092e05e55395a7bd40ed6c95876efc4fcec86b02dc93a101d48b6c50806d94c7af280fd1f4237c0b015b29a51b713e5c9d3f78d986df0 0x33a0829f47267cdc661e73522cb346a5437ca5be7f594ce932771be2637f4a9f299feb84cf5716ee0aab0c883efb74829b7e72bbcd73295393f3a74624e8a6f1c9f2e8d40a97ba429bf520a665714e33265b1efb55d2b1497f4d3c60743637f39ba15c85c9f48f662a77c40f0bb5ebda1c20f7ee179c5f76518473cd0507ac27c95d3d72979e6377a70270bd13897fda969c2536436b6af3417e25d2786d844a67bf4c20f2ecb07e57fb4bb9849f28f8ed1738ec16f8538ee5a8bdf78726d58758dc7c5cceacbdb6dd541fce3bea018d8631a39dd93dd682438dcfb5368ab9e8d3a7e46aebc48e5860b74f149f720d825d2542fc95c422c35d6266b37915fcfd169335b5e15e08228b5440a6c6dca1a071f972219b7bb82ae86cc1ee3d105cce2de68bc5d49812cd21b9de89c2fe2460112ff195add77256036106603f8b708a8ed6f40dc475eec665f1d0305bcb4b49bee0840e11cda34 qPrime12 (by decide +kernel)
  have h1 : Nat.Prime 0x3eb3f1835e071154345e5d7dc305a81c02e85e0a23a43f3809c6e5cc5490d14af4a1ad16bf76cf5cc53fa604e9c1c0743ea15fdb83c070517d9163e4b1083ccb22b3a41c176b95a3a279782351a8b98bffbb3002253476ae33ff55b7884319c2aab69bf45570dd28946e7fb1144a98a82fb11917a4d3b0bb6f84045d5a3fac3a022490012780cd09a279264754eef637cb954793a3a5704ff2087fe1476e25c6980706d15130762f572308bc06dea16ac3e777a203bfd790554e99937a98940584f0bddb79da81cdf06066b7e5e25422d4cbbf9139523554d42bdffc3d718602f3f926295d07ed5e2c7e1a77d9ac1d319ad862e621d4ea17216c96c80e9aab4c56bcaf7e9c03a93f345ac890399c8246da27b94ab9c53eabfc2e608f869c1c1dc1ffb9bbcfb9c6e1c6850f1f1bec7ca08ebd8b938827b5bfaea5eecbc5b96762e9fc948aeeb28bda0a8de143b9a2108bff899c9abea377bbf3 := certify 0xbf062ecab3546a5b55c82e39a0ade0dc34f3033de2521d824ade77bb9198db75e8912afcad02e03dd2ceb58bf914db2fb330acf9318aa4a8d2a4a3969e3ea4be9e001ad09f8d301cdb18cbd9be3a1eaf78c10975284a6a11f0367ea197a3f4d57c44647e6f3ae4e337e481eccb7e7e9d62a2bb478e7df8ea3847a308cfcbc50eba8552b86eb500755fa9ab80a6e24fd72267c22d26f4b1a30dd35982f24a26dbe710c7a957069885bd8c0a0601968bc26e6edbbbf14eb00d060dcec51b3fb312119b42ed5d25327841fac565be51bc36f552c63e0993591fd2ab7f761d3597184a76a55ab04cf626dfc43372b578d4e03fb766b845a122a3ff7b0edd2d415566eefd1da54284e92f50162d179da431e11bf780a73f94d0ff4883b48ab0d002307ca98d453c50722933560b58d7509486e99ca611bdf7bb89f5e05c6580339222f5e30875b16fc593393407b3028ef4bb5771f070cbf4d4ad2 0x2e836593aca12d79e8d23c93178c947c745447c6a28fd12ed668f508e43fa9660a9e710902fc706cd98c5ae98dc047b82e9bd642daa3c27e4ecfbbaab81de319afb68a96c9e5032ac7ce76a384b4a070af01d8d5376b9b48dfdf842516ea3cb6da0cf296ad09b0949e56e8d12ad211b98d7e29ea0fe2a5ea69a5c1ef735cd2fed6da75bd888f55753e70303ff308317df0671e39f3935377d28313618db4e094d1a287fd65105aa1b0fa205ee07d98f0500f0f3272c4e26cd69a29a41b7d67ad4744104814d67c396559f60d041f592ce8488eadc084a2b7727b0a600ffb7c95e77e2e155aa997767c5d44e5b61b9083dde9ae57803017fb98405fcd5b8d0e3de4cfc63045e875c29b034ca49c44e4053347286d3d029df88be26e9703ebd1972d45f5d1f421fa32036f12cb607393c9f7cd23966c24f2eb98c60f3abe53054e390c3254f36c549f9fe5db30d5d9860c1cb7cd13a4b4de095a h0 (by decide +kernel)
  have h2 : Nat.Prime 0x66633cd6031d5bbcf5169e3e2f478c493b9195d78af0819e805023d4e8ddf504617d029e82482d393ec043d1dd60058c4b5d78a1ffd6c0c8902ea8d6b24bd0f5000568433be1d1dd5b18955c625855e2317bdac77f76f24be415d74a1aa3b94f6099c97d0a1b5c52a083132b62b889a5aa393c8bc36d1e7d74f96e0247b71b16be46ba9ca9f4748a2baaa50b53d86e575a7ddef46851f374f70b294d8cf6c52626245fd7070b9c3bd018ae7a333a69d2414f92ed7ccb660332a62e93dfe849453f949459c6f9f307bf56c8c62916f674e59b82059daffafce0afee82b32288403014b758d588c7f41b204a07508407905bc5e9a5246f924527f100ba79ba47afadaff13987381277b356bbcd9a7cd75cb6d89e3047dfb3157dd784cbc8fd23a64c6e5304b99f93c2bd02d22c2c519fe10905e391ac35fe1c105b95f3f4b1ca6c0325c4b57704a8a8be05810fe51add8718abf80a8e8d06c46b33980c97 := certify 0x41bf1795d21b6f811fde3b884511256b831b31b373bc91c3ccdf851c95217a4e918447dce4b4693b23f97700bcd74fa3d07594bc4b382a5c0b5e25283140ba3963eb7827dc404716417afd83ebf920ab48c3b961abcec057017f8c0bdeea608041a462e96fd6cb35327a7609f55ae43575e6d5fe8c106d68bb4293117ce38718ebf3b9a9e0e040d2871df568fa3570d94566403a10ebd37dcb9f3f45d227293de4288574323a0e56511a436e7033e82e5bf1a931f37cd5e991bef8949a086da7f05fb8ced1e72cace9654731c2e43edea0bfbfab5e1e4e7b874e03dff8966b088daafb475326b80b29016c5fcbfe0f2c70712dc95386da86a1976e00339974eda0ca5dea1cdc3441ba39ad34e9a6be9a44a986c0b23ff2d4ef845cbfd307df90a0e08bec6ac1faf069c5e6f328bceb12e16d775151586dcea0dbfc88ef3dab7f55924f7d588fb2dc660d1931d4c36631da424649b8becce221debc1662 0x33e97f46ad649c2eda071a2da786521f26729238b88f29afdecbcba555f7e9edeb12cdc9e5afabfaa22a6d768de9237c5d55eb4f1d7d336e3ee4193b63a17498a76398b4546e5b4b5773e8fe020122bbe1b1929457460356cf4ddd9a3015b746a0d441c96af4a126d3f12cb7c7e9bc31b98e62183eef69788afc78ce2d6a30b154efe7a8bdadcc46057f359287ea250cd419f2225beff850da116928326cdfe85c89a07538cb4ce3e42fec7d858f3331d1386a35025740e722b538e0b6245a49c3e061d1d58378a08f7e1e2008c854c5f5aa4c2c3a387634cb972630ff908d78b8f951b6204326b3bb87fbc598ec545166a8145f9f5f6852d51bfa1ec2b9fb058fbaf5bc40ce6eefca05a0f5bbb84e7cfdf5a90340f39e2da34db2f80abef45d4eeee3e1f9c79b9fc3ccf02ba197c3328263e055f734c03bcbe0ea830ac97df568f858eaea3b2d3bd69ed603238a7a4269ab8cfc5150058931147fbb16 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x15e57e6a9368e3f56124a7c503e322af4c77f5f377306ee41d1983f6f4c138adae16b0bf478bcd15e7b2a020ee8e8002222c5b8636fa7a9a6dcd2e8999c6094a65ff62e8c4d9569a961b8dcf44a2c0b0d948030cd4cbefd30fbeeaa600a5c084c9d38b6b6ddb86a7c0b9182ff04d33db388bc025f9788d4aa80c69049fc9795c10c19b9e94b914251a3071666756d8d35e80a511a615af8b2e528a1d225dcb2409f3b79f69efdc3fee0a6720add119ec5c1a518a45b18cc59587738b328f4128a2fcb31acc28f88ceec4c8898ae3f692dc5a4d3cf7551f8475a4dfdaa6ac06a1350730038d312d18cb7b329e395b4ee0bacc4fb79fe0985b8cc533a85abe806b975e375a641a870b2aa8beb6c8c2b425f01f9c6a1be40244103b08daaad34098fa57fb2a1f68a2213f43dd9ce2d53a287048584f8b0e8e44cad277b4213608726436980f18d6a5a527b46e86b87deed1837cf512382823b3a8669e876c2c4355100c23 := certify 0x47d1ab08d7a3999762c41f2dd907bb2e2c734dff284efb3d6842bdd4db6e0801c6b2eb17f2dad96bf1a14a4373b4bc8f24e747dfc824f1f9ff20b3a1d4613b2798ec0501cc11727fb70b1083bfd90edf8bee16d4a147c628b9199526ad52b8af8d1e63dd15e0012e636469cbe904aa1d1cb21678c80598bf7a3656278ed8e22f905983e898d9bb15d5ef7c80b3222af2d8e615ce32c20278a9b4f854c27928cac6d7e0b39532d7817c955955b083da9c5176802a7bace8bca4e1d88cf31514b897e8adc20bbf0e8133d8e831cda235b9eb056238baacd9d7105e00026bfaf4a7204a187b43d6c9a4702d8d7625530903495b413411550e8df881a89a01144ef9f6f812cc28072b93e23da5a9208d7bcfa023730e95da4ef8d41d8fdff121f606a4ab9a7b5ae678a6586792dfc4c2a93052e5bed95a082fbc79e6f06b9943c930d04cce6e863403fb9a65e1928310f17dfbc639eca1194d03b0ecae24348f0a2cf8954 0x517005a729f6f49b843811cce3aa81b1a63c6cab8b2024ab73db358b1fb78f9a6a4e3165b1ff311b2749cfbf904bdfadc0a2274e8e091b0a742db289be50f8442104734a4f46a8d91eb0b9b6b367a9b0810b3a295d32fc3c2c5783855a214a706a9c385c33eee2629a3ec1a4ecc487df27bfdf9a68f8130b3e9c6700c641f7afa5fef04b8597bfc034c12fe00d3549cbd60cfce0028102a44a7b03dc5d58665ed20694310b79571e24a913e8f3da2fd8f5aa33f2936c17892e45638faf119d27cf102f33d6597374d69450f69970d95bef8000af2634c5572201c0c7b3ca09c4e093cdf28ad3ef67cfe1e6b1ecf1b46b39ff943a48e2ecd02177bf0aecb718e1cb3cd0c4f658a80156d7000887506074d9b42ea8f75ead909fe7549197320d5a049d7fe29aaa28de81f405f62ed16ebfe4067199e138ed6c5ffddac9affffc0bc85fd94a766d49d7271b601e2db4b0aff81e5e88a65378866aa96d7d8e5e48a14c402 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x743df99ec08b8fe0b860dadc8c7fa37f65aa59d3bfd18ef3e42763185829d5923427d88ec77f1452d51490c5aa3f48e91e4b1c1f0d17ab1c13f3809e8ab8a3f45cee6e2bf196cfe43c84d43bed4423c6e0dfcdaf8d4072c9614b7dc9f90ad97580ac43cbfdd960c2e810e07cabafb7801bff4cbf1f090bb477700c549c7be5951723abbe1e62737546e58c029b4fb8ce5a883290ad7094812549ff18ffe0d0929a86b8a9a06af9a860af0853095e57332fb7ae22f6a61b4c299c9f6ab2961eac5952b334ba0ce72d65901e33a42fecbe869e60f5a754c9ed297d1b162596c1f38c2f3fb351e1179ffda918a13a7b1c172db17b1736f79c88b3b427b7f180e9beb50c4ca03b72eb8ffa30a0711a3f68d30e683001911fdb5bc6f8c798f305b5b1554e8b60bada724e3e13e9a92cbd09aeb96420872a8fce2cde7b9a23a69c8db9f96e6f073bc479c7efe496250ac416fbb877017b9e9ee10e07df2bc14e47d12958bf6bd24f86535 := certify 0x43e24f4822d928e3be3ac3ed54c6a309ee8dda6f05fde5da153e4ad240a051e52f7a70f245d5308a624692b62e35a344c8badde97edc38a5ba2754c5450eb86a5ca99a8b7bbfe6ce7a6718c84de488f75774d9c48273670cc2a60071e3123180f80a4d179475d6f104baf020f391b62f6939452b9786f909d46646ac7d1010bf0b4ca40deaf42e97ab0f9920fb78f8ce8b935b37e6a4286bddcb95a73c3c51d27069f6c5ffbf6e869dc246ddb7cf3ea19658aeca8234baccd5d629f2bd0ff8f4bf4021ecbc445f4f29b4a9a7394da53843896b596fcaf5edc5d2e51eaab539a58d9f73e26bf546fbc6fb1e251fa136e77d893e12eb467738f31abf8546d1abd6ae2f9245723acc1571cc0ac0a27032299592335a2853a56153760b91f29f64751a5caa6faa4bb9a7ecbe6a458c3f91e26cc81389878b59c26a2978d0b3d3dddea17169390d7542c448d5893f2a71ac1e2243d0845524f57443a22471816176050deecd087bacf0a 0x489a5a690507c32df3bc4ab4dec85e5b9ea0a9bc9f6792107a48a3561c44c8fd7ab2e9391613fbf1cdf9d69bb5e61105edb47ef47796525b2e23825d184fc20f7bd359b2cb49f7ce59e2db41b425d7cf0007e2c32bfe053dd0032de050468f743b94ba2ae5009b886f70421fe4dc59dd7d006e19860ddd9c9a5a77308b52abccde4fb84e2e85124a55d3a3710f858a6c46e98232e031dd51c173a017b842782f0472f04c0934a1262a86205cdb7753ea9113ae72e1e6b95dc286a88e89db9cf720f9c7bbacca5983781559085a4fd1bc986d8d5769499fa90d109f52891868f9e5155d31806d291063578cc7b949fff1115092433d634c52409434e5968940d676ab3ad6fe562c14569ff05e036f32890077b1419a8d5a0cc58a57a6cf192026dda9636ab0606a038708cb8d5752dedf82eca4370a1fcdbbc7e44800718f007e4f784b3e57364047ac3c70127d248acd5320cb2b67fc0355666a96fee92db4fc3015baeb66514a4 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x551f449ce9f76d2d955705c4e532743c97123e76752ddf196a4dd1fa9d968b38a48a5b6eb154d98d877c46d4ff5e26b5fc82d2f897b0d3eb1b96d7819f7a5a36910651afc0dcdc24fc3f6fcf88c3265850c6b2d57ce956382c43d9fed07c1f7606c6020b64b10de7852e36ca08f2efa376f2fe7057375b35862c904b58a04d75765f9522c87b719c42d50329282d375019e4a4d203cbfd952216caadc59b1cde99ea36d6b1e1cbef4569fc832ac274c82f7f27ab6b5d106c835e622b05c06f5e2983a48ca9b78a84a8921f599ab78d4f5503865dae0493c999e38ebb48ad144769f07fe3f55ea8a1e8a60b6357ddbc0ebf30310f2187e74c52b851ec3d8feb3b27e0d7eb8cdb26771351f3ff19dd6191393d22e88a553466be4f217e9f2120305ef3a18f50c8b8101c914e4904901708ba508a02702a0c9a9481bd133c3ed25268124844051b49ce42c50a04e3c011bd827b830c6315aafd8c2da88d16bb32a9b8383f89949d89d74b0ff := certify 0x1f27db49032a052cd9e72a5d2736eadb69daec60e8dfae13eb96ec49d7e2cc8bc0020fffb0183f988c221fbfd4e9a275392679173bd8348550c2a27ffa3f65746ac675ddeb12d8ece3558328a22dbc3f3c433470ab6b934ccca877d3ef2a6cfa33c58f3ce4b17aad5cb9ed6f10259ffa9d996a676358b93009eb4402dc53682afb7b27e205398d7c6649d23577e352e6bdc42c2e6db360c118c595540e814bb781c1d86edc033189be4c9474a4cb19c7a7e28ebfe471461f7fb69c14afc4f8c0ec937ba7bfe5a9a60738d222809a73027e226fb62980e559a9bc5e822cba4f08c2e05c7b70d35965979c0ec8de51f1f59d615f49e6261155c8ffc963300af2c22e21ff62049d93c177f3062c8ad63948957831f05949acc4195a5454c21fc01d37e092dd934182bc464fa59c9e2f6d9926d20b589d681a3fa5f552a4b20cc96b6183e62edb4aa4e5290a5e5e46c55e3aaf6e3d72749388156f2f05748f64fcfa500eca3b645858dcfe1cc 0x20f5344cfe47d9958eaf2023979b0a1129469086ca789a69909719073aea50cedd32855c25bbd1c90f3b5ead16b090dbd0164efcd6caf2854bc48a1034bc3fde85f42d600ed8d51dca9bad2c11b7b898b120db807697e7aaaea2f5f6be667e5a459e52eefa31671c02c49960044b38299262769a2b9c6187e90d7cc7a09f4d65045037d09df2e8207eebeb297926ee0a8f928f83b935e8a520a508449c98df1dd7528fa117a4a1ed718b9281e73ed7c66c502ba4818efd93f0f053e08fb8846671b8338cee1801fb7f7cb702270aecd3972d3dba809a0bc6542b3366365b6c69b019eccc35ee340c29ff67d57e74bb35c2d6a0724f5e3ed7171221b3c9f3178fd8ecd9968ea0cd3d430cac2aae67c801f75508a9b52f8b9bfbe5ab0c7a2faf4c35ae0bad420ba90085c2621849cf296c2ff71d846e389eb5f9856ddf2f13d453735cc0ddca7be85c3d09222166894a82c01ffa5f46c5822f0d4e31ca5d66905188d783dacdc256e5ae88d h4 (by decide +kernel)
  have h6 : Nat.Prime 0x1b1aeb896cae266151ded340a58425d1b966944291b114d023ee3ea4c5518cf49f2b83ba94607ffdb08396bd03eb1644c8320cb9955059ae6a41bf4cf5a8e48d30289d2a97a11045ce0d99cd8b0b632538e622e8bedcf9d8c298d9680345ec09fa9f865f6b36c07b5e1f38a38812b13f034b5e8af5296105cd959b384806d959405d16f6495785b8b5e60a5d0aac256c539d3f01969738b07d9dd14c2ad713cc53104c7fc67ac1745ef488dc294f84256f8cac1b18dfe51e7dacaa8750e4481c455cc18b0353888f843f1669cdeb2ca0d5f1b2899a6bd203fafc09f820aabb20f760c2f7687f38d408a571fcf17c54e1ad9baf8864eab7549ba287574889a6f0e166719b6e8fb4bc3a9fdcac98c85fca7c90cd36ae85d0990f6bfed18caf66e5e2b5f614bfeba09ba1517cbf9f3165524144854b5ba9f06addcb2b044432d4a41a5aeddbc9e1ed9aea66fd28b1749f0702e15c3682b6818105591e0794b8305959cde28637c1ae0682f391072dd1f41 := certify 0x132aa74127c1afb7c9cf289a72d42f1495c0cf3a72950254616d831d762093a46c34e92ca25ee720de37313e6fa7f823f6750b6af3ad4d75e8f19b10e9878e8721568b072700ea01cac7b56159b3e418f50947a6ae19a35da6fb95173694c0d1cc81254cd967ae099809bd8b3834c68572f9bace746634494f9f93317d93dc0945f71d4c6cbad943134d7a5e21e40fbf898fbdeb9c390d0baeb05aa6d492d345797c917dbdc4fd1bc591de3d87e7cd28e3095fc7fad86f4d2cd084b3e29e9327cede3a9879a6752e518710022f8deee5d7ffd08eaed00151ddd242941460b042c13d1443d9ab22c24c29dd81d7e1b75ed36087f7ef42df18d24cfedaa7affa173348b219a4e1467d64bac7d7a21b980e8edc1c54984959b973319adde8c9c2e1b9647b8c09d171023c856068503965d7fd9774018213aadc974a03c9cc8edf357322ae979c1b1c9131017a09cce35ab8682c2e0b150f5f1330e17e5a4b0e9f2f4a4e769220720ed0ecbacfadb33ab1b 0x38731f996a94810905d31682e2ef566b2949eebebf95eb2841dba289708c0fcf2fc30705082a41756745e0671648650319dc38e25f97eae0194b01ca4fe5dbdd2e8197e7dd6a54dbbfbb6b334459702f993e092c964979ea38f725ce529b8b7edd69381a25a958734971d7021c1775d365179e89b7bb13d82c84a95d456c2270e26f4aa95277ff19784961259d02b8ee0a9a64858706ce595a8c2361ca94ead235dfb91fa02b3cf2893dc1839910be6434853f93193e40f572c1eb966ef7004dd101cfb6b8a1d5bfb0c33667e8bfa44681e30a9584809f45019e1a969ea4d499aa5963bafdaea9998348f84a7b9c45549cc5ae85943993c46d5c8e1f31d9ed5d0c7aebcd887e06ad7411147ae152f1664a76a7c217432645166fe4af86d70f3f19ee5d3309f70dfc215019ab3b4eff7eb8e83845cc694eb1ea36c91deb2752b6174097e9df566bce0dd6db090c3e868634746b847ff827be3aabc79537c40b71bc4f89bd40269f621c43dfc937bf1e h5 (by decide +kernel)
  exact certify 0x9ca423f9cd06a0d596fe3965df61b377bb6115a9a4ddad2caf225a88ed34ea49b63a55444deb8da4e1f496a3c65f405a229dee0082f8eb5bf83a8d3f4614e2cec3a2f078d3f466ae3d46e1eeab734fd05c9c33e6ad4dcd3ba37d0251386dee061b687c711b8304ab1a4753491f11c907f1af54624d9d7e2e1374fdac4ed53f9671a8cd56c025375ba100dc7f944deaecedf21bce82d428627033fbd237a7d1890796ec9496562183d5595a9e83eb060c996aff491d77361419b7936a2ce4bab0fa88d65369cf776a12a1e8fd2f1dc5eabb20fa1810ad34a4c96a67d052006adf8d7a52f9edb5042c775836bab8e337bd7c3dea38cd76df2c874bf5fc03c6b60078eb9e97211968b74f79aec44a17199d1710aa74e0aad4427b2ca1f598a3fd2a1ecfba062b7da243a55661c7c9ab3b1136651e8f868b732c57f10c082182a8e7a802d1952b2f6a67555dada87153a7447d91b8cd07e774bd2fc6b26f8191ad0f524a55fe6b5713f75b8e3cc4d6f9058d3ddf821ab86 0x6a0d8ff8895d9c5bf8c6549785139ae298f273ea55e8d6fe72666482c408c1d2e16225afb1c75711fdf3f62ae907cf92bcb9aa86a145ce914e4bd6fc02c5bca5c4259a164013518a354a13d071a51ed9841c054003f7c9ff7c17a38633c04f3dfc82425673b76ab83ad992610be0d0ebc389ac6f550814598a2570c5bb48b539403bc001e7fc86bdfd38413d859f941aeeba2dd89dd26060930231c3743334824e6cd339b589f704515ee1d089b5d611f16a19501282d3bf8a62f02b3d580db17988ae6c2b31330a0a12ab4de800e14a8fe7614c7c5e5fb5d643c947f5f65393d8055c37ce52a20337702c58e2e96df28423be5983cfe4b8f7271ff45b9ff7b4f7b6b95185823e49b5b8b8684953b271761ff09e3e25443fe10e0d28b8675162c6e006368eda780f0fe5f4d514da252a84050998493aedf932a91c428aaa99845ac1ad1e20510ff23de08a773d1f6e4a3bb1acac67af9d61c32ed6265f03511ea1c3f81fcbd6b2a3fb1078282cfb01e0af2e4faea8f h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime14 : Nat.Prime 0x3be4c21485e4069c15a1d7ca923760e4949b2b87daf64c48d4f387834a1f3f30b61ef1f7f0de0fbf980d17c56f4152ff1955b10d19bfd9cf2d36e6bb137931dfa1a1d4308f326a23b2ab72d24e43747d6540d831ddf799df531dcf47d1f58d4a8b91d79e4f1fb099000b10d3ec77dc944aebe367b7ad674de960820895eb58570b5dd801fa6db44c2db0a452a06d9cc1da15aa5eb0dbe787815db778b5a8108a430249a55b3b7072e2e94458c6c77835577eb6599ef1e45b4166dff05102a362e5c0f778f78ac0bf56e6c33bc821294a2986b5ff1a1b8a415e60c97c90b33fdd93c77f5bd18760d218af9cce90f3e4dce6c558ef83b7a3b90645bb77805af29599dbc9ff76a9fab68e669a2eda14c57ac3692145952537aada5693ca1ca18811cd4ef27ef120da409928ae754bbcb4fea594f955b0573a8f6a5fbdc37dd7814fbaab47f21359893a15b40e8750ab42eaa609b085f6359048b8e4894bde0ff0b0c5e3f616ca3e726059981fce7c998fdc6a12194f16d563cdfce5c853aed9baad7fc9e889d916b05b86fae57b1abd5de38ede15bb241 := by
  have h0 : Nat.Prime 0x291594137b4eee3c9e246d4d90f02c9fc5b5ee02c51ae3c4dd10ed99589d3eb4f455ee24ea2f006b26b0ec73fe800ba75967be33cb6dec355fc83504a40f9b6be932ae65aa4e645957cd0a1977df33e22df13b785465aa8bf3473a2ab771baf644e7f299568ab9098b875164214fc616a104d1c6d8d8328172949f3b9a75338a1f6f299aedd8eede83abe60695b5a157c384d233890fb181271159aa44a4969200272989b517ae43757ebf023313fc5931b7cd79fa00e4eb4c5aa89696d9f7198c8a8735cdfee2c4e683370523719e4adddc0cc3e894091e78f9d01df0ff8abad251838d51c38cc5940ee99783cae4b3dc08f0911237b4a8897caa014b60bdaef0e1507bf31029fd6c5e65fe9b4a504726bf2a520d25a65c0baed6e8f2d62ce72a4eecfdbf224bdfd7d38c7e030376ac85dcdea1f10a6a09204e014914e591b95824aa7d33fe2bca53b7ad7a2db949fd9d6347f6728f79a6a3c8fd483fc579bf5d33f1baea38cab20068967bcbf7aa75a6a236e6cc962e2a0ca8cf1 := certify 0xdefd51d9f46defddb04edd96d363eacab350f3fbb351d1dd9f2231977688e89edf29557b803105065b0a893d1f5fbd95b0aafeebacbed5155f30506f201aff8ae146f2cf211c0d340bea3054e06589c773e042473339fd03c8f85ceb4975a383dea0f41f54621e71e5834ba7f60f9c396a1abbc721ba249a939259f69bb795f43d121639ae6476e853511efe50f8bf97848e476583200cf1f690146d305c74a2b7bdc47e1e342ca952a5985ba1130aee0d5da9a3e88e83ab705abd0f188a7226a10fb9c8248aeb3d85d82e4ca0849454280a4d62ceb31adb84cbfc7a3004f23e97653df156e337c6353a7794de8199cd4ed661d3385e54389cbf58d34547b631b9693ac4fc2fb782432436f333404f08fbbefe8cefd7f93314ae526428a28f633b128990c47c5f2c00af18aedcbcba6d3a197108fc6dc7d2a8be936d3e761ffefd54e96bf013f4090b016361b8bcb7e28f4ec878262cbc6203bba07c2e39020f82013189068302cfa089c95aea436d64ad5642650fda051b388d28 0x1b901db813a5ed55e3d59dcfee7a9bd3d489ef6ffa475be979554fe480afd2cae841ba7d71e48e285cb808a145eb3274b044ffa743c31ad5bc4d7447ce7ee320895e3f92931964d7eeb5c02422479407cef0df2965631e87e8e5d751043459307f69ede1efb70e7aeac4c7a6df61af03a08a156d79acb6b98e388eeb9add505c5292a6c63f687efdd976c5c16f61e6b476b0bea7d0d3123a7a9353d9096ca94b41bf0f001c0136d9228af11881158a10724dba2d636075c03ead0af775eca1643c5ba9fe17f2511c10a7bb28e3f90ebc54dd93b5f12d491776caeb89dea4835dfa3e9e3aed5ef6e5d6eee791d2051f118c55709405b62fb3207761d61e5c70ae77cecc4643ba5a5b1b22cda7055f896921dc8a2bc9511844c63828b9e1f6a6550f4fc2571085f7a2f6c4f16368a8c228a40da060eeff563b6cdac3fd98e3636b3bce3a68283fd2b18e6ca1e03632ff707695c4eb771602765f5f2c6343c9428841879ffdbb5583204b0cb0ec295f3246130aea2365b397a395b4840 qPrime13 (by decide +kernel)
  have h1 : Nat.Prime 0xae9bb552cc0f7481a01ad089a7fcbda70845338bc5b24804ab87f1cbb89c4a810e6d341ce347c1c7646fececf9a031873bf8e85c20932be2d712e153b942548a9f17653013cd2a7bb5276aec3d749c8143413cbf66b014d2c9eeb7358ba35a96a4d9c70bafcd926890ff19e98d9309e02c547b8d1996d6a626f7a4bd50721b0b059870d272d9f731af9a919bfc43edb4fef47d5b0682b264e609bd13a3bb7fec80a6708941a4a49eb35aabc95914f07b134d29466683cce804814c80011d4dfd410b4c4e5bc195c7de6846863488f3af13887d1ae946827829b31d7d18ac4d459ec938e052e34382177ec0762e51a35741b2b3ed2feb4fd1a9d87ccd98b6f0e6b86826fe44b856f1a6a2ac5232135f7a56d4759855b02968599e5ffb9a900cd872c91a7d69c5184c43331d38afeb4d35843c27a26620e2733941869177383930a1aa30ba65b626660c771529d7bb74677f35cacffbf05c1fa2cc626e7b6518ba3af07f6b5fc88a851deff0dd2ef6906a65bce50546a6cb069f0c00c9 := certify 0x8241d0dd80ed1e3df7e4381a2e3fa684828c10d86dfe2bd672e8d216e94aaad9168b59e0f189a1370bd53abcc11e51511eb474d956e72f2ae4332ce691d74740ada01a87d46db72f8e3413bee53551abec5b8a6f5a2e60198520a6046ce007c38a21647da538b99d2231ae3ebb4a38f044466d37669830ca7a91ecf8234c76a92326a02dcb2b66cf6db46166d5a774b0c3e0c3ba333a2a381ce57165fa1fd91b3757741f87455c3c928d4d2ca646f165087415c5901ed5781ed53386014f6bf336f0f1f4dbe220f41fbde60ba5da66952311806971dc86611216e846a88de94edf21fd902411438ba5cf00b1743710c82454dcba3a9c1ce2bd47385d50eeeafc862bc632b208f817945f6a67077fa0bbcb10f1b127b81d731262f1311719a6ea121bfddf075785a47130b46829f40e72735c0348a09243ed59ba103c06428a180fafe7062040307a02d4825eb52f2f25b45a1e44938ec8d4880d40333acc1044c29c619f223bb6100158e48069af289ab25fb0b48719aa4a678ed7e1 0x7a192bbf7294de0de4faeebb74c69ddf5d98378e38be5ba9af7c161ec3fc6483b50e3126f1642611a05cbadaf7717f78a8d7b4357b44ef5a421df3e2daf6d2603f4dc0d6ab8cdb983524b41f6764ef2042401907e15d8e7e188e5f2c14528ed8add69928b34f5156a3505fe036870040773e1708f00ce5d3c3906272eab98253ea4d6675fadb75a8ef6d7071dfd0724d75c1147aece390ff4c54346461a3cdaf59ee16e8d9deb46ea2f31c00cbb671a2cb033f338a245afe8252d65dddf47d297f60844eec5dabbda7982c7bf55dec5fd883a0e44129b02548e631c1bd42f5e2be72d23eb66b37bd7ddd539bc3423b37197ede33439a5766c590e82a47f6b00370d849cec5d0335837506052da1f50890114d54d263fc045ad798500cdf8740c02b5e23374fca12f1fb1ed9b03965c1e558e4ffd7b26e1f8a4df3beaa0021981d6d70dabf23b7f20f35d4b2c05a5b47a5eab5a469c44d5b825de37aac64d36a32d3f8d459bd7a02dab0621b7ceaf10744ef16ec3983182bc954c446e h0 (by decide +kernel)
  have h2 : Nat.Prime 0x23ae1c9c15b3730606ab57f7440737bc3ea9125a6b4e4fb88e29842b5cdee1c68494c3ab87f832a57805ba106f64a7612c42d73a8d7a761fa90651db20844a8f57e33688acf5a8e7d1bcfb1538d7128f78421d70794a9d37354898dcef345b08b3837fc5e40a3337b4a6f5f51c3d2f603c49b89dc2b7294290f40922740da871ade7ce066497d2e503f3472e5366dbb58c31c6c1677ce65f62517fdd9a068d50fafa77228786c3a3dbaa3df79e70205c58ff06816b8c88e14a2a93108f87e238551b71b6f661f88603116f38567165f38e8c3ae828ff97011d93c41ebf84c4cc70253acafb8b2ccedc62ccd24ef22c0c4ae108c69c3f4f6f41884cfd5cb44278005d66cf7bcb4f804f9bb2fde2026b3f2dcec585f4d4a4768aae3f1eb1e9fb59e2d5ced4bd98d4acec399933539084df96682205986ac03f4c512a617bcb48332650030daa2e03669200b147cb842e1a67d1d83579cf9eb4189d2d85987d7967b7df204b94eccb2febc5e16c0b7f12c66a68d966d751fcbd0860194978c84fbcd1d := certify 0x20f9cf4ac44645989c9e69fd5723630e0831117c5b9f20914df4e03a81d1ade8a33d42facc9d67c8c0024ac795bee20c5844e08ab94e42ecba3f85c4893ab9dc21b3d2a0e8a3128d24780da89db4b431c1202db582bfeb5854c119e0f24a24e990e080679c1f026af87cf72c408e0ce1803136817092fccfcdd31e08bfcbf8dbf7003c2b46cc64f06b184e4dc2462d6591d57ce146e1028592fe6dcedc416f8f248ad96e20ae2162beb847f653b617556e92f4fc4527686d0246eac85d3f70dbb4eb0ae411a76fda576e8fde516f17a59fedd842f162e745d3ff2d37aa7d433dcc19dacc7e96d1a9eae88ee64b247b9cd2d65327a85fc143bb5deafc3a4794e795a56e4ee0e31df817010a312d0f7063ae8cf11d5396f80fd3a0d63c5dc35b81c6d9ebeb18c83f9dfabfcafcb456be906222bbfa91cc60360e01c8ae7d8f69a449ddd7ed96cd903711bb818d9ff8ccdf042c42bfc09ff88ef83b91a9be7ec209e960b61cacb3e09b95c79d203057609667cb73745e0b9829ebadfcbf725bb940959 0x1135c42bb041f21e19dea50bb09b54cc55cf1cd0ff3ad0b80f762e54036edfa194f352eda6148ff36a0d2040cfaf0a3f8e5f4372c417a3d8b5c178c4267e9fdd4bc530b6561f104cb7729b8fa97100d728e05c1e1356b1927b09d64c0fcacda768efc38eddb80b4b91d6f26f8edaf05b50ffc86667992327d24d4865356371e8c66bbccb77d18ded5e003188489f5ba5ede05293e47892947431f1d554ec76cd66608de49e5c0f936374a5cd63c8756e6304de3529b5741ea2a9a3dc9c3cd683844d3da100e6614b5e49df918337cac8981aede2b102808ba45240592266200446a6abd9c554e20db3b622e9dcae54082dc5e337ade8e1555cac2a5d096c5080b8ff8d529757466ddf6dd27c4f6cb2261f7812cc18bfa288290cda97e70e588934816ca2ae3953f7f265241b325488d664826bc3e36c8a11c60d47501a6c923ac98f158e85763a77e1f07226e683e1e2e672227eb36896b5070f000f3a2ba369dde2465f153bc9e4f58ae1ff09034a0410b4d8e0c512fea1f22ba5e12e7bb6a5c16 h1 (by decide +kernel)
  have h3 : Nat.Prime 0x130fede7c6ff9cd3d2291ec671b65fa7c5a3bbfe8ddd51983ee78ccafd4e1da0844def02baf44014c6b2b352ef420c3a0165c3b71c93ae8253348235ad7fb995e9e1a93489c4307190215cb71a9cda214d62c72d375efe6904a11f053952910fbaeff964b9efe0a1c5ff396d871ce9356216d638eecda86cec503b410015e3a54a16a17c8e79d5ca0a59184a3f922ba5f36a182d291773374f90d5692e4e72aef2159e2fe624981e813a253657352a9eca6e9b90935b8648286138a455139532fd3099deacf60f41b60161008972a6337d11d91c8f4b601d6ee2bba334dbe00d4f2adbe21afd50afd83faa7f3cc58e4b3b32313ee8d80225a707067a26ba2e099c426729674b8d2bdec5d5038e97c7f757e80652c8ba902f969ffb37b55fdca39f56d6408ceafd8750a761822821387f5e073d18c27c17f1301223f2cd0abb38a7c660aa7d493080cd204d7dbe5092059f61323f802e44dda67f5ede2229c328e2e3acd74f815c75dbbc8b304fd02132566329c9ddddc2f365d42205efed7c7260c1af2b294b477 := certify 0x26dbc61014fecbc34364899884b77ecca25e086241f9f9fd518f1dd650eaeb6d67a18d0cdc7e6fe69d71ffa6c97b28367e3f770b995fa347a9d47dfd810008d7a6080f8786e0f7d094990ddc4cb2933f34245c48cc9bf45a0d08eafcaa90e3cde27ae0c9e3171fee5d23c1b5dfe779b9b61faf26f9a5babf5941fb76609b942be76ca4893623413d42c63e16701514d2d8d158b08ad36f8f630cb3241f97add1afb23a3555ed5a19d1637d789c563b9e69d1c7825d608bef821168ebe1d34d2a9b29a1bb93920eb48807579392c3f95ca4e5a89e07cfd77c647ad9926a6baf02e48926a259bb92c710972657bb4c16b3900ebd0f67aaddfb83f730f2880c4cfae63d1ac2be7c12769c6d93fa92307356ab626417eb1ef3dbc4e6a08f20a0fcca107a639ffcdcbdc1995420c876bbe3d42783d093f4dbf49c6491ce523555de8adee43bb0e1e1cb499f458e346c841121982750e3e97a57a8abe0d85de230f9ca02c336c454cd6ebdcb9632dad6afaccb404ebe2b3fbb2ccbb12a163fe70ec8791dff4faeaf8ea7 0x219aeed6f88223306e959f7318e21aed9a7dadd7db426db28d9e9264bac7251ffc0fe785c0beeb6f0bee2ec190fd802190c0fa11029b92429731df6626a188aebe310f7472a9c2a0e3e56858ba83ced8053fbe9ee95e902d242cafd682930d2b2207b1f4e9795b4e1bf3ac2a4972905b81f111b196be0e793f713fa71dcb7de174adbacc99682a8f18f36ea58e7bd6f538c32713c4b9ccf8d8eb52d16a95cd2772d74ade5d006e2cf0a9103db3e7f5ceb0ce0b2e3dbcd8c69eaa8367cf84440dd98589181b43f14e9e643b1fa0d2a61438fc337afb3238b4e12c823ccad74ca382474a85320f9ac82ccf8d8f4092624a60b37aedc77ead4dedf7731db49d1320273d4341a3f847ccaeaa4eda31d65fefa0a524bd517043e83823be6489029db652248553881804a8c574d406c8b3e34d63a4332e64aeb6c00f4557ed4eff1f985a19d71b344f3084c8d81e5958e362d3647fe1ee15a766fac05033c268a7192bca397110f21d02180d86b6fead0b0024e3bfb232c21b151daac3d22a92260c335ce40410ff91b6 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x11e1ce9502ae112a730be13a513856da2ae00e231591bd3ce14b050102e9357ff80f074705471910bac4866a17fb6c91f27a11c1124bc585f865cf1e5320edc12316c49287b5acf9cf3a049f71d479e08b13c0998d7e5d170d0dc421e7a7396e2523d0beee9070a0852865cde7f356fd9fefd38c9c07a10619098179d2602af0d6e7fe8c30d3df507e1724dd95b523d472b65d87903cf0d9915750dab8286f7db642b00b8f8a461c74351426dc3f1ff3e5a3e6f58f14f4dcf3bece51f101a71c21c2d0495f715898ca27eaa5d5f01a43a5779646488851ad1c21994f041556f8c2fbe7b86153aa16a81af6c5e769d64981b2704b9498c5b1c7a5787e017d284ad00e37ef994404052d3e44b5bcdb88e915e3fc0c46ab28cb40bf4dce904e1799ee2f2468fe0c8ba6e65e2e3cc3ed6667b6f173f218a9700c3d5bc51a2f7113f765e0519c6a837dc8c79bde0e9f3f5bab22c3de77667f004c6901f8e4dd158096b7ef62035b8169eb2d34ba1207e5cb62e4fe19842912d081734c7fbd54745b7109e606480d9186e4fe5ec731 := certify 0x9ad5ba128c63e92c5aa6d16f8183dd66586a9fa701d160ea7db7a3010302ab068c351573062872c50ded61bc327509a07b743fe59198fb2fc0c6974c6251700cabe25550e1e66c0e61e17649968c9257f0b0384904e1386d6d269801c10d7663d95ae074d85f7236c50cb0781685ababe447057857ec96daa7f80a53b0cda0049badabc5a2a83a79d05161a27574450f5918a222ee7c7b815f0eedc9544161b82e8ac1eabf76b76747f344f06344a204c4786514f93d5f2a76bf86351cf3abf727b6dab481d9c4f4ef2118f61cda118a6e0f4e3f0edb92443b1642a3dc9345197737ea2698f588f2aadc4024624796ed78a4c12c701575ed27d371242ad87cc4f876d68e114ddab35d1f326ffe34b8ccf5cbdd48c86447f748da4270b26b1a28dc0b630e62b7baeab2ab60f7be16327464b6b4c6401f6ea511cfcfa7fbd94cb4c07f5aec6a694ac6ee16edbf9ff4e9a4d5cf1ebf7d79715f09dd6015671ca5dc76740f95cf4981921d55e4ef93ee5ceb76e20f05a1d9718dba92df5c75f4c358ca688f9c0b4e4be6ef390ea 0xcd61de78ef790e650ac53b930a6078668c407dc69920f0461be5dc9c819aac15ff25a8d286b8afed9edf34143b1d04570b14cbdd939e7fbfbad2890f9fdbc55692275a830c4998218cfd6698c3b5ed6d6defa5974bebdf669a9bcb1aeb62ca746adbc15579ff6bb4a9f7fbf3d8932317f417217ae993589210c7e4f710861e77b09c61dace4212e5fd9121e2be04e442c03923a0d96bf458ef21e61ed9ed5c43dfd8ec129e8d22479ec92ff5139f019f94b7e8270f51ea8302f5c199168484b068de51ff6fedece320c3290cdcf089559b4d96334f708b90a2c2ce0a0b13207aa081172d12cd53b8cf48fab388d822ae510950c4209c8ada5dfc15301017a2b0a87d573d2f9d4b8f13944268c74e45257429375a6d18458c6c6351567f9be040f56c4bc7e240532eaa90388fe84dc6d9083217bb295e90982232de04d285b79bd7bd40bb3323da79c56bf2621da3a591c6d066910ce92232d708ae04993f140ad04d615f035b3ff679e34d69cee3ca721184848ff2415b68b55f81e22b2aae8e1c293b667d7a606a7ae6259 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x291ce3e425cbd04aa4a61a67738a59d816789db5adf1e0944a8cf20bb83be99ce881f89232f27b40ef67d7b5076629006ca3525e10ad1bc35a390d4639350c3ac1e8fb522ffdaf7e4d25c4bf4f219eb369de023842ec1be51066c017e7de56d30838d7f0dcc92eb6b04409eefca3764ea3a6a7a4022dfed85e97bbad4b8f3262c4766c92eb3dbac00a1cdcbdb81f007df3ea6ef0fe24b99944ea9fce53bbc47c5685c29a8cd0531f70c5158e4401ac29e7863e4f0dd189539740756f2acbe5dee6cf6b8efcbc56da4c3477688edbad66d670cbfa91deddaafee4e2aae022cb9d69e7590889901735f7bc82ad28be80b07027d084d5212e1a3e920e59673d00558e468078afa8f26701645a09def7a3b93425dfb84393dcd9b8ce39fa03dc65cdb86883e55b05adea3f5a8dd9f28fc7908b2c115ab357354c4514cff4c3f9bad51d9e1dce8b48e31df40250d3567be6bfff658ece45013bca21a6764ee8f6e076c10f9576ba05189bbbd09c26b24b62fd4755608a6b26bf05c4011464120ff31ddad08f37251fcc34bb088f163326fd := certify 0x25684965d4ee749bfe58416eb2c20695bf8b1db2428dc64a0803d582f681644f10653799d67fbb012ea7f879877df79fc5b03ee8947bf3043021f711d63657b2ecc19ed2ecef70f05d2abe84db5cd8a79fc5742bab7fdc0221331af595d33bdc47316314f4c47e0b3fd6ab554028036a8bfc54f3923dc0a7467c6a8c817608adabbf67c3a76f8cbf94be9ffb76a7d9d6d9dc2c2edf08238be5855321947d1e9067056f723d2a725410f08c4a1453ecc3250c0675d6eb18ab1721e88e088e84ce6c954f5d2f77b68a54c43b02c3ed6b72e099e4c1a5b30b2fcae8fce034e8d8257af766a1fc53e203f7b278860419e32ff721a0a0e9ab57344a5282632cc86320ef43df4417962373e2b8786ca0bcdaec1cc2aaa8761b31a23221a80a672e684dffeca7ea548ddbed737244c1681ae2f313379a72e285eb40093373a3eaf29eb34f4346dc8ebca828865080bc992e1b3c6882759136675489a5d089dee11f74166580472855fa1bed6c4a6bdf691f3a1745c412df094634562c327b9671dee07dc1a66f69e8d392713d241da132beea 0x250001ab716bc99824850e51778b8d9bd5af746c9c10474d40e88b7dbd86a61951ba42b31637798744cb94b403b6311c4a10d1907e62a031930c9d23225946137286ca2ce602d317bd9d30167998f57fb55da701f35254194233a63e789f7c504a9e30dab5a81fde1219fa164293a259768ab7c64267ced7d605571a88acfd50933c68e139248417e3af646fae42e651fee5da0d5ab10643ce1f26d33c97cbe69a868d2f54f083812689f043456eb2a8f1307bac6ac244eb93a994ebccc3b6de8ad3e126ba902ec80856c03bfc28d091663e83758822f6b41b7a290997275a4df05eda2c8ab0b6f5e5e0b04ac0fded9c87f3b1786c5175adbb1c7c98d7e313bdfc8ebb7659dfb475df47c9b7f9e3d08a3cd970c16385925ea5fdbbe10738349aaad497040d08531d6fc638363c21fa7148760bbf019a1b176dfc90ce3c5642ba9d3baa03d6c523865c84fca95da72cb1e6bdf21fcc25195708e44693f2d6fa690b2d42c17d6c8bbf6240c9b66f5a3dd4d3591314aa92c4905803d2ab23709c74aefa81cebedb6f5b4a0afbe97ea717 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x2c3d253c03a7827e0190f793673453d2e396037b794eafaeb1040f871a5affcd25b3b26f98b0291e0c5bd5fcbc192e8883e5f16655a3b54ac1ba39c79b1893cbcd9d69461cc1d27140956ee7f6eee61b801fb295780abdb80819001cf9309f9f0dede2641e22beb2f645064c577b0812785a188d1b946c23e430f72365b8f2b084f489ae4afea94e1a21b48a68f9e3f08791372673079671eb4712baecdba059e6bde8397b1b3e2169c121c4d82f68b80b2fd455e29782eba1558d1d01a5ecb64c8e1af598f5ccd8d7ce4934c9267efa64c697a229461c6224d4c1b518a6e5fbeb4a1137cb87495966a136f7a8884be375e5acb14936428c5d665a612638b51284dba5cd275bf456d041dfb8a3a60c3514e5bd2a0631003ef8db7604ed772438350801176adc8cefac3202d51814dd64c488cf400194e637fb62aa4d21b3301d4f10dfdf482bdaa29b1f1ab6a898174a3d33b70980f47848c25775536e8c609155fb5fd3c23eb69e913a70bbb56709bcc6510668901275413bc0b8d8258d507561a66ea5421287d0b9b9ff4230c8ce4a2b := certify 0x1826f72cf96255895437157ad9ec30d83e101c4fae405d7515806927878d771d17e0c3dd0eac10fc50695583ed6cea519d1e78fa539e893ef96959a305bcf6ebfdf732b0e621b88d0cbe20422dbc804b9002a5ae44000f2209adfeaeff9a06fda580ee5a271c1791d6ceee453ad04125a072503989b78d014880375ea3512bf67efa8d8eb2a17f669e0020fcfaebdcf61baa452f567f2183a859a0be643af61553f89ba8b45953caeb21f60f337b12e7a5378bec9ebfd15ef71c885fb61662d60b58c1609cf83af3f643f698b7ec95b1376a5e4fb76d8fb99667a4064d6d24b3780a0888327282e6f3608da761a7a9fb9b5c2ffc3fc45be2312b64e2445bb01eb8a868799793441a7fc0bf8c0102f9c8e6a2862f0539169f66ec1b0d3220ab81068e29ed84bf5d9637bf06215aa791b5c4929ceb0f4cc8964b6fddc1a07b306eaed82a1c61a73e0c43125a7e0638d23675188e172e51d6a067bebf7880187299d2fec267d021f09afe18058c5d1007adea30def9eaf9b633fa826595692f12897fe4ac4e1c4d9ae0d53bcc591ac245962e 0x1a807d46663988f9213a7d3e090fcc5ea64ae90eecb9a33a8a9b0e5af8c358b3847f96e94b12dbfaa15bda3276943de0a02d5a4c205565f89a1a40dfc6c36dde5c9dab0308a4c45676b1b8c020142aa69a8620244ad477920c30e22d3d803c00aebeb2c1abe522d8314d20b5b3e8d9497ec5c75a94d9af658c6863ab5f91f04ff8736ca59fc9df7946040534854068dbfb796195c5d3dca3e95368f9d888f59972a7603c6ec2fd35fe2ab0e7f974095881c8d8c1aeedda793a7ee8e85b950f1caf6c5901caebb9635ec8673514e0d4ef8f92b75746526304550ebf85ec4744a014fd786fa1396b2c348cf1808853d98eeaaf282a628ec94f2cb4cffe329aedb8bcce718af54c1aa36b70c0568e75896d6845d566d143a66b958550eed69995381bc8a02dcf7e9799283c0e654acbb508bd1dfd11324b7a5d5cb1b13882a307e7f5f3080228c010f816e85c59cf4a7294ed090334660fc26690b83587e6c5986eb17b68e6be6040ce23dccccf971d007a969af9c754e84109a60277dd5c395295e483a1555b211680d033f40bfccf13df10 h5 (by decide +kernel)
  exact certify 0x7ce99072d36a1aa412dbf484487c5b2eb87df7b3f1f3999256ed2c1a49a9dd3abe62aa50ed0ea17508dd2e7a6a98f8e119e602797d7be2e7b4e4cde3fba6070efe2d320a1a696744d4df116fff930507409638e77a560011b1c298e042f47d4d028661c5fedde602c4b61ae067b81cfbd4fd92cb5069ec0068a3668b10f10eef3214d066b002df50b1f839b77c3307abfaf0d3fee3e51958aca2cf11f37b87df8e7f123625e52a0e3151b47c4612909574179a86d597f5d9c2f6ce4d91f7439b7430f73b1440c58dca88bb54274429717fac819693e3c5fb26fc2c0f5104d043a343c12e784a2806b6217feca1722c0e316b381f06b8c9be72902a8575b966ee25cf49cc31bdce924ca31826165a56a6888c4ef8b705898329e93218cb9c8fe4bc4cf3c96362121a12f740e39dfb607ece77df3f9654381cc8bcb81c50feeae44f1f32affa36c8c275ed8886cc4a314cf856bcf1fe85538c89f86a9f3d531380ddd5dcfdc38b618725903957826e33c7d833140b06a21f8fea61de406659fa9cadad8588420c1fd13253793d80ce55f409163a9ea2 0x399d441f9774b9645573d76d526c5dd0c109710fd327af5136267c2aa023bf0174f7429b4d4817ff515437c5458138826dc3870f6daae88f20e0d27951afd126f9062158ff860596505810d53a64e94c97f3f2ed3b9e868fff339c239befcd6281a0a04908b668dff96ec2d4046794390d373b3117e019ec401af6a7a320e5f8fa32e1fbc1e92d6c6c25c6380efa2641725552c88b6fc08fd08befad9d7a8040ed7e0a89a1a19f4b997a2257ff3396583f872881cf98ffa65a37ae772f9b1356de511ce7d58733fb74210bf9a1d5b40f6d1ab3aabb1c9de51aa31f19f1ceec3a5a96ae37f6646048dca91afb06e38ac132bd69c918be30cafa6f65ba45df847028ff54339a7e0f076f6ae3345971f65f90acce4c37b89b60ceae4616e23ee342cdc5c45107961b91e0ac0546dc8e0ffe1bd5770ab9ed13b4ceb5a7daffc8bae3148716e481b02770a5591ad29e30a8c9177f055490b91a4e737c807b6cfce21515b9d66c87c993abd3bd721b66dde6d5c87590e533d6bb8655aae0a9bbfe066416153394c3bbec900027ddfd79b1d003437ac0a3d4c h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime15 : Nat.Prime 0x114354b1887de45bf701aaf02153b6f1df2d02a2935c52fd3c92491410fa68dc54c9a858bd6da132029b935d32c61df9d4d69bbbe8cb8c0d56b0e4717b854be4ba8503861de7f0c3ddd161cfde53ef54e9e3b67639efd11b4a491e1fdad74623fce4a95ae8e0cc1153f10aa738de3f9d99ea13fabe05fa4fd2a0ef0a0b0c2cd2cd2f2500b0af8fe005cdbee26e512dad6380fc122b9dcd34da7c64ef83bf14cb804344b5e0f2441da0bf2de8d9d8e866243ee222ddbe77dba6ddfd377aa6161baac46099362368669ce34533161427e4a3af14c1edff0d8e818a81f0beec33a33a953e0f4fbf99a7f7a0f07c2e0f59d0f8f5a63d826cc97461bdba451b08b49adecd7c0cc771b0388b726475125bf5865dea916d9207d6782a4c9b3ceea7258b9598a20a97f34be97930153d3894ce14cb1aca454bfd5c9675f6270817cf85fc7ded1e310e9a35d85bfeee2f1a21b1ca18f0330824ccfbc26bc5f73eaf66116d02cc472d1db615f999f77d88cee3cb83ee7c4f5f11792cbbcdf48c8f04fe382326e878e4eed23582296a644760d222f1d3dafe79fa3ed313c75f4af5fb308f49459d43c7fd322fc7b84fa74907a2504091 := by
  have h0 : Nat.Prime 0x815f17328222a1d7cc74806cb658ad3387c3eedc6d354953dd73f2438d60ff02bd4c6309c404bd6f169c1cce0ec0726a20ff0d18ceaaed7c19600ac914d9760c9371f3592593c8cba32fa0cebbbf92a229b38953066c356f76f178f854133c2024cfd2442af0bce41d22fdf83a7283af962025b15be029c7815b9258b16bb01421b64c65e88d89975c1ef42423d04f385d0fb94d88fe31e0f231c5c881d8d22bf0ecf84f06c88c9121c5021931d232269f326f8372ac63f681feae2222a8f8b85fd2eafa08e93bef05618e93bfb37d40fb658d51d3d3e913f69700f8b88278a9050509e000e2bd8d0518729df4ef9f15da32c07027b331d3f39fef20e95fdf63ec0a6d03210b095acac7be3bd34291b386c923ad50c51bfb366acc7423bb6f6d6f8adbb3034dd6dd3cbedfd811f5bd831e78963e718667c6e023df07daa87cfee9ef66c71cf6244d45af94597a4886a4cacc7929ef23fbc02f6e5dd0dc1d93086d5ac809ab156cb2074e08345bbd54d29e7be90f73a3c8cb1bd295a28b6c92812fdffb4c9e67a2a4de160005b04fbcb20d56e38284298ff2b := certify 0x75a3b2b39b20102c130443b3755d3f110a03ae2fcd25ff3761f5b070de14b214d7cd743e56af463d44633d5d227c670bad4f6d55abf8513d5deb7589599412df692fc0832e87becdd4b71d93f1eaa1aca735ce6fbab01acc930f9f504dda03178dd99558cab7f64c94460c5a9738036e90ff9e046abb9b764fcde7f4d62fe39e03396a3365ca5811b7bbcca41ce30df6e76bac7e708ac57aa1a14b5ea589ebdddc30f03d1578903614dce7db2194a786dd5a843bd38e0496d15d073dc8e59eecd17894056b91f317b76793f40a1d451cd293325890bfc817b4e6f2e7968b4677ed5ac5b06820c0bb09a59ebd3a42d39fb66cdbd7b42ad0354aa5ff4c5959cf740f7880806083da10bd81330ea633454dfb10ca6d20c46112ae8aeb3d6ebd50025a33e30d906d946a1a12d356269647dbbd77e9076d52a3a7d709d255fd81021b52c4ce6013b63b19736b73724c808a7dcb2b6934b38219d775587b706dc78886cabbdea3eca9ea6dce6e0235766ecec8ccb3c7e7a1c88ca3f157d5420f271265573c151cae2e3e9e99c3fb920c0a389ea86882ef373d40785 0x5bddaa8a81e3ad762f407ef55e015750fd40b7a864526c0fe5226758b5a36036aa600a3c7dfdb788af8c5e59559e607f9750384556339c5eb6c2646f8e0dcb44d6eae072872466de49f022f36e1871bb19279fd2a2d52f2d835db19f4b913e2cd99ad4c7098ff67d577b6f3bea8d4c82bd2c083fa7cb988f849c0daa92c321918299ae92c2d70981a94e7bf4c27511f74b6ce8e57e156b7a144d53ee3552babf9227a4633745ecaa3e900a3287e9cdb10754015b1ae4cb4ba85c0a2f1906d3704415403c83397f1431967d15c12f2d07f042a5019e54d35311054ddba96ee2c64f62630109016159c31598348ff816bca659bc67a3ade97645eec816601cf6e5b4d7934ebee4d0c8044cdbda6d0a4cfdf22ce9d87aaa93ce907133734c7e649148fec0df33031e7cd7fc35bc3be059d2cb6bbb5eebc7d0fce637a3b785da48cdf4bdd819dd5a31c4d89cd5c4589fcebf6d794be0ecf4221cc022943a6c344dc116c378d1e5f99442de3ed3fdee8eeec8c1a2cf4fdaba68f921e2c13d97f491f4ba1a3f2fe7dee8fa7d86d46a28b500a293806a569e4dd5a02 qPrime14 (by decide +kernel)
  have h1 : Nat.Prime 0x14dc9839960f40bf7db4bd951421f1f851500f0a77befe1d4a06cc4e9e71097c0110d7b6818ee1df3dd6a00b3e155f2a2f0994fcbbb9cf974dfe697012cfe4b62aa3adb937a56d8ef88d0450460c42ae7fe3231f82b1e16522e39681ccb0c1d0d8620cc43e000face12d1a49f612c20b1edff4cbb6aa52d34e57359ba068096c50e7467e81cb4dc0a97d9fbf51380c98c8d699c5561b1932ffd9f8045d445772d9cfca1c86adde23dbe68917db2b9c64a40984993da53972e9a2296800f9f380168ae419f7f3ed702442fd46e6e0aa0d1e4fe162296e323c31a793d5d50bb63262bdcb54778a4ab1488f67beac63b1332ad46dfaaf41a9819938fc758973fc1787b3fef0ebc274b9f8a6e713b8f551de0a40b73b4d1a68f973d70a812c6e5291915c230858f4afd61fb0efcb1c4cde9aba979bffb9a88b384421c109455b726739026259f695f2ab8eadd3683a1e8360db7a313ebf389df8c2a3e216389e3ec2dcab184cffe2f545860ab479a4ccea795c09194d7da085f1aa9867df70893186975006721575c57cd71b5669ad273e6bdf3e70590553ba0f91b6c1007f4f6e4fcd := certify 0x9b4900505cd2b75472a144f87cff0586331a47752f064fcd8a064274df6db538068596f91ef717980acd04f6adba2d723e014584894b37f34d728453ff0cac60162fcad08ee81461ee2e6b4cbc7a46f06822c5868864b67e22a7a4b10809bb87c336f63a90cf46a789145520f46324baccdf03a72048b5acedd53fdf8da16e3639fe8cf56df673ded65b350f6817fea810ec19798439a49ab850caa032c9cc85e9cd52c2a576a1f283bd556ca06d30b581a0b7e70af99f5c781cbe40351a0ec198fcdeffcd1b1ffd9fbb35a2033ad0fc2617638cfbc9af351aa580b2b10dfb7db03c647345ab0f6cc3c6ef4c38346e5ffd570a6fb25e2ae7616c4b3ee6c9d74cb38640036607979333af5242fd49cf02b34ae17f07fe408ba9ef9e746ca326ebb71d9f43fe72a1d5808461616322b59836c46ac4792ce614ab7a0be66b9ebf23aa15c9b45aaa7a360b178e830d8c6b4fa733bfcc4e738dad2ce13d61f9f13e29daa05882a65d86f3a641b281b509fc524d1f1058fd81a58e5a955ba748b7f242a9c38d4ca7ea322754460d569a5a32d23ec4a1935f887161ccf604dfc6f1f4dbb 0x5406804563ecd1c419f3dca7d9743bb632a1a092a6d60d602ccf600fde6e37e5e2d97cbcb3af8782b2723cc1b0b4f74bb46cadc15536905d43cc12c405b27a0d034784cf63189f1ddbea05d31933eff0a3b999878ee5fd18b8ceca8c0d3cc7255b33b1814ffa92ae3fcc1687a00fd6a2fd3d5c417f6d0538e8a8c83759da3ae47c7adc3dc354b047ba6af5db5b5a9f142dc52b2e7b01b5beae4365a028c19091418c56fe63cd5b1be5e61252eb899df81c415e05f3d7f34ccd2b59371754119e6476ffcf7fd5f11bdb492fdc36f547a8492901057bc911d12a6598974435209a3919234d925ce98eea32b74de224b5ca6daa98fb378ab7fc9adf32aea1bb12e07d83fd5ec07317c8c5b5755b7b6c3142f8a4376dec4e6ebaf47001b0cbc394a76cfa97733c405f286d48734cafe0f1f603e5e03c69b6a057dbe5ec9696617d29dba4e6c0b613c6c4a7a62f11c72a07e0f6a94826b67b2aa61f3f204f5cff3dc49f12cb3208739d9f8688aa28a6fb48dc8f6191589d0209662b416e354f08880549f74ab32e729ba34fa306eee6a8d9de34ef3c4fb6f8ba1f130bf4adc4e737497 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x2d346bf8999b826dd7cfd76f31d8e6130fa5e6b6183b98b7644146c934fb7e4ccd4d83c561a8814c6e73dd3ed5c0de672b7c3d26bdf8f10b1f52f25599f546db8fb0335651257b602232b1fc30e5084a2e21b8816bb17dd789f8292075775ea6d077c03f2bd45670aff6670cace51cd8eeae3a13ed6c70cb9868267ed6549211182947b5a5a70770abbbc4413d5dd4afe7d545f1741c5c093ad20d64dc4331793295e897996babedd7a62d5b74edfd104817cbe8fcdb6e9d361f705a277f1de84dc78694b3d6e3b373d59bebc802197e3099727a094248ff77ea98262bee09a6ec5c337c25c49552a7fc605e82a1f5a19585b0193d36e8c386666fb45fd42dd3c8c9ab7fc252db9c55c0e785944227881c85ecfd2ec102c98d275f86a08720cce0381d0f21c7e04e73041d57e25a0a2fee6d7337e605446e1a0ff91dcccdbc3105970fbffc581769d8904c6e3f3ffa5e86f1e019ecacb5c90b2a3189d8750745893cfc677d045cba85ec074260cc8b9f0c0476713fa606fb4d818a1571e7709e730e27ea7dfab3583b45cdd805469042fb1bde23c1935b9f82effa795ed9e15305bfa60d2ca5eab := certify 0x11b6e99ff87beb4fcb7f20ab24a0d243541eced69f3bc94c493a030a78dff997754374a649d75e017bda8ecbb18d11c3cf1e80d5cc3dfed017822c212b7669ffdaab57156ba3efc74fe8ca0c3c31999c5648d7230dfcebe184bc903984f6de9b86d3e0c60533993bf4d5165a6e04a638eb9d5530598b940adcbc98f34f3404b2bcba2d463e483677d157849a54422dc68d4f737fc93d7d395446af6f9ddfb5b5a5abe03878e2813868c9324b2a9e3941db0b6d231099b28cc2720e97874d3792dee72e27526400640ba6c4a04714473270262bdffa6e9a46b9ca48cdc352f593593d013f5c9994b4a832d658980f9c6f206feff143ea582f006e4dad9a93438c86e7fadec3e409303d054855925f75ba0a7f24f0c49a983fb09bed99ea76754de8ffa6f246b7fa640419f881d90030f14cf6f438944d010ca0cd0a5ac77fd764f5e450a4557974dad5980fa34b1fd3a5e01775d8b419b50f53e91002ba49933c57ceed8139c82d4e3257e46636c23c295f5642647af26aacd371b67f1b980a49ea723d609c5855161d4bae87b5195c1f93f75d7a4dfc002ac6f555cc1092158e1c0cd6c6705846d 0xde172156c84f9e8e4085f36eacd0996daabb342972f6ed0621051a5a8a9bdd0bd62065aa5cb50df46d88e04d223304fc40cfc99363fb6cebd7e1b7c5ef4992ac557684f69f0101ac7adf859e8e7c9b0049313c078caf6db3b575011e43b9e04f6d8fc486bd31def1233c3e9d67dfc1f309dab703b0f0e46e9d2831294f8b0c6db0e9587a03ebfbd20cb3815db42e763591c4c4f0df1f947f5a1547f3d147501359d6b7ab23732d065084b3b5501e3db996cf2a77617fbec486bc10f338fdb7d00f7a3278c8313a61fb06a68a64781e2a581baa6ea224a79dd46d0bd237c85c958a27cfc9ee19c9e0de5272a2fd64ff04e73cb4664562cfc7da7866e58735708bb6570408e7c866271bb2f16a519a9a51b5b7628fd150c495cc3a48e4dac7d7a236648bfd46e21d8f456f9576b57b18506746aae3876f854049df98ab3e1fe6f6ef06b6a0360c71cdac84a0f6c7a81b6cd0be3c6cd3778ea00f8c13ea849ea4f3f2519cd7d773bb61bd359be66a5e7fa21f3a013ef74d98e57e54de4717080afe9e78c6aebc33140fd6288a7f7e3273619df16262954d646f3dd0b4089a48aa082b47f55ea67ec5 h1 (by decide +kernel)
  have h3 : Nat.Prime 0xa1b3ead1af88d49967e20b4453b13d50e31394be13c2ff12d371b873b1b437143ecc6d82488bc134258219c5caa3000fd0ff54c6dbc1c44da736b7b7d0cff04d59876c439e1931ca2b9493c87beee69d49f0c37d83f95284c81a612d89f0d5e67aeabd02788a788cec904b32c95f3826c619dee45464cda368d75ee3ea3358d7820b79f177e4f18f3b6f93d0d6c1ead4942d5947eb358a014c166dc5701fa3b2e7c1599879dfb56cb44d01738ccf682303c28f7b16aff738012089e79e14a83d8069e01b61268957663474d574ddf2acf35c860d2835f907cf02619595decc1030e183e5f1e89851a50c2af093adbc054b726a130c8eb791f98135cbaa72a54dd2b91d303f74f997446d158f5a9f4dae4ab4d7794107e6dea0f53e084098eacd751f695958465357f180d1983ed62b3d9694eabc6368e3e6e83a1dc295cf72150bef3eaf1286a4974f0f9be7aa801c32978045d47d9acc2e09ba2536d36793f91a021a177ab2252d29b6a67657e06e6b9392bdc25e370fa87dd6bdfabb836d4f8db8a23fda8fc531bef0a12c40fb645396794088eab94be0ffa03419c9c038a4d46d635c5f1fe367309 := certify 0x192ff137635404b7bb274f4b3bf0a6c44700d26d80738c8a58f426ebafeabd9a5a7ae5460e44d961f65f33a03cb2d1f3572991bdee1133a51e8084f9f62c9cdb844a9e3af8a636ba5c275f86263354ebf15ac4709d73bcf5d6188a2ecaa18743696fa81bb459b47bce4ab110c5e8bf7ece58ac6476559301ad68ee3a83578ee651f1b00c52191e6f96afe23b018e51b1d02e75ff8ffac2fb4b0fa1f9fcc1f7d7ca909376268cd948d42244612af346570ad21f3d1e45682c010d26bd7464df8cd20df85c19264ca6415fbac09ec1ebfc7db28bd6b7c818c30c9fef1755ea743325f9debca5e109ea1db43f96af6133d74a0739200537ae191cbab11a417bb1535cc39327e93e78ad380c70d59fe6623bf179bcfc16c7505317523bf6ec2d6d6c92536320f226a0c861d972bbc4f7e6da6f4c8d21d7e076bf55677c70b28e94797ab108c1f4b4db7a3e481e1041aaa8ae5d442c7509e637a7d155f70d5aaa03dea91a425b3092add7e29e8560cd5a57da3d635df7ca8f64d8104ff5a424cba32a379257ef92b05ac1982e25208604fd18dff247a56bf6c0ebf52be2ea63d7e3a8f78c558fb33afc00511 0x2fd4ff25e61ed4fb8e5ad73871cc9cb224b487df40f7185e9a06224d3ec2e6075c4c04fa53de8fc6fa1ccda2d8cfaac768ac41c347ecae1e0129764fdea01d8d6eb9f32e58b203241f852001676412381e742d6c5177601ca4a12ba8bda2f12159e3ee6c31ffcd1b040306695b788c2fccb3f752a61703647deb720e36ddd9589e33529ced616dd3deb358b665f93d10905bc444bf4e3798c5f8e998c38d965d674fe207a36359d281eab448c2fa3d3d1fda2d275b36049c6e3f533e4757e7db986ac9bad08abeb9a95070d9d2ea2fecd41c7021fdac9bdaa5e42004c5cb5eabf9a9053e1c016299796f226a26a6e0721bc5109d69ba803ec89527b9c94d416c04085c878e758d2bf17ecec875ab175ef7c20257c1d89dcd1b79d499696358fbedef6ba0c26cf3faf1ae7e10785e1ca252ab068731ff77e03a1252f8e21b75a6b8b2fa5b2a35bc32de50ade1471069e98055ba3f75fa16e09434eb07d95e11b8dd11c2ae7513256ab60533d9c00ada87c01554d37d299154433c43fb614b6f59c98d78a1d7e7c22e7e76e0834c56e754f79721a1d42a7255e237f84b448e31ad712ce79ef8df68033c5 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x1b1ffe10bdec9b42c281ce3a1d748e9b3a5a9489dc48d823630d10ea0c1f0d1b91e090f252541d9a07b7065b8883c49d5333d1eb2c6059763b37b9f87c117ebf235fb738e9e261a4e1ec60240dcc2e263a498c9cad2d2ccddc1092f1427628b341b2420208ef2938b2916c957d3908836aefe24e65dd2d99c65cdd45da0cee660ceb7d9be59fc0fe55f33582009390f8b229f938902b4dec0b9cd0d87e24de70d163c83fe388fef903c8d5296772b957cc42232b44a54f13a87a46b288d9aecc8aaf4899d34179c2afb1f6797fc2d0688789d7287f58dfe2cb8324fa0b2c5c3a1168437c112f4a89315431d778512d6bca56c5e56b0cee28f9993cfaef70744b74b6f09aa144428f98d0314dcf13ad08f188160756e37f9829a453eccf7e7ac2f2f242cec34a988a8ff0d253b7020300bd6b3c79c9d2aa87c58cbcca9dababac5360426072b9561c3707e055eee361b7236065b6967c99fcb5822e863d8124f0200e5e3b1c60c06fc421b5f74a0163923f1c15a0da9afd558ecf419e9f7a7f773cb402e83d5cfea21e3ebc83a6d53a4e035521e3ee1493e15c95a6bf790756f80a3167eb21d653356ef503535 := certify 0x11ee841c269a19caeecf5af9a617b0b202bd767c3e7b99b94b4b9be38fc0164a4fc79b7ed4db07ab7a969515ff9e9b8729607b9ae05a603815b37437fd489a412a7ef0a435922df447bb2aae4897abf6b760ba943da6e3192cbeb8b94053ccca0605af16275f5307d6756c369c155a01a2b723df96a81585a1efb0e53dad36bc871abaee52047689850f728424eeb4917313000071d064b5be2aa2688ff250518da960b0e737cccecf41e98e6f49658a862a075167c3a6489b5cc54731d38551744103926e7d5836de1dfc368923522e3bcc29e974c350d8de7e75232a5bc2f4da473edee2ce2ecb5e45d3ce479ca33242dc59abd24dd6b32734038e0d65333fa7cdd9d005115cc0a597c3b18436f35257a0263af8b184a8a1f1cecf4df826761eab67bab6574d911fc97aa4fa9abc950831e2bbacf0d9804c7294c318e994d825093c6b4b41f7857ccdf39d083448c51b1d525c759d065778234f9edc9d381e20f5b6a94aedaa39fae73d9bce462a06fe666f7a8287e58c7d15f8218569e6040caa3e33990b3c9c4a81081ca9b102ebefa244fde9864a0cc8b79a86a56d3d713abaf06bb9aab98a9690a8926 0x18ceb58327484962435f59748bcf72dc725d919333147b149cc2a42361470399e3b549dffe2938d153609d7e3f60890f51200abd0e60db7fb67ae5a04707ee21dd4b8856548034093195653080693254add75e22293c4cb5358422f4531bd9657df2bf25ac89b98142143dfbe814aa4dfb6374ffaef69ce5d3d8d058a43958187bd99f575a5bb78bc30cca4cabcccdacc06cfc0f5294410c2b83f96cc58faae9f5c97f4392fabcce0124803a7e3047c6a16ace6edba9bbf030f921907a6c1bd5681b3e6047059c6e9272a5439b0b79e5ff92f275e922a52688070d9aa2de36efef15d095795eb69bc0797a4e588350a385f823be9e9b6154b7478f3c03fca9e9b5a6a52fea9b711ea634d713f5fff05ca0d031193e48331f451d995457a879d85ea52ae9bdc913bc65bccb7c4e3f55722fa206c63e1a5840ca459e1366b51ab1b39c1d18f34f5cba9de4284485d8e0f58f50101a076897917e5354a9da3fc96d699580c15542086d4f87d8daffb5c825ad36449332b5b4179b2186200af09eac8d0540845aebe53d6db9becffa5a7433f4edbd522343682a6aa568992fb4ccb7b2b63791c507a453be995a040 h3 (by decide +kernel)
  have h5 : Nat.Prime 0x8e1695ddb2e0694cb4e1f5466c4b8f0320ac7c1626e994315ddb719a017ea7a96b25574559429f0fda69bc4d7a1a3cec1cd6729ce774b4a05432e92aa1e7a4ef3c4c62c52126d97cb373339cdc468dbe3f534590b725a3b259c2d1b9c924f332ff22c3c4a8cccaedff63c5cb10f3c198672a9474ab9797de84147316e735bccc91ad90f9a1d5d5f4483aff49fd04fe66bd45de7d4b32d72d78d471fe0cc72134f8d7aff6aae49f9e68d30499e2e3f4e0e8f67239a695ef39f988845536dc48a572782f4dc79dfad0d257381a723f7db38dfd0c0f23148d68ff03642640f376f2ee54a073a6e817e7a99075701ec7f94a33ae52d0909ebf7b1255e9d6b81976444c3c5e7d794c06aa653f33a675409f6d96385b0a0c2374fa236723b1aa0d2c668e0515fa6375b35184a8d43cdab3ad3cfb47249e33ab8c2f4fc686096b299d287809bb83b700b27f13a76cd5ebf5691b289a73f5e5cd9bdc5ede44880b42e621c036a4dafca7daed7920b3931fba5e93a44c38befe9bd7537c3b81c75b3cd8c1db2e95c5b2ce45aceb81d0072ceede41cc02de2c853bc91d45bc7a0d3eb7402a1f6237e11ac5745c4fe62e0f90f := certify 0x4be024ce03a53d929bee8628df54c67f6cf93cf4f1fc895a9ddbf78908901a16af45ba8fe1a6ecef397a0a536a6b77ad09a2398a5484b3df33ea8c77e368a33d149a3996983ffd5b18d2fc9ed3e594c27e3c79d1cf9a5c11533ac75f9c7dd61aec999846e3876d4f494dc0221a9c36c767862a8fd25381ddb22f7d49c21338912e52aacae71bd40eead31e8336ad4dfccc638edab23ab9d10d28514e23012132afb6c1db551471901c2e1231008f23009dc4295f4415a62f837990b121b68d8ccf61d9f6a3df078890b1f20b1110a86e9fcb859912fa83fbee4da7fe1c440d862d5f0cc394eda77a88be40c59eb57f854a60901247bd3db5564a7f7f6c404bd7ad16792157285de5844399987f4c29ba8932ccf00513845da90adaa6555decc50db579ef35d3d3e99ff32d266e5ec7d4718c76f37f6ada1510a17ed9224d92ec66f733d12c9562c23e0acd77ead899678a9e9d758561e0358b9035cac07bd6eefcd053d9b7d88cbb2481a120102b453ee80de3af308a0eb655e6b580e2167962c05061c6bcde063f7384befb848a6d39eed8dd583e44e79a58131fe4ebfe5f1134e131012560cd4337d0581cf93 0x77a1d4a08c069d1f345d38126f7424adfd633959cc8641987c64d99ef72b7bf19eb62955e618e6903b7b95d415cfe1ff7eb958cf89ac2b9467b68d0a679bb8c478d3d70c27dd29b190746312245450f77b80a4af44e09d6181f3931632c76764f9cfae0377415f1ca64211e1104e3e628bff755839383e6fa53e5ee6cbbb132f54c642c3bf4b774186ffe5d83fc2add79d388319dfedb1ee3aeee61a7c828b9f97e2db24b9ef2fcb544b632c716174166db90a3f167fb2a3412c34784c48435d82a5651328180134f5b139b4662bc4aad39bfe88c8b614e4d024c7b7d7ebe434b77ae464d750b10f668174727ae4e318099de4efd2e8819512f64ce3ec06c6699eca8dc798efe20d156f84e2b4ea5ab38614e748db27d3d040d966c27c633638329c02f9934a6b6aa3bb05b7afa5172d2d2876cc6278bd41c4999722d7be0b4d0fa917eb8441b2680f5be707b870f8560a566a8985e04d64df84a0ec2b2ea1554fcd70724f51f383d00da08636a564b60aff14ec4c3a6dea69cb87c737248a3327f8d43170088f9373789fd2a2fed8f40424c136130fa587a9ed64ad4e9bc426253fcd59d159ed2a1c0f0906303 h4 (by decide +kernel)
  have h6 : Nat.Prime 0x95dbd20fd2a8af0ee6c650b04637b0d54c75eadf5d0a5a4c10fd71d06d9394d4af01620b242443c2b85b8499b6c7ac41066a2ce17c1d168118cdb1eaf6c24ff45198902be8f6f9618543806f7052697ea6c9d35ea129b2a61aab7931f224f87fc916aa796a07fe07035b3a9c2be1162ebccee8930cf9e22caf4d916227daad1fc1a50ee748af87a7a42e394008db44505b9fb0a8254f9ef1f5701039f17a0505de737b96283d2059128e8eda4d4c6c4535b3ec78cdb2224f252dfb91dfdc549e7ebac1e408889e883dd7fd2be47ef6935fc0e2b7f6ffad7afdadf33340c80339009077f31f480a69133ab0103274b871206306f0a7b2dd736e4a59a91462420aa783b85f978956a95dd7958d4ff5b8053945f5fbadf19f57e0494e185235beb9b39875d3c09914416be9a10b7849cdedee2bb5d391556b91db565f2c299b71b5c272add4885016671a91b3573974079d5208b6416a390bb8892ebdb9c4bdb6e8344d48c8fa7cd01bbcabdd2717f55df00388170b6a2691d2754b7dc97aebfa178bca81ff3b90e235d01d6e5fc1f1a5b12699e76d9749d1f9ffbac2884acbe2c341c5d539b313b379103f76d58ae67 := certify 0xcdd4fd207e6d96b1102d0fda975bbd27e12f9fafbae7dfcbc71304d87f2cf8bbac607ac90ba50d98b46c890f95487da7afde276e84fd8bbfc6aba39b60a5652f5a8753f3cca964b48b92a610748cfb12060f55106ae0b2013f48abbf92d808224681492df4fb85c453a0ae99b94438cf892685fc9891b859ac9c4a250999b33a79e864f9f32a150a2852280168e3bf28a55a8245efd0e08d28c02afb68302cb526d1e69f31165830b4f951fbd2f3c05995e61a3973ac52277ea1d0493bbbe24eacc953f397ff414df22e4b825455e91d21504564369336de59c26265ce5e9042206598a380393aa18db15bb416c9551c54263bf3df40a2d0ee0ab58cd979ecc727f97de2372c42fd9cc8830e19ba83b0b80aac1d3ed19980a3126e6cac6d4bacc1cdfcdf68f8a41e2e8551749b2e0e5b2e8f444b82ecf0ed9e9a052a045873d33d835ecc21538c4706597116c5a279807315b5560e0582e42cc9afbcca58893b83a20fb3da5bf5d88d5cc8902c03d762828e6cda46453cc761ee763d8be88ac168eb2c5a779217992afbb9c7b52af5bfa45ff5470b8d5d46799290fd1ca1a6f85eb7b685a671fd4b7047b34d5e2f 0x62e657d55f741eb64358b76efa54a0b02ae062b8e4999b77c9082a88b0b014177dfb629252e00b960585669db92fe3478c8bd0e4fee985b256f3f416be2908902b2bee67f6ed9a66f6c1df511d8337d37132ccade547d9f37e51f4e1cdb4536806bddef0a473d012167940d0904c6c09e9dc3dedc8ba25b64754c68c5296df5529e10d0c115c853a9e7c1bf541a59753b9602e40e5b6d9a579017a2953ec14b261004d5c3003d91bab1aae0585f099eca76884e0b1305378d54f3c6665e79a9a656e759d2e3e90e4bc73ca592421b258cd2536f7e3e2376e7a258e9f3fb7726995df8d254a0b78b4e985be4bc662b293f74ac124c1b6c70db49ff39cbf9310f70819ce31915f6cdb7887f41e0ee88bfac22087f2217dcc90e0d547fc94c1e9fd92a3a9483103c3409650868171a97eb6080cfbd853e9bc9d9789cc7bbf3512853721b795ee5fe28705e7a443f13ea23e3e9e2f07213f52e9fb99683f648ff492f3bc290300ac341e694c702d7e6b191f31d8dfe29974851173dce03099645395022130d5b8e69f1bfd3694a2f59a12821000bea5e2412eef34d78667035e50e8c7a8807c466f0351631e174c35a09 h5 (by decide +kernel)
  exact certify 0x29eaaeb00681fd8dbcdc7591dcd7adb39a5aa0be41497ec74b036d16cbb53dcc34a79d5ff0fac81d33676497490fc508d0304bdd9d44cbbda3294fff8c2e6142086a5107f22f623d17c52537f95cfbcc7f67219c389b5c1c8d380eede2734a7041199164cfd8ccade2131f55d02467cfd1381e0af6dd48058263b8730ea54eb069fb75ba22c4857a345ef1b37987e98468b54c90634e70ac67117fe040b25551d2b6996221faa86e929fafe37177ec1b6d3cd0e689a0156a8904ba6993ee41aa1a01148d3535b7a60fa0f8fbc3ab6cfd1dfdef06a0174e145fc70eb647f9c5702e4dc3d227b53df3628fe79e38680c3aec321a8be3d99124b372df40c669f9207d1f9314826d3f910b02438c934b685ab84277060e9cf987c3de1527be37541a6ac26573b91a97edcc6df98924002283f6b998da6fd59c638988f3b240a40e4932ccccf341b3f07e7ab6cfafa30fbd3704b7a96a07c22ae630dbf72c599352ca949b0c39772f1ddb337e9258404ebf7e4ef2106e8cfa1a581b04671072c980bea907b3dfb9df3597b7ede0ddf9d6f050955254aad0e235cdd554396e2fffe27ebff164c7198cb89910e0d072f676aec71 0x4bbfbd99bcd050d7d92e61594c0ab483c5e6775082c76a080fa2eb134e6a6b36c62f2f1311ab56fb36fd815f58061e22abf2b90fda7db53f328846b542b9dc3c2ee2e61b5d1a3553b1c623905f01ebfa38fc5989fbdf81dadcd6000b2e73e9cc93e5abe69607b2cd0007400773d5eeef2219e14f5164ed0e3c1c85759af761fddabce60de97654a017d5654e4a31c67addb902e78e74c43cea6276e138c41afc941662f00270656082dd10ced8005a24e47174d275fc18efe4f34715dee426a1c6d87a88e9cda14d3dd76bdc27bf0838cf730a20b287c65aae051ba7c1f1afcfcfe519883be63677182d818c42fa72f26da1f41b8b7a52ac74d13bc11aa56747bb401661c5614593841819d2555f2895b1c3fe410a7a992cfc38e40d71d7e8239aa699c9c2237f61b0a734ad68d8604dad18e7a1ba341b592af188412102364deac932f642e36fa4de8a836e58a06f52e3d466190159f42a374c9494a8c0a8c3a0b82abd4ec9467438a7acd717ab23503d9d0691dfd0747345f28dc2b470572d4fc7e74a9baa520a95de41b14da47f8c2faa8e9fd4219868721a07fd2418fbf7f4b3fbda9fbc8f0757ae3a778f415802c h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime16 : Nat.Prime 0x7b2873e2b246226eac28a0441b39d5cda5cde1b345533ade8884d6df13ab18974545202449d7f377f1fc1a747c426c669036ed51f61700472ffeafe26ec52089dc333e29987a90cac8b2d77d5dc9d234871881f7ff8baec2e265364cc06733c981380a8c9692201b5deb6422ef8f77e318d4496c1c7eb500e86065455ab0b851ca60618cf802439070beea957e34f9de205ebf78bed0393a57362322f5003f1eea7876c052464d9e2afb9151d48390a90698670f43f6dc5352eaa01a924f7e81c1af9877fbfd29cc5e4cddbb70c8a6cdcd4d5155efb83fb1013c245dbc481704e0492cd5a68ece1d2e4ac9cb8044c903dbfaf29bb2fc707a17f0f709f32f63fd0bbd863997d5985d08149fe249a06baa3dc235e144763e5d239a4dc2ad37bfe6914bfd4edcf3eb6d0d2bc2dbc243903ebb7276e2e90e981b507cc8c7081d615ac800f87e561879dc1c268695ad0843046d6a0045557fe5be6c99afcdeb3e443b1d24c62e04ec3592e35d68ffdd0e3fb35ca14f1f46c998073eb67d8ac20db8d25bedf23abef03cc0f2b2fc38c0931fada3c0b5a8bfa9d36c8fd93f39e96d51be7bf574597d94eefc9a220935f19925c265cc1c3b5fc1d88cb55eb8a81a5cf7fa56b5f61f1193fd0a20e2f43bf63bedc005 := by
  have h0 : Nat.Prime 0x32f9e3b1a417f20a9d5e7127bb1fc6835222552f7017e37a738ee1e799e6b1700738e293765ffd99e107c608c48766b32f41ab5875fa5402728663ae8418fef018a014228e60efb58e5e1e4ac6e47a5e61f5339df4b1ead830208fc16839b07120638fb10a7abc47d2c2cf9111b3328e9b7c07d32831ac22908bafcab5681053c1cfd8ef6e4dcfc37ae862b508b2d87a1e4803083716697bd9c493aa593bd47f06a72afa7dc0d721f6a7f6747e88a88c6f30bffbdc1795d32c731b7eb3901400c5ffd13768d395cdb8159668794ab058915d9fb2f17c20122b12463936d8cc56ae0ac8652b66685cd7701664e65596d998a307de4a5366be3afddcba83a9d1a6854817c6120f04b6b037723e06127a2080db21442bdeac0934d333ed0e4bda7b31bdee8009fcaa9b8a024755e55fc466e7bcbf3b530e85d422e3a5a046e4b02f6aa4da33b17588a03a8b9b6556d41c088d6ab0a8dd1919f2d2189de21145a4095793a0309a0547fd5f076b6c9c95298f957a2894e857e5ff34ba5a6652ff37c4fcd3ce3ddf28e6c2223dd21bafcf2d45489505116f4615258f9a5c3c24a73c81ba3c7dfb52636e0bb19179bfea228bff2aa5fd434f := certify 0x1d4ef90308678a30b4145701757ac3eaba1292502012bfbd1b3dc5588677e8d774611166827affcb4557d557cdf2c8325a0d4e7db4611c1b8bdb189be86f2263648aaf9e0e71b97cc6ddaa6fd4ec6a1fd1e6d5b3317585e26ddb1dde5fcf8fe98ff3c02206c5ca71f54dafadffe6a17aa4c8feb598b5be374cf72d8b5a6c30c9c659d25ebad84a84449398d4e1af3243ed613dfdafdbf0d207f0da1426d29ba50f09ce01fa476d861f5274a0ad084800326b359622fdfc690ab57dbc9b09dcd145b441103e3eac398b5123d4752aa813a2b0da8c58d1cf83a584de174fe6ba73d2a53c3f5859c4e4ae661d0ebc699b509f50393cb18f3c81493db38be678960d74d7db0a1860bc6fc69eb8c9280a1cf87894ccc7b4c8bb5632dc04446671a3e8249003d010cec53bf37df0703d4e8a2ff1300150fe44f4d636b6704a1ee14899b0a8cdf6142466ed9a4be2835bfdcd101f9f483e0fdc92cb5577edec642acbec685f5205ed587efd9b1729afc1d776793053693eed69d7060d8624da842df6953d0b5bd0d5f56dabe9b0357b2715b676f844b376e7eb30a2b02f39afc56007639431299df6d234d195581f244f93d7ee2593313314 0x2124d4ec82a0b02ba19b78bd8c68539b4e01b8b8328a867ce122376289bb2dd9850295e3001850a8925eb2b3396e0f9ce06219545b705cc8fb66c6347a762edd074ac04076560b5834e0640bda41a6017a2b62bc9c8dd04dd0158e6a4e56f1d379691b6cb14da0e6f9d6efe7f20cbac85285a26361529a12d652d3fa15d8fad918ae31f79fedd9b849aedb129fd0d521854f6413d51a5f502e5e3e5b2aee37a9201507a1038d43e673696a5c5c3163641134d389476cc41483e372476ea1ed30578923b368d0f19bd30165a07566f6606f637d4fbb404fc0cb95307558b607a6bb2bd86ad5b76f1eac65735cf1e0fd80ccc3f6dbf6e9a8255d67934551e9ddfa8f7c68a282d5dbbc53dd4e195dd3ccd592d8cbab3b2d62069c537c0f64dc26c2aaf2293a2977a3ff90ce135e887e618f061d7f1776efe77576670c16371096e57dffa3393c2b401fca394484a04640cd22b8a1215e785e0ab272419eb37ead5aaf8508c7601ae40f5d78100fee20132fcf8631f3e689c7f3902b8275812d78629b02d2b2020caac1dc558eeb423052b40169bf0919f6e672d01f97c6fe1c7b84472e3f40928013b417aca000b898a268c0bd210a86 qPrime15 (by decide +kernel)
  have h1 : Nat.Prime 0x10f8fd9044a7a29064b3d23daa861e81b84e4917dad3323397c6d5f187259d2466ee612b379f938a6aeab92681646ebfec5ec975da1bd022b4a9d8ab8cfb5b6bfd70cf16f4a3866fb151c15d23beb5b2b64d2e3465c48bd885c3d9baa8ceff16bb4f781b62f2b77003807f40dc869e8c3c6ad505d328bb6cbe953b03e94cd7050fdfa8cdb7a515a5ed7820b6d8ef7eced18a128fac4f71278ea55fce7a565f86f1c86679d098a3c1287c75934cdf5126b1a6ebcad661ebd13df0b6458c5cc4740f241fde9de930c7c3846b4cbae82cd310681d6c009f01a0b6a1b7e42641f6a48469f6591950202abf0ec511e739803e2fd366e0575a88b0fef326064d637809e4760c899eb2b6c0bbe068368e55af6b9b7a20198199c6ae8a11aae388e0a39ad4901cc3bf04a2e915c421dc15801d9ba8258f4b46fe7f97b126c34e8fec41ecb1f7ef4123b70a9ddd061a088413c1ad5f03d97b8377941c544383c236f9bb178fd39f8ca1c23170c64e55e5f81c5314b9c2fa0755a399570429f1341ca58192d0f8c7d0cd39e863e5a930d815ee90453e5d392577a6e90852e576bc26d77d76a5cd89a41255b2389939aebeaaf446015ccbce998e2a175bfb := certify 0x2a4e28f9600fb98587a8030196245ced0bba6b33e988c4ef0bbb82a6227ebfeebfc642b26901b9c3dced4fd1b36ff58ca3ae3d4c4472bf3e72d295a3c9afb0fbf66db02a76faf563bb328a8b320ca74ed9896e9a1baabc44d6bf906c35e6e3ce7a8d0fddd20ff2b63ecbc71185c445d293aa6fdddb6f9ccf4109d17fdfc643d42bde2b06b0c1ccd687b4cd6dfc9852665e170b6c29f5b72e109e07394a4613ab17931991db45b1ca790190734c62c12b7de3b7acd908708e4b4a5a9d6887f880f0f3b49e6e35eaa345cb8df048f2e96393db60da3cc6d54d6f64b648b3bc12df4fe97f6001b8c6e88a4842f2e3425fcc6c556ea710ff07078c2770f0ef3dc6fac3d39739a08d722a08e68afb9d01c6f6af10cda919b0ebfd2823bedccd1a263f1190ffbfaef45b8b4a3506657fefb9a976fa5a8b7b40175fb6a1e4b4f6ceb49de552039d24e5defd7c6878ff8fbefb374823a6b1ff34ca9509081d819119a84d9b862705dac4090be0d1e78652072c54c92b93bcdc4a5688fbf852f576d68b710948724a63ebf13fe8d9d893586f98d5d18bd4dfcdfe0c97bed6ccf42ab40adb81bb9db3751a58649b45ca5d255d0dde89d0f2e3331a086f4 0x8bd822681ff6c10e3b90dc47c7477b35caaf8498e80b7c20bfcb2d822be8757ec2bafbac939fe4edd67364f5a09b107eb94a7b9a69293efc50b4e9d4ffbcf7a9f3c497958d4f1fdb2722a6b72441d7cc64d24ef225008655aa9ed327b4b68aeeb5fdbf9262e97fe45064271da1bdc2a5832deeec732cfc5d32edc49e386a9c34d7acea48a1d528fcfbb902dce239fb967bc0957824e42cd124f421cb11bb91a35f37b4a6593c9afb25ea05be94428845dfda9bc70cd156dc001f404319df09755903325dbca40d04050e32458ff571d0ac001153bad4c960c57236c4c3afd82bc91d2ba9307ec9b960434e0f09c43a5f221aefd15f08f81b66f6f29bf090485b769a230ff69161d27ab61847025bcc48a26c94b45444641dc7a6ab08e820f84cee73f241315ceaa59d5e44a5c7eb63631dde69a2399bed6178c51151a6b4502d06589e87bcea6fb24045d567f891f3a1de6e8dc3c9036367ac26e08fc550aab701e3c8f44f462977315141e84676351e674130504dac5a3605b744974a99ae2bfefba7cf313f32691d0348953e6f74cb19dacf149100399ef5524d57f0ab286386f8f78378af8220cb5bfe887df8cea5577671ebc53e89719 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x135054bcfa2f490691e667e676d20bac3d246e6c90e7b55e588a512f11ba6cdf1a1dec9c0ac79935439dcaa1c3c30e8fc546bdefbc4409a9f5c007f51e09df9c286f0a0cf50ba5f329b23f83cb80886b5d795fe710429ecfc830897a3300a286041d3cbe466c1640f2a84ac4a52a9f318eb195848edc16f78bf83e62e0c5ee31a96abe2c57970b66d9771487b0c8ca4aedcb990a590596166ce95c9857f7e7d108cb62b6dbb2ac54f213eafcf9cfc860194f410a2c81e46aa276bca9eff918e1dc5feabf6702cdc91c0f282f775463321d6f33541e5179a33025874895036b18ed2adb0a4cd46c4d25ad95574c017d17d112f04fca23c17914e07264a43c610932d98a504d2aecaf935ecdddfb6049bd5b14f5e972d0ed26d17326b7f682f4667ba6b73bc7aed2eb0859d3e77bab914da07c154af38d61e471507325104171cf761c2f9f7f25507452dae43a6f1138fcd69bae4cfddd196b3750c60d412f9b711fcf8e2ad170a9b9998f011dadc12f8c4acce00e3d8214112e5c61f0a8614fab5214af5f4ff89a2c291d3b6c1ade31bb61f9fd0b1ceb250b23098b3f369dc76dca114583c9222ead69d2a48c44aeb87223781457a5338266688ad95b4c9cbe1 := certify 0x5b4ba5c581511837c98f6736cafe03c60fc785cc53f41485fb9c90c8a5734e0b38a929bcea906048a8eb53df63edd3f6133a0c0057c69341557717bb19a883dc96b12834df47812e24b380ea30ff646bf569b249495e8f0e7bb12ca418044b28586556c442040ce6a96e0f441531f26f24c2946b69948f8285aea1316f18724e46a0e9c886c7335b2c268133304c17f765d34b8c52c1897802c9792b99eb620bfa48f768bd0412b51e4735e16c518526f54214667bc772c780b69a9295668da344b0106651714ff5530f0ed97932f9c0e5e79707882e10b05e13d65b7abbc91f7073a3bd0647f820e2278a674f1bee12a62dc94f1a72ffc8a16ff5f9551c7f18778725c1a7e307243282fd9098ee0414322d71cc340eec770e7adfc5e64b17ff0f5dfdbef143c8a2ef795fa632abf527ee2de76b5a7993aa02634cbbd6b36c09dd508ea746e1d4c5d6ca4c9f95f1e675ea9ad0a4100b272f71c9497fb1357bb5ed441c93a752749bcfc318c3b1cf506123e453ade4ff9225099fc94d863989b9e5c74ee99452daea0616602332e81a3e4a254ac8d673e4e16cddac31e8816bf0bf50174feaea216dd0e4c64f7b140dcd718d36caf4c2f31453d8e853e46d7c 0x6eccc2b9c9ddd10402012b58e4041d299dae3622d2f956f4782e7e83132233a9b9c9a481653e1de235be0b9fb7102e7db6e54ade1dcb9910ceed20213693c381a295f95fc96f9fff592c637181af9451d94dfc461fcdd26bd707b116d902f0af1b70df29ef3cf65a4207df261e0b8f6881c8b6832b1bd4f5de28af12978f879e7078bed420cfe1ed608057cbb94d6b08a4a0a6782654b565b28c309b7d8d92da6115e6961c47f5e7496336f9bdc07866e4baae7e3f3f2a32aa13ed2dea7ad0e8678764e1af9d3036f8738f4964c6b3196c35187283ed636d2dc105c00136c32ae71a8c8753f2030209e83a1b37d650aac1d1362758ba8498bdf840e8bf20fba081564c53b49f79cff1fbf6df939420c6415cc5746b785f07b3c38bc2f6ababf07844228f362c5fef833acd590a1abbf1fc20f295a346a22a83a64db31172ba14e900662a1bab4531d9031270e1c022f64a39dbb270a9bded9109201e8b115dc7f6eb108863d4f35b046d102d721cd4f793c074d0253fa2c1bcb9c6108b42418a6eccbec3385512f38393024c3e62b6be7b07f22751d8c16345fdf12df7a0c90068422c1cbc4fac73e8381d0880b3da1038d71491629eed5864dbaa1926219b h1 (by decide +kernel)
  have h3 : Nat.Prime 0xe7a3df3773c54799e2ce7f3160518e469127ea3af791c620b8b67c0998970e71e8b58a16519e4ff3eb5ba722f63af6db5aa3510282eeb78ec932ba9ceeb4d77eec8550d67334bd52daeeec3973b539df25e6ba6b3b716e53b90543f6d61b3bb912cba06768feb5c47f5f733cc19cc734ec904dd626693794afa29d42b1267fbc671ccb781a17d0fab15b852efd47cc3ad5f4653a478d46014098c1654737a0f8731f97b1b25f7ccc671c507b05db1e86b2e6dbbe07f2edf8ffc9e4c8fce81fbf5693a0da0695ab4754f6ac9498d8bceb275a7630c781f3d22c6600f75ca9c2e5ad8c718da9f07f94bf0c3f60397584341c11690c6cd4214496e021b6db1d46c4b4b7e315a479148bb5b0166e7d54a6bf5494cbd89129c7855430f117c2b3a60071c8d9d8f16a88ad97ec2da2ab7cc01edb35b20456e45507517b0bf19ea7e56d7847811b740c0d266452803f8906ca4b2a3f40cb65dfcce47bb9a3d6c7d2cb577e710972e926b68fcc7adcaeeb188c3aaa2d999340c23234254ffdfb67aa13d474554b99073de5f11f6bef2b31245e6a2d36b25b0c0d1e523f5ca601b8bef690e33be96911d038001361ae3019b27abe5d3361a26c802f89c3944c8db75cfd732cc65 := certify 0x552eaac439e21759ab512f9f3da7976263b04a632ff455483ba8d17120089e959adea8f102a16f3347965f120408a15a6ec41ae8292dfeef9f769600c4fa3dde2c1757e02efdc537ccc3620eaf81ff1d81980a5e5cdf766616317a9cb5b0b4715c8d5990e95dac2bb7fc634281b3588f79990774dc2c5000a7eeb76aba4e282b0269188f58f51fc366a4bdeba3cb40a5a95954b01f283644f9c476f0f77748b644c45953fd366dc58e5228049f2d1e0c7056d3e16c351a7b586fbd032a3daba468e784daa63a36cf75e91a96aa0e19aa829e2820a27eb2fa7e043c02bb7954bacd730e407983a65845284debe0130c4f521b2b4df2d5ad107e4bc6bac24f2fbdc22d1ec104f5915fb33926eb1791f54f6787fbeaaa36d9d0d6574fa1b855fde0729487454d849bdbb0268b3f6b8a2509ef635f1520b7afb9c52ef8cbceeeecdf8a6ddd2bfe1676cca3b5efbb4481bd85f4cbd4a7d19d8d382610d01fa9b0a0a41bcd589e5f11f8e311c249f51964bfdc6e9400e5eadd1db39c7e2da332c44fcaa03baf850c869c441c21861fe930ec0046f750b002ef34cc5fc60483b321c3d8a5108796cce6e86fd8c6be1c4cb90749ef1686b5aadc11eb44eaefbe51caca25c19b9 0x43674d3f7f42347317fd74036e5af7ce3d0aba7d518932fb3e1a355091f231b7961bca4780c3ed486f09cc756b3629ef9c562f003090a4e59e18702ce0fdbcbd3f1f64614b4321e6eb9e40679bb98dc942afb4085cbdec78d6aeb613b5191955ee90b0dca55a914b2f7294ea7094c6d9b767da667881a2850406d1043d5fe5306201d333ed766dc2a4166da5038a0e7db2bbefde577bf425e0c623bc125b504ba74530e511d89396745968c8cb0f44e59f84c32e3cab24ba0cb53b9f5b2df47bb5446a997697eeb5c34f2518f3bc25eaeff3e36825905c3c769044fc109021637acb967a69f8a8d798452890e2b08dc238eba6e05fae114035e3a35d241c7e665b0ddecd02c73730e252b0d1e197d98a65e3d1dfb355b0a851b75cdcb71a3b8874d5dea2a9e771331c60c0c2ceee228f4b1e881e33428dca5985ed7f5da3e8ac46ceaf18931bde5308233a643d69a9a61c2d92fe11d9239c99077a52d7657be1caf2a67024e7bb92a6bd9a6a0805a54556681e7d20318edb3e4b65f5247270f1c8554d82b68761ce89411138ca569634e285450732353456e65e06d5357aa5be90673127119d1bcc4b1e676e48524a85cc70ceea41c58af8350407bd57869584213e6 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x1cf47be6ee78a8f33c59cfe62c0a31c8d224fd475ef238c41716cf813312e1ce3d16b142ca33c9fe7d6b74e45ec75edb6b546a20505dd6f1d92657539dd69aefdd90aa1ace6697aa5b5ddd872e76a73be4bcd74d676e2dca7720a87edac367772259740ced1fd6b88febee67983398e69d9209bac4cd26f295f453a85624cff78ce3996f0342fa1f562b70a5dfa8f9875abe8ca748f1a8c02813182ca8e6f41f0e63f2f6364bef998ce38a0f60bb63d0d65cdb77c0fe5dbf1ff93c991f9d03f7ead2741b40d2b568ea9ed592931b179d64eb4ec618f03e7a458cc01eeb95385cb5a9b043ee00f4d8e4b3bf516d881b217132bdedc00ccf8589b9947719db40442fc6b85af9d6d3aa18328aa2359aa953bbfe5a9836f70500f4757211ecfcf74df836e13fc852eab08ef02be8581ade5116530ec809d586407e209eebe322ec27e4dc34e00dacf61fb81f2a7e96cd86b8c83bb594c6675a50bcb7d7f340c0799cedd73ab3033b7cd06e736b6f5c447b0c727f7aa132c3b21ac19bae5760d6b4f87d295061039b131949f5750a9b60d35356b36c67fcd7c9b0f62a883dd6428bf0203d3852c12b5a58ba2993c30fcb670d6df02c659b705827ef250d732937f03420f4d9 := certify 0x948505740c02080a07df83b144e4711f946ecdfd2ea5988b50f4ef245c83d26124f689405776c7dfa7b10d66b4d77f5c4c5cef790cf522cd76643887df8b8ffce474ef669e93e9e7a3bab4b00c858fafe37eb0cfb50ce7bcc3b0694252459fe0213fb20865e974e69416b7a39433f94b2ec75a4f61812405252e37e50913c8060d99966f5bbd14dddb70d4acd7b16e956bfb5e924a689a40122a3b3962d33a048113ae93a230013e203e785448ec3f52052b6a5555425f39b8fd1c5a7874dcbaa7d032bad7785d86e1fceb449d08e19e15c44c625b8198600f422fdc58c2132bec0573d0e5c7e6fabf1630bb0ec2ba6b129f8e50269e9063faeae005cc8cb097f9f8bad5a79d9c6b34945c2b411daee3c014fe41ddcb121e9df39eecca3bb1c8ea6fe89cfda3672143597055d4537fb7a1fc86c83a694d05075541e7e3547b3a399884f35b4b77476baa44760ce4374056920d4b3b01c5e328a9d938c7ec1411f9b03e5460302ccc413fafab04d84effad09866c34f5f8bedf75ca359b2f5cdce39e02dfc72118f36e1889fab3c207ef54d29131965437af323778a8ea347b53b7fcbd266652fcab203a6db0cdb0369146a563ed4f7dbfcc1227353b92dd8a6f5851c 0x1b51ca6c360ca1f831bb9b8584ae75af143a291a3374ed3dfdbd377212b53e797249605547e52be83d036063064cd5de17d69a3edfb145ef02feefd82694ead666568bf09405733a78713d4b96d64958bf29b2178e63a9b5b9a9edc34ec37c44b34f63e424035e9cc2ea3e214b098479dcd12d75d1fea08303029332b018133b71b06f8b7356bf5299b3ed76942c4ae66e5c81341442a59b1dc73bfe3b92220217fbee03d3511f12d0e9620fc62c5344c65ea9cd6717b85215a0718462dc2e045486d32217e99347a21e6f424dff952832898222f6e0f9b7c562a867ed442b5943261d5b8d196c22b0a2437f0665c8fdb170d0996d1a8bd84368c6c044283d09ee9d8baba096ab91aa4185a2ae41b754d2ce4fe85d8509e0374739bdd7e6b5e4d2ae7f3b14c35c68a59958a015270fee9a2ac353cf52d1ed8565579e0a555d109bad36ee4bd5b30d5d761987c37f305bf7b56b7e9d7bf607c739ba7bddf62a889825df9eb0ad0a216aae7cf49ddb8388f174211851d29b01685d7cd043275c0db5c8087f15bdbc1fd659103c5efb047ab576fdb3a102eb0ccc865cf37c06a04e10633acde0922167dac00e7c8d760ecde822331a9fd0133c850d63a994fda534ddcb9d h3 (by decide +kernel)
  have h5 : Nat.Prime 0x175d260be7fe114429656fc93742b2d7685ecc533466a8ddea9a1ebadb1d3067f08097469d564f40fc9b2e4cc34a5ca98aa0a59b72e538d8e3dd452c8e2891dedef7d038acfcea9750645880d9fa494b6371d3d23412e480e2473ade306396c6707fa8f3745167bbd2d62431b70d2fe691660fb6bdd32eb269b5101b68967534091bd181e18e417464ddd2923508ce4ea1827e8a99db5db8facf399eadfffa0f9ae579dab6281d308967377a358c82309c2c96d332b00d98dd20a103a2f2f4098659064dac7aa90b50d2a6a8008aa25e3592d79532da86ce5c909b7b6efda3f58428526ccbffabc7a5524706739f16f0c832004ca0b9ab1828c676cf5e2065eaea2442954798112b810aa393842ba873a1e8224c1e140c5aa4b403edf63a5aa93599b230ee6bad9d6075243bf26abc5cc66c70b94f952025a98abde9c0cb03e11a98cad591fd038dcd7203ab8c0562e575430c0b6dd6e7c1ed66d532ee68c1ec79b30e0077d0f6399cc1589d5f2a4fdfc4747dbe7d5a06593af009a2b8d230beaecd7cc06519bd770abc6fab095cdf9f98585f1e51a586923039cbae8e83b76cf78b4e8d57da7933d4f737afc642b65195fc70488ba561b6599a5876d8643fc9c370dcf36af4cd := certify 0x7b9e517919ca230dfe722c098c07b1c8be9fc7cfb0320fec61523195ca1e846bd5c2782454287cb80f640211380a8b8df8b94ff0fee53963db0fc4207e4474ae43cab92c4f11f77ee8eaaf64b1b5d4f089b9b96f12b7939aed6f078b7a5bb88eba787f12e8e8334171d7f979ac1164f8b806b4b73d3ead0aa0ea0ce0816ab3f1f0591b65f3e1c1958ed2c4529cc9028e36ff02ceaaa66331cd2efb2b3fd6a5b2d3bba66bfbf8206f56def3570380300c2c300f5dd849e7ae7ba7e3882cef97a64bb7a27a6629b4d193e97486f470c86d1edc5b0713e90806b79a75ea957a42a9e673a8d1e89c1e6976ae68399f899270f0ce97f62cc25e619db4b85816c4c4a8dcb6c21b62368004c35fe1e1d9028cfb02cc9ea73cefc11380fd89bfba370f24cd5937b772d3292f196015ea057e3c050f7e7acbc9b92da93dd71b53e4cdfea13481989267bde72cbadba04fb746b2b7e9f6b59e4009dcdfaf1c4295ec84416a436022a2e895c260664fca8f1b70d59cf1324bf7ebfbce48a9a8756044b3a665004d527b890fbb87266756773f02f982b3130b6aae1c3e2cf515e567c27e3a94012ca7e5d30f410262e9889c32b270365dad7179f93f45c7a4f89b7cd049e3b3627879e347e0e 0xd1d10c6aa6f05f083345c85bdfca407022216b3b74fd9d87da0325063c7a87331ae47230ef1046b3bb188ad42a814938bbeb790e8cb3c6218c7c24a844d5e28eaf0f555fb15ff1ff461daaa7e5541d76caf6a4ac5ed503789495321298671ab6c943e72a7d2c84fe541a859d2f16b2773baa2e821b1e173c16baba6a1f94d66623b660e1854bf0234bcb6b2f59cd790a1552119e54022b2a54d1e6a03bee158d099cab281818ceefc1526d1daacd4b9438eb6c23e933670e20cc074f82576010713a4036ae22a434826c500d0c85ad5db3276316fbb37f88995d1b6a16c889f89553baa5331dcbf020df9b8cf03e24b18a3e9ce93b34e1241cbd272bef30a18e0924e60dcf57e11ab9c72d3bb138f9edcefc0db03456b198db1a9e09aae051279c5e94e12856a751ecc19035443483bf53b8d7f0b75adbac3167703116e5d0d49c2138cbd09ee9a4b0efd8365f37d0e8f147ab5cf01a53b12c76eab227a58c2635312f6e1a2fc069a6235fbbfe6c5a0b5a4c1e153606496745fb6f06a7024cc4ef87557332a371875f460868d57ecd696878010514fd23005ab27d6b8ebbf10d5661687109a9620063f238e2491a9d8faddd9c16387339fd828270ab832c9137b129bc2609bda h4 (by decide +kernel)
  have h6 : Nat.Prime 0x159eb16d43b51e94cae58c55a390c28a4f6ee1eb841f77a51540308e2930c2630daee53203bad3be9994545cff2b322f460b0307f7d84f050a732e9f1a50da5b25ae3f0306fa70a8f7ba18ad344c75629b777f60f0735c6e5b0a506445dfb9f2e1c948615ff821524b17c142fdad67b611130c98f00bcddefc5d23b79be6fd1c1aa855a2e951cddaec7e882e5b8c43aee066539fcd13c6840e904ed812523f7125340d862593109feddc837779a06230bd89709e44bacc4fec6c5682c9f98196c9db58b8168309df08b0226b30d8891b4c245eb1a7764a4f0856803685e2bed4a4d6c1478a12c9492fe16351c9bc3bdc168aa0591fc088262e9cb335996e60a4b7402c44984717746c7d92ed7379e4a04ca725448de67dd09c90cdf7d536605e258085dd7cbc45bee358d57af372e918ba46aacefde025d64244f096a09c2c9e139776793928bfbd9a1053a6c7bda57443ba30aaf2ee0df8fc7e751bb94fa7b1fce980cdb97fdcb69735f72083c5b93f9bade32291f1c90a3ab5627e1bac8d7126fd0a884ddd18b0a409664536211b2c88bab81510116c1f77381136e2d2b04179c4b3ff0df710c8ef5a7b2c9b6adf468130d3c647b5cc7c1f3e08c74a2258ddbf5169fab25dd55006213a4afceb := certify 0x14e3304a1c38637585cd9081e4adb748681cfa924dece816a7a02799b63f79c7c2f41895295a2ac727cb2171a14fe9f2369cbc9c3019a858aa6b51b9fecb150d1a8d1f81949bf79eaa8c3565632d2f60b9ac5a19bc78edeca24ba6c26157530af065609a8919b3afedf92103f84619b0b5df88d5115fbf342449304d1d1472e7ddb6b6a4d45e33e15f6b62227d6c863fdb8a924f3262b464cf6e18f1571f8a2402722e883852edda9c4af4c3dcd5eac4db8bd8509526a85ac9fe1424bba4e401a52683ee65aee432c7744699fed8094abfbe785efd90af68f7b6cd5a026167e12a360b69b22696dba85e00b48a26c8ba65eca258647b4580f3127dd91fa0f861489d54ec639f7b88647576dff211a4701f7ed245822bdd2376b640c1d643c29a611812e3c629248bf56e80ecf6a4196863ca814bf495ad631de460093e0df50a54287ec7e2ed281b398467a270572aca3fd4c1ba28427a67092904a89a1a4eccaa4e37222201ea43f98cb32326efb795535ec3d363a8e85edabd1d7911ec30c2807ec5ac036483d2abdbb7e85ae5d8c890471342f893c3839ffd657c44ac8c195fd78a826a28963e2ec0c1b18987fa86ffa7a74cf58b5f6e3b29661f8f365e32d4761521c1ea60c145b1abc3d1ac 0x10a17dbf8ec6162e7434879b798f803bdf9e99677876e7d678f6df15a81ad69c53ff4cacf06db73c5eff9ad87bb1b192ac2d0bdb7783218e960345d137fc8b01d9d8498dd1b89b60c5bffcee03c88de30aa477c06d6ee7120b6bdbcf8422f9331f2b2c26aaa3efbc2e22cd7ed92b629c858a6905f1c998cd22367db5b95b9c177a11f4f6ec31b2f310e650c39146f23d3cbd31c396b5593a28db962be9c85a8ba2987ef43bda76f91d3ef5ccae0179b9a6553be843a57dd18e7c5ebab8482d92db4333bf691c080fde01cc67bcd67895d1fbe0fe37ff77a531e18d76f7190b75f0256506cb0d8d2a710c5d741afc500d3e3ef4fe1819ca82cb2ce13cee74aaca8dcb42a377a410c6828d5910967004f126cce3f00c717e13e9c6186a280cd3188dadd33d3fa780095c82bc610065606db1d674e953e88fc7913f952e261c0c958fb0a81ba4f1e2624a9d1f2f85b1dcc538cf27994c1d20b7407732823084d65affb2767803890f03adb27fd0d537810e3ea8b9a5946699c97e6a4e4392eba0cf76dc8f398b1e1c36e68b70fac303f2286db56fba295dcefc2b2c1526b59d73a92d455437d35dc1c5b8cf1f6498d8f0e013f4cd4867dedea7d665ca18a1d643fd33cd24f8d91d715a9b5eb9ef06fb h5 (by decide +kernel)
  exact certify 0x72c8d8dbf695791497668d90b97df31aaf146039e7ac047e0b8fdc05cbb75861e795d2cd237d668b51c576447c800c19b55aa3f729c5a4b7b9bdb551a2c759d214cb37ede76b61291d24fc19efd0ba17d94eb34372c7dcb7c15377c65e5095956d76841f081de9c2033a3cd4ba831c9c8e27219032ad85b2ea8592a08675a33f28655e3fd5aac61e59f60b0627ba1ad1ae1554cdc94efc3cb0f82f641fb90c528aa389e0e0fe5d4cbac7a06978b464c1e03f82774bdeacdacbafef61c6156aa5df96b953dc8376678ce844e548b53102664af67c2594029907700a977d21371046a226390e969d9d93967b09b485175d6d4e5e100ef927db5f240151645365b6ba937c6c9c68a32537ff1cfa5cb48238bdabb78e2bab3ab17882547a578740e904b2cb285065888a091e0327ff9ad123f320916c7f3a5f135e69a69608719191fb1c39fd19fe375d41a76785ae4c95dcfdd8cc5e8c8e1d195ed23e65d93d14595a4d742269053a58649d6f4ea05462258ca2fcf839debef231bc18d1a6e4b60c200e934713de55a99963bff0c68cdf2f7fa59277ef11c1c617f51cbc479e1852bd3fae4471c534288fa41dc646322139fc1779901a2d2250a3092809b1716ef0aa8878416b2ccad0b91b827be1b5bee077 0x77b623a13cfa8a4647c590e7b33bcb9567a601c7895297fc3a19bc2fc3858007e653c064fa87ad1a2421270744080277e868ebc2c7f348933912c4435ee28599ce267def3d4c1f5298c8c820d918bf70c66e154f134877f31f3ed76fbb40e241c593547c286676ed7c0ec04caa6752ffff5453ab3f85c5a031a2dd525751421f0bc684b1d479ff466869f46dc3ce3aa5e0cb8fe706ca771b7cee3d56e4c8d0d1e83a49372eec4890e36872124ea6f85937563e7b67b7159665a84491c61e4f2d632501d5de3670fa36c46dcead5caa368a3d8a154b99fe830189cb9e154285834dd4076b5cbcedc478c82f159c964817360e880bb6638e81b7a7a4eb20ab55abd9dbc86be14d508eee8fa2f72631bdbd6f9815f8b44e4ecc9ae4f50a14556b29f957e5c39598c47963ad27ffd553cbc7468c33b4bb5f53f0e9736c8ac424ae39a1e8a4a4360fe65ebb20c539e9d3d8030a53adaf488139002b0d6c40a4d89da51b0ad2dda0bc4af00974cc1a214e3a982342222a211a1a7927e915d6ac63f37170aa6370735fec09d26a3a20db0c23ba6b3bdad5fd623d4d653fc61607e1f912a283c7957c03155cc6e12bbb4ad203bc2de289248a6ab901e8b2205225797747d62ae3e08c3c0eb97ca32ab8fceb2a26ea h6 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

open IntegerJacobian (certify)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qPrime17 : Nat.Prime 0x285145f31ae515c447bb56e2b7c4a1a18511e20522c63f780c3001986df45ba74c16fa07b44de1081e4b982d61f2a0eb8612cf4d6b58d04f5663e0ddbe94690e102c4300d8d61241a6e3400a7a5fc93a9bbaa57c9398790c2990cb6ee3d800741b9c78af837f7be87ae8f7081501cd62f7c8ffa36cd3f112c74f1475d61e4063212adaeb8add43a22617f32de33eaee01aebb6699cc5244893a7906579c761ba346a1d9091fff17d6ca53c6d62600f9e7c5bb82b9a03d783d9441cde29669c6d366baf9b2457e7a6b6f3361054bb5de48ede636ad4d02f6123f92fec41ae396dd834ad08c434bbcef251ca53f20c44ec6ec73fbf8fe7d791fa7181c489caa5d1f8a70766956424867253c582cc4681559ddab56e47fff4557e302a4b3b929e5911289be3ccbae9cfad176fa0f2b69f50308ccfb9b32aaeea1f1b217db71b73a85e750b220fd5209723eaee35cf73887cc137c05f0ff75a9482789ddde23a0c664e620271fd345350ad205ab0d585360efd7d1b2c48ce0fbb77f25e6ea65f62c251b80ba3f83946d57c83519c36190ccdaea0789b7a073547786b25dd63ed5554ff49b2f5985d2aaf45765bb8d85bef70fad73c2d505ceb8508a24e473a5376818f03cf67968d9aea6d954b1997f8b3b5ed88b440cc1ac1587993793fa4eacc52e0a4486f85b947603 := by
  have h0 : Nat.Prime 0x4d8ce0714849b0b7f130ef3e5982b258f3faefa215960a407300ab559953567a9c9bf4a4ea0402da3aacecc355e069ae58b00a5673f685cf104eff6ab75c29cd5f368db6ef4fd8e900a47999bf58a7fd20e873a6c93669d476066871220d584badb0450bea84ca215adf156d2fe3b86201097053ab41fb2d65d9bac8d5e2d9599268ffa722dca598d4b1a0393996829181e10c97776af7f7fb9f57d3c6c5ba05f78d1223ab78c9c96179079c54de2330e1df2acf9472a1ac3021d3440829a41b597827c57ad0938d715dd13d245dda871e94eb0d3e0ad721dcda6c98be8e70dbba42b1572607c297d9423b853ada3264d96f7b1ee8a02487fea20278153e6290c1cc0d264645250e8b6e74dd803b9f1d4c89d1c7800d06884c948df134634d9f1f5ef4515b1f108ba86947cd8a9240241c605dcd660df1b7bd66f761612868a32b13993a6dc35f35ac8ed370fa16797d3ef9f34fe25f1fe0a0441c1a8d63d4587429eb89e236d0dacfccc9161b240f7dd9fd11229ae2f9085f1453b54176729b54a337aa2eb80ebd532799923f267cf9c190d5f7f0e01ddfc0317465abbb266843b5c9cc7ee666d6d445e4a9208ece761d568ec2064a0d4c16f6970519ed6b41de10cd06108350b7a49fe6ca47b7486d1acf3b77 := certify 0x46f08bf89fdb2a6754034923df2e9da3c0b50833451a07fef0f6d52ad788f8602b2f336e7e47245058106553bdde4af1e18caab1b0b0582624bf9c7e8ffb2f4a360297caaaa27d69725a1926c0f789dc21b52c5cdd67e0d4ed3542bf8ea1d4bcb9bdbdc2d1bf9928efb6f5f634f20bee6e940cb8d212e5e851e05c2d62a8a5ed430967c61283caba0cc7e8f9bd68f884e73ea5a2194c23ec1001714200b01f7f4096ae3f2267ea27c1c1bfcbf9e0cb83169825f84991b38815f0a356e10da991736533ca40b18da1875f782c04e8574d4ad471cb12117f55b7e7afefee9a62689c6a92723429bf03981df243e23aad57ec0aa0959e7afeec07acb10ecad3331f5f06523a04c24fdef20997fab4af6c18e4cc4b21a8af0ce13ef25ae12b4108a5f8c1ce2479aa213f75cbdb38e2706d18fc4a0f140fc09ac9e2808e7e83221b82bc46dc8f9020c2e609baa454664870eecad69c2c05151cbb2551688bba7588a852ca1cee5ba3a52f6e505f55c52db0bd387e78a7b2ba12e753c746f4ae71be792565679a645743947bac7fef56b296e5754cc26d0e0a6403d3f139c06319a28d459c91d14d870a4e899c617c5663784949bbddfe1b760bdc58455b4ab70147b415cafce8c75a4f610188f9b521b912a154fd3660 0x4b87e1257963f4b9fe3268d160340c4610b62a05acfd3ee46afaa4bd809c55ef70a93519e574d4d5c6053d85a535f32a3f3df968e415137a893a1c39359b182a8ddec36349783369bcca7686d5618f167e2081d5eeae6c96e0a3ac1c1ff84e3fbcf4a1f73a1f522c3efb698acc3aa713ae8fdbf0f7b28264dbbc39972ea690d873351d87e5968f9613dde3964bab55b35f137d523f84a878efeaa207a9f6ed5006162f57ada82f039231933842c9ae6f07532f49085ccb59b2bc58e1f3140711c62e4d6321a13e2dab7117e7a24d9ed2dbdd727d23b5a62679b7a3d65057461ea58aa20e171f27bb0db857ba5ef4efc3c087f70ff6a4a1a6c1f18980488c07ab1effa20d9032a329ee955fd9a5b95d1faae5fad0b1b6ccc29a2ba8b9e6fac57c263ff73486f51cf146d0eeab9dd285999414fa764b2c564fd5254c4c9c5c6a3ec8d8628db90f227d1cf458ce2786ee9edd2d03868847a640584a197823b345a59e3d49bb3299d625503110122bc5799245dfe925d42e69f60501077183668ae8102775f75d26f6a33884c768b3e420473c67ed57804ceb5908ee30e747c9efdbf8e1facac412c9ac89c0776cdd4c34d741c0a4e353a6e8c2440403c291c20461439c976bba5698ef10c0691e11cbfb49d3481e62 qPrime16 (by decide +kernel)
  have h1 : Nat.Prime 0x33a24784df4c690b73f7f1d2573841660cebcce5b504d2bdc886fc967ad496d0dd9a14a990a2427360c5554b9e23920ab5f123ce7532ca261edf077d76a61a8690d2854f8109045a260cfcd2be32cd3ed0daa4d2ba499fa328a00125412d4eede84378b12f6400f8f3243e6e1097c3479cd13efbd5d30e8f62e810495180c262348b9b2a44460cda8757913383c12c05a9ac82c53ca6c0fa6ab020e0f34ffc1c119bcca4747a08be20bcfc8327f5f8cd588f1b3edfe6bcdc590c697e83cbf54d8b04d8aea5e9a1e2b858ca87771c5f63692b9ae9f558231297b7f29cb7a4eee162367a8facf53f670a19c673b33c90045a992eee54115e9d2d1a7e0549898377f52d1ba085c398610a3cc3f592293f1abe80cd281746df063e4f4d9eca662e5c93f185a449de8474c954362f49f205b482a58ba99dda3c166ee6be5c6e9a6044a1f6cc848602597a03c14aeace97e33f67aedff1ae5d18c36260d9c083face2a5237d863117c93a51fe66374511a80f4a329beb59758f307fa3624e7e4c5a77ad4dc5b7ef0e07239a42737acb9f359b5800b0f6ab0108927e94b7f51226bbaac069c54fa0a00edd7d105bd89c6b2e8b5955978b56bf64c9e85c61cebdf737f47454dd5a39b9fa2754e3948ccb8987ad4ea95dab5b6f186ba8d := certify 0x1f6f940cc62c9a1976fd28bb3b2ed346c9dc58ccf8733291b7d6cd47412e4a8ac19988c164c8d0c8d64d1751019fbb65281d6d7e0fece12fe1de43d30d0c63020296cd3ec85927a5295a8933853adc937dfd4c8465819f7a20b2e3c63b8777b7ccdda5747d89bec843bb203c3e34968df6fdde8f91564c101f4a442a10615f3cf9b2f06b9a41e329735946628ae4dbc2d44cd6ede6fdf4adc79ab6dfb524ebf2cd5ff37fde3441f18a82301bf3a8b024b26bc0b79a484252e2d95f56372aa7d5c95b872bfa949b26190bd250f6803fccbf986669f1d5a4c3ffc9230c1c395862bd1ef5b657352fddb1e6514fa32ee864d4ef54695238609bf012afada179f44f1efec15334fc8aa4f8d26ab8780da1ef423230aaa3665f317b01ca21f134a11b6a7d7155546c43653f05f589e880d084b22c174545b9450f568dd56b6b9395bfd024a42bf5c1404d12e67803815638a2287927c2cb8e8e313a4c1c31f8bb3bbf9030727d3fbce5a7df4ce9e2b039999280af4a44819e5c540902e07e29f0587aeb22d33ed19a06f6f204f8bcb91f7268a27b9b5b26ce4f5f9ff2b7e6db1e061f291ef3bb011d8f1192f73489c530b0b83409c50b49e7fa8a4c621a490a7b331dee248d722d2c8c5320d9073eb6c2b05f07cf6bf53563dfdaae 0x126d79b3478f462066b0e18cc407c1f84da25c7a3bbf48b8979d86030710e59e318e443fa51da19f2a9ea38683c54a97fa51bf65736f15b8ce18c3b3beede936806b87ddc94ee88090db261f736eb45bab2067e7d1e3b0b61cebad448f0d5da2fd31372e908439b5b7a87a80624ffc4c778f574f27e9ca72cb4134f14e31e6986afe82afeebcf13ac5f1ea8066a5f3e98133490541971c8f554b65a8bd4453095c525e148daaa6b63a02e5976caca88a9e59dc3cfa31c24e29a43d11480f98fd18d0ba2ea6c723bc4491e23f76f1f3fc0cc05bc9088d103f628aebd77f46352b0822c35d058d291029744b2bd72e152dcbb560804d2ae2c89da8beb014a6afd07798365779957c3ed8c742a03e06209a77135389675581f46649066a3c184ebd59488154cd9c50eea5cc08f0f23c32e35ebb6afcd8b5f0a9c91837af8ede8805df86fd604d3e36939697ec010178a7d1861a98c5fed7d2c026ab570bfcd9c99a27b47dc5797e4229b9abf5d68b5a21e81ece05d00457656a207f901bf8d62c485632b76ca130118fbf5875d088a758c90729cc015ab81b5593b3cbeff747d69cfc21356bea6528ec6d3a6a6d4d79b40528bb7c59f192441a3dbd7e878e6dc36e1bf51c6cde8f1193dd920529303a51774fea9d38fa2a9a9ca8 h0 (by decide +kernel)
  have h2 : Nat.Prime 0x1c06f5cd52007e05c6f166b32caad0b60f16f65c4aa6369d92dff325251b870eaed5ac4fbd0686910863d896249a54a8363fa0c7af834908ad74479cfb7d42326d8e3cdb84637050b836ff33d32c8faaf50c5aa1142d1da3e36dab13ae2a064ba6c9b7d828b866c7f1a3eb1ef8c3cdf44a255fa9b0f20aff7b51cd53417277c13817c47e172af85f16506f7c76f820d591543c44145da784647d374a853bc949a7140c329f5337b8e67997ba5feadfa283e646b3eccf4b193cda36f73bbd97ac7ca41a0f1bae084cce78aea3fc4ebca83021c6bfaefe14c28216759c069615e03b06506e9ef3dfa3b1dc5ef5c077a9c6c285d0e8ecd4fadda3d6ae51ebd4aa0ebeadb1cb0c23d8af1f2f20f4ea5fa1262590d8d35fece1816a4eca02d97119475cd603fc7694585f30fc543c227650c6e92db0eb888e53ca03d91a21bca68b891fc0fa8ba33f38b4e96548025ee2ecfa8fe01c976e93b2d509c4c12f5ceb0add7bbbfe1059f60c5b38d211c9a7786536d8d28980fa4f56df9397cff2a0d7cd64c70e9574ef8137dd8f5d7ea272cafae03ecb7edf7d9cddb5c463da80b8a2f55581bec344fde57bdb3645992af543e1f825c8e3166694a1b1317103d0a9d06f608fd9858e3e3d4cca3d717954d2fc577191764736e26eb44f094acd69 := certify 0x9f26652be24ba207a1cf02b02c6174f0d998cb07449ec13421d57a7eb0f83c20d1d529113645278dc9cb7c342bcca2d321de5cc435320267924460852344e1df16d6bf140ff711f50fa46de07b549b91c850f5f70836783d0866838e10afe6a88aa71308ff368e920f6f7606bbc0c77ec0bcecf6612f72c0194dae2753a62a5ca1861e02df20072c7711c000febb4bd547af67755781c7be44352fe542b1178824bf6f43fc0fa6a7bbdbaf7b9948b78351983185693a2d12a0d32179d96fd1ad3f78c8a75793828e5ed1ff3450d924ff7b1c8b913cb616b30285e232b8635720e58faef430233bbde89a4c1e6fd879dc481cfd0711d437977df810cd0f41258fd25397abd8fb89593d0a4bc1b1d8a7adc1c2e99c6be4e73eead8ac333fc048e343661d6e52b4758809c0630154ceba01b06668b99352231521081003479223576b5710ee4ed0f093d75d8461f602a365a5dead354bc0846bfb155e1b3e02ebdbd60785c0a5b73c6c366c52b3998b6e23f020c39cf0a4569597a7795b8a0a1a10098e995eb106276ff626ec39b809403e1c27b9778dd272c95ad3113222ce0db1090a305c170db5106916e6d6a1f57daa7d04f2aac2b789ba2fe3eeaa9f7aa3f4ddb818436a54e0eaf4983765b36dc140cc6b40151370288f649be35 0x12cfa72a279e1bcbddfe88bfc116df8c1a227e099e9b63d8f02109910fe6cbc3d6f6f4bed454bfa5d5ccf22cbcf81c3d774cce2e9b13701970b772905fcee3b0acce78beb710693feb4b082b91958383611321aa8411b8341dfec5cd6d5f598a88c4288ea3cd63cc6a29ca541fa06bdd62b130721037384b7bb49c28a7172faeed191f94a135016e8bf2ec5d514038e0cab4656c55ef8f45e8f69435009be5515ad78d54d1858a513f270361d39e26e6c93bb8ca8f8db45ec498c2ebb891c048c8585b0c25c1da8cfe4902214c691b2079f3df8e5ea86230c8527ee7421298e1040015c0b385b8bc26c67c6f3572d607e41b661879d6d40ebff2705c6d742c6d21677dcd5280aec90d9422602fdab83a0439c7a52ee356dd4ecd1c5179388985697afeb6b557cc2e45b6f58b746a51b62ee5197943cc9faa7514e56eab57efa1009966902cd630b94e27f18d27858ae9ca7a0dcdb8e35450654503e1f2e135666a367119c2a94222f7c6c106d7cce26aaa1a019e72ef7e4b5270868fd4a17a8322f1737a19ae006174f5038fd0fbcb9022c601f3a5c7780e30d4ac35fd18fa531f7796e9e622d697378daf5cb5bda279a76c635c4485680901cf4799418f2682fb2dc23649db89a0437ad1a36191e999ad4ccdca6619baf003d486c1 h1 (by decide +kernel)
  have h3 : Nat.Prime 0xb4d5865b25880e1c0d47d615a80003ccd15f333d9c62e99d7140f2ff172a5ac8a3dbc29ba0c7c5276ee69b55489d439c2bb84bc1b3f46c2e3d88a1f824ffffa676adfdb786704890c77a545a249160db53c01c1590ba516046e93c906436c48b875b3c2eed473aa3299d928b5ea4f56ba08fa078509bc726c16edceb9ee2eb1c4a8715b95e422ef11eecad39ca67d5758583c3316f78fe50ad0f89c8cf9fadabb741d0ed74cc0123fe07e20f315360b6c3d039096fb8bff68f889f29ef53364796581ae49fa3412c742256282bef12aa984145a50db4f9f8b62fa206d7dcc89838452edfa492d5dee018af2ed437f43db0797be1b5a70b70559b15f78ef5212dad7f759f7dc1a7f5d4f7c09739e41c59cd955b4d8e58033c2346af63d408b0ebc91f5c6399d6641a40269d7f9e1f396e72660fa4fc488e0aa0dc5add1f0de2603eda22d3b1f0c7bf87024d64fa0e49e323f44e2ebe42db3eabc4e37cde95aa7cbbe3ec22a6530482f7005a979ce73ba7685e6852ef15193d7fc3d5306c1258b56d429f7e46aca766473c0e328db66ec741e62cbb5886de669693b67d31b04510821a8954060b43fcedc0d75f7fc5fc0891cc1f48d76f9d5db64cf527a57cae87586e53c2a23afcf7c8ba52a41ddf03d6933e5da8f08e3768ad68e93f88257 := certify 0x878eefe108f55d2e3a07eb9aa8ac47fbe43890f1711f8f6dd7d15e0861ea0d62388047f8c51de793a4f92b3031fb87e7b5f0a18fd4332ad95b3583e1aef92e5cb824ffd70bcbb5a746b7f1aef5d4e4820407123fa201cd0ab4edd857b60aa7fbf6bf23a104bf7e210bb6498f4731582658d7b96b3695cde6dee73ec044ad15ede2480e988e5c8ae5f2647938b916179abbef2e103c908755f5587ce401cbc40e8ccfac5fcfef872f2ba22409126ab4b1a239133b34c06b07ac5c6c68e46a26f8fcda2130590e6f1dc6159a45406f182db05eea0b66491dde236f980fbb9412e4461a6787d84da61fab5f76e24d8f9e7cd80be1008fa3e302a11fd1ea357b29dfdb0e18d6e91d3a2b40b9fdbc4855cec055cdecfa0f2b95c5551135b473854182957d01dd7b055c86dd3b0468cc151eb3e7bffe32bec7f98df1f62e0308a3df371ffb19bdc52289a8aa9ef06f2d2ba55d2f183b334573c3b3b58dcfdfeaf47d57a72df085fe9b180c43b4ec9a04b9f107e983918aa05279046e3c1613853af064babe87280c859911119fd82f2b0036c90056c313d5c3fa245b54375699c99b1710a28a10347b9ded60897c385893d11b44f70e9216db2b2a8556825e943ab2ccdf98102771c23665701fa16dd92823f7692637a2d8852444f79e4428b10ec 0x5bbfff861c397d3cad25acb253bda0f9ac8781dc15322a1ee9cbe305d4f528d4550729edbd4e391cb10e86b66b4fb11dd90e4b082abb30e669dc8f5caeffc006a08b2fdb8482c2598282089b4ac11fd08f5d6ae4b9c649ae8aed53c1145bc849a1da95a6645d5434d714b4d50f37b8f650ad0fdfa13c590350c805ce8ef64af4daf4cf1e62ff7783e354c118eca984d6d3483cca2df443b2b8be7f05d4a9629f21a3660ec26c9ee7a92d99529e6062cdd4c032bc0437a76e9063b0c5bd094a2743827ff9dcb3dc3148f6f8d9fdd80bc556a0eece4bc9c2e71be30c03292e0df55fa0718af42bedd02ad4c0918075689fe4bde384ccd047c4537ea24fafdfa173d758a66a62fa72994a2b735073deba1cbdd43dd37e8b641d6ec918ea59fccb3aef42a6c3f43bed1037798951824fd0701ba1806b39a2f4f3554ee8e409107515ca7461804670b31f4130841d620a6d6bbc69f917b06f6fa637067bfa2dd430892227ae6c21f9a7678ebaf8c767a9679f0f29a141df522a5cfd2804964a5601d15544e8ccdf7cde205d216fb334af83eec05b444b5cf6b9093d5db2715c62c4d954e236270012568eecd30e8b4cb18b0535f77116d41d706780d0d57548bd092acf9c4d7b20d6637afa8ef0545d0330705ed6e1c4932e239de1b02f106f800 h2 (by decide +kernel)
  have h4 : Nat.Prime 0x9c617c3ae225ed2d6a942789443cf7221f1c43ef500d0ab50cac1b4aa01d0ce83d3df56e1a8975fe878f6f1e434ef5991abc17719dca8085c32f22f07ef77f16944179315043665c4b7c0299c1ec0dd5a56927256d09ab8c8770257e0c0cb3919622df1a608b8ec67d23514b2f33ca71754f1659a3637bd4698134dfab5191ccc3dda206a9ee0ea0ddef723a5fc027994af4d1c146c421d617e8123cbdae54d97fa515d337211389f6b36abb070ec015324eef61e1fc4412ccfc69e110ac4bcca53f535c66c945dac6722ae3fcaf522c9fb30525df62c3136dc8f5f9bb1de909afdcee23ac801759aa7ec7f09639afac860adb5963dbb4cb6856ac88ef1685089c1205d8e16bd5f303023ef08609acf75d96216e2e4863879587d6635fce8c131f1407adefaa85467d0cb5baa0a0c7cd6f89a54c1953e0de780dc435e77e2017490dd08103b58adb0792744e7083b81db584b73b2d7b361ea9fa2b5738f7dae43b100973a605c4b1bbbc6c1e9b0f9472230efdb79397407f1f78c527317f7a33dee6d73fe58ccb3bf3cc16bc58c87d777f6e525e1f4625660b35f144b0c8200f105262c5c0a6171cd6efaa22e69f8fea201ea7d043661068d421066a2cf0ca5ce71265d0f62f6650301d14000f4e14ba668aa1ca559ea24b759f310e7cebff2c2ba574c77 := certify 0x4db4b60ff13417184f2854dfbeeccad7443048421fdae075342850e884ccb0dbf30d1fade34130e1e08c8f6057065180a7cefc47c1f862d513206726e24026681ad781b2a1d3d406197e540a57a609377168e25d59fd555c67f80996d9f32cf48ea602be5450ee4467da7404d8d713243a70446a9dc8336d55b376c8dad9d8e011adac924f0fe9d5d0e0436e7cb99fbeb8bd5df0fedb406175b36412fd04da1b4301ff8c05a4843b45003d98f24b9dcc88f90ce242f9ddcae132f4a421f79ac843ecad9ecbe3b7f28c0e423f59ab7e491226a5c965eb14561b24025022cd9ae80b8ff939afbbe8dac79e279782f11b74db22fc5bcd12648534cd601699a9d63bfcffd2321d6dbe939512d970e82a7812c045442d90349148ad8a53f4d8b96a398b967ea1d85326f9d606d5dfeebd85d234adf02f7ac192866d23f0f308fdf0ec6bff718074ab70abf10f010ead35b23366795650cfcee4c5a7ba5b64ba3538495a5d73af999ce05bb8a83b8004fd4913f1f3ffa0b85d5ec8b160f53cc26c8abcb6e3da3b810544e5c8255b808bc1de1089b15a2ab4dcec8c167fdd1356d9f7827a0832eb8184737f9468f219a3392c9244533a14e38f38fb757d780e5530dce5109701a550180a40364d8cbe1e26e02c0b7d9be5cb29e08858f1793706f3a6380b7395b92 0x672c010c64cd869a1ec74d6540bf82dae0cf7f219f0f890b878e9f5453c217337d4a58cfa1b96c0481bde5272db7cee75de14fea0253a874cf0fa165817401376f90c7c804ac8911f463f35e21020e14daa109882b33325629f8569deb51faf4dc98fc1f2a61da77b49961d91a0dcc9be9f2510b44d655add00e7eb6fc568e204fafa9cf059f033982601924957707c687571ff85654022d1c9ff64b8e3907575fa74c49c6883d2aada1c1309c49a1d1f36545fe0ce652691064cc9e43095080ddd98815376bc96f60a0d8dca8b2cb59eb025a23c250e4c3b3e6134892dafef36b67a4e76f09ef8405c9f3ea4a8a73e240d8a811be3d4f8cf08cba091c2e95843f003872529a5d8ed1a35f16e0919233fde1e10723c10e5b4a2fc1aa2675d3d2fe827a6ab126c3b925093ee3e2297858ba9361213612857da1f40e53aea8dc970f9f69a71ad54cd5c4af0ea3fc4daba35a574fe1176a4ab28b61f7c9e0d49d0b7b666dac54cd1778676744f18823aaf9b20c20b750b4a33ce1cbb5a62a00e8212abab7922b0abcec4eda738bf944fc60d0ba22a2b36617df62f57e63f11f7b1bdfdea01d7093614682cbe1457b0ce064314464f959edb6f4cb18e37c3c7878cf4130d626442f0af324285b03fa19e567875f296a185c4fc67190a87fdfd9de6064875330b h3 (by decide +kernel)
  exact certify 0x2797894fde587e6c465cdfd1e3da9190db8a660d3798477056ba6044f504f5525fe13d1cf2ed6afba073118fb662fce62798e7ba7b03af23fb4cec606487d835260081ac537407ea96ddd6d9d43bacde80c2ba22a2ea17ba3b9c253291e216c24919a43ed13f71ebb10daa39fb5652b0cbdc9b2f8c1c06e6089cd8bbd356afb71f977b4d51a57ed732b984c2c282b1767de6427e07f339ac91930b3a8e728412e8a227458755ed6583504e4d423cd1db87c44be7a1bfbeb1c52e6ec9dec46a5fd3f870f6948a8680124842e8d4d6e7d36be75d1cdf1e309888f7081f1b4d2c03ca237dcb18b65985e389eb8ee71b29cfac3a87419cbb89806a4fc506ca599d7fdf9c262b04390c435dee10a2fe80f60b1fa544e374f8e1a9fc473dd8f88ce2cff59ade8ab029e8fc33b600d27f96cd1dc158d2724a71359cd40afb91cf3d2f9d439ee9b8eba356338d1e7bcc0b541c194a02f2289432c266660a2af1db08f29abbdc5a9e9f73f097cb7c49361f713f910c4d740935e57e86599531817ca180af98307c8008756a3e000b0efc31bdd0575417e76b9eb4552c22c459c43a0c11a33ec41f9d612e6c194526f2fcbb0c397560760f52f2fcb09243f80b0c8e4652230630c40e2805d650d9d6658cd47f30ee9f7bc6ec2aec6555249838c3e107e3d27dcb591c24db2d529 0x198e06752474756efff3c8f0499c592afb9b735e092ae502e15e58f48c9068a9e7f3935981ca31da988de98c22984c33be0012b88d1a1f1b10007203dfb4cbc0a05bb90969a3bbe42f38686aadc166040a7de78c973203475071ccc996b82660c17c0e2c49ebb8659c90330a541385d95ec91906261135ef7603bba503736b5398a856c694e1c0463015fc3fbd3bac924722363375adcd0dafbe401a61e26c3966a78b511ecec5823fcdb3556200b889943542c518948b893f7a5ea329eabfb8e1de8d96ff690f606fa382a2edf2a969bd94dc8c830a3d66d910ca08a08c4b83123eaef1b7fe116228713252f7503f433faab1885fd7f076f184eaa527231c8d5084c2a87053091f2be96667c93c083545db2e4d769d77ce6f6a2c5b514c9433af0b51893dce9ba6f488824756e59947b3aa1376387f049582b0ccf0f5d7572cc4859db506773be1fbd753b1d5ea06bfbb68e22938581adc409740623152bf129aea06cbac2f1f1f1e5a75d3f1216f4272a705a3fa2fbd2b02bafd97b9bad0ab1a028e24997b37fb26e454437db5da16282a7343f39518de5421594e3acf06b9d592cd347ef5a514fd9ec267ab2d11d798f3d9f160273d01430129975b76726798551b84bdae05df21f9c632046e9a8cc2b8972894a0386fe662999c37a854cfa7a270a10ce47179f h4 (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip32 : ∀ i < 32,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 0 32 (by omega) ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 6, 105652926925886, 6, 278, 0, 6, 14, 0, 6, 0, 0, 0, 26, 10, 998, 34, 554, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip64 : ∀ i < 64,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 32 32 pSkip32 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 6, 74, 0, 6, 22, 6, 0, 0, 0, 14, 0, 0, 0, 0, 886, 10, 34, 0, 5, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip96 : ∀ i < 96,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 64 32 pSkip64 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 74, 0, 0, 0, 0, 6, 38, 0, 0, 6, 0, 10, 26, 34, 0, 46, 0, 0, 0, 6, 14, 0, 6, 0, 122, 0, 14, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip128 : ∀ i < 128,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 96 32 pSkip96 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 0, 0, 0, 326, 6, 0, 10, 0, 14, 6, 0, 34, 10, 5, 26, 218, 0, 0, 0, 0, 10, 14, 0, 0, 22, 0, 106, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip160 : ∀ i < 160,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 128 32 pSkip128 ?_
  exact PrefixCertificate.compact_block (ws := [14, 3956550004798, 0, 0, 3051934, 0, 226, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 10, 0, 456914, 6, 14, 6, 0, 6417694, 0, 22, 6, 0, 10, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip192 : ∀ i < 192,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 160 32 pSkip160 ?_
  exact PrefixCertificate.compact_block (ws := [22, 0, 6, 514, 0, 0, 6, 22, 0, 6, 358, 6, 898, 6, 166, 0, 6, 0, 14, 0, 10, 6, 0, 0, 5342, 0, 0, 6, 0, 0, 46, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip224 : ∀ i < 224,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 192 32 pSkip192 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 8786776538, 0, 1415146, 6, 0, 0, 14, 0, 6, 82, 0, 6, 34, 0, 6, 0, 38, 0, 0, 0, 914, 0, 0, 0, 6, 302, 6, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip256 : ∀ i < 256,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 224 32 pSkip224 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 0, 0, 10, 6, 0, 5, 0, 0, 0, 26, 6, 10, 6, 541402, 6, 0, 10, 0, 0, 0, 0, 1538, 34, 14, 0, 0, 10, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip288 : ∀ i < 288,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 256 32 pSkip256 ?_
  exact PrefixCertificate.compact_block (ws := [2638, 6, 14, 6, 58, 0, 6, 0, 0, 0, 134, 163209180146, 0, 14, 6, 0, 74, 58, 0, 10, 0, 0, 0, 6, 0, 22, 0, 106, 0, 0, 6, 10]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip320 : ∀ i < 320,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 288 32 pSkip288 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 10, 6, 0, 58, 0, 0, 2258, 0, 0, 0, 10, 0, 6, 10, 0, 6, 0, 0, 0, 10, 1502, 0, 0, 1762, 106, 16792882, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip352 : ∀ i < 352,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 320 32 pSkip320 ?_
  exact PrefixCertificate.compact_block (ws := [10, 5, 0, 38, 6, 0, 22, 0, 5, 0, 6, 0, 38, 30802, 0, 14, 0, 6, 454, 0, 6, 46, 0, 6, 430966, 0, 0, 6, 362, 6, 0, 22]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip384 : ∀ i < 384,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 352 32 pSkip352 ?_
  exact PrefixCertificate.compact_block (ws := [206, 10, 26, 0, 0, 36826, 0, 0, 0, 0, 0, 0, 214651260482, 94, 0, 0, 0, 0, 26, 0, 10, 0, 6, 0, 0, 10, 0, 0, 6, 0, 0, 106]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip416 : ∀ i < 416,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 384 32 pSkip384 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 0, 0, 0, 0, 0, 0, 49354, 0, 58, 6, 0, 10, 34, 0, 0, 1013707076806, 0, 14, 6, 0, 0, 46, 0, 6, 0, 0, 0, 5, 46, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip448 : ∀ i < 448,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 416 32 pSkip416 ?_
  exact PrefixCertificate.compact_block (ws := [5, 0, 6, 0, 0, 22, 6, 0, 334, 0, 0, 0, 10, 6, 514, 6, 10, 6, 58, 6, 0, 10, 318595226, 0, 0, 218, 0, 0, 0, 0, 0, 14]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip480 : ∀ i < 480,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 448 32 pSkip448 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 134, 38, 0, 1538, 6, 10, 0, 6, 0, 10, 0, 26, 6, 0, 14, 0, 10, 0, 6, 10, 6, 134, 0, 0, 6, 0, 0, 15816166, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip512 : ∀ i < 512,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 480 32 pSkip480 ?_
  exact PrefixCertificate.compact_block (ws := [4946, 6, 758, 0, 0, 6, 314, 6, 0, 0, 0, 82, 0, 0, 0, 0, 38, 454, 0, 10, 6, 794, 0, 6, 0, 3098, 0, 1992922474, 0, 6, 0, 1382]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip544 : ∀ i < 544,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 512 32 pSkip512 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 194, 0, 0, 0, 82, 0, 6, 62, 6, 0, 14, 10, 0, 254, 6, 0, 34, 0, 10, 0, 6, 0, 0, 10, 0, 0, 6, 34, 6, 82]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip576 : ∀ i < 576,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 544 32 pSkip544 ?_
  exact PrefixCertificate.compact_block (ws := [6, 14, 0, 0, 0, 6, 5, 0, 0, 0, 6, 10, 0, 6, 10, 6, 46, 0, 0, 6, 26, 0, 0, 0, 6, 0, 22, 5, 0, 10, 6, 82]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip608 : ∀ i < 608,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 576 32 pSkip576 ?_
  exact PrefixCertificate.compact_block (ws := [6, 10, 0, 6, 10, 0, 0, 6, 0, 0, 5878, 6, 26, 6, 134, 6, 0, 62, 0, 458, 6, 0, 2046981982, 0, 5, 0, 6, 0, 713866, 0, 0, 202]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip640 : ∀ i < 640,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 608 32 pSkip608 ?_
  exact PrefixCertificate.compact_block (ws := [10, 58, 1273462, 0, 38, 6, 10, 0, 0, 0, 6, 0, 0, 0, 14, 3134, 10, 14, 0, 34, 0, 6, 0, 0, 14, 6, 0, 0, 146, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip672 : ∀ i < 672,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 640 32 pSkip640 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 6, 10, 0, 0, 6, 0, 5, 0, 0, 5, 0, 0, 22, 0, 10, 6, 94, 0, 0, 6, 0, 0, 0, 0, 174266, 0, 6, 26, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip704 : ∀ i < 704,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 672 32 pSkip672 ?_
  exact PrefixCertificate.compact_block (ws := [6, 11294, 6, 0, 23974, 0, 10, 0, 0, 0, 0, 0, 0, 0, 6, 0, 62, 0, 26, 0, 6, 0, 0, 0, 0, 5, 6, 10, 6, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip736 : ∀ i < 736,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 704 32 pSkip704 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 7694, 0, 6, 0, 62, 0, 0, 38, 122, 26, 10, 0, 0, 0, 34, 6, 0, 38, 14, 82, 10, 14, 0, 62, 0, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip768 : ∀ i < 768,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 736 32 pSkip736 ?_
  exact PrefixCertificate.compact_block (ws := [6, 734, 0, 6, 0, 14, 194, 10, 0, 0, 14, 0, 26, 6, 0, 10, 20282, 0, 0, 1514, 0, 22, 0, 0, 6, 10, 0, 6, 10, 0, 6, 10]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip800 : ∀ i < 800,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 768 32 pSkip768 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 0, 6, 10, 0, 0, 6, 4934, 6, 0, 662, 0, 10, 0, 6, 10, 0, 0, 0, 6, 2386, 0, 6, 0, 0, 0, 0, 38, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip832 : ∀ i < 832,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 800 32 pSkip800 ?_
  exact PrefixCertificate.compact_block (ws := [0, 10, 86, 0, 554, 0, 6, 5, 6, 10, 0, 0, 0, 0, 0, 6, 0, 10, 226, 0, 0, 0, 0, 0, 0, 19597439354, 0, 0, 274, 14, 0, 34]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip864 : ∀ i < 864,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 832 32 pSkip832 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 10, 0, 5, 0, 0, 6, 0, 0, 14, 0, 6, 0, 142, 14, 0, 0, 0, 0, 0, 10, 0, 0, 6, 118, 6, 2942, 0, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip896 : ∀ i < 896,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 864 32 pSkip864 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 38, 10, 0, 26, 0, 0, 6, 14, 6, 22, 0, 0, 0, 0, 0, 0, 6, 34, 0, 0, 6, 0, 33262, 0, 0, 0, 82, 6, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip928 : ∀ i < 928,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 896 32 pSkip896 ?_
  exact PrefixCertificate.compact_block (ws := [10, 6, 62, 0, 0, 6, 0, 14, 0, 0, 166, 74, 226, 10, 0, 0, 106, 0, 0, 0, 157882, 0, 6, 0, 0, 0, 0, 62, 6, 0, 586, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip960 : ∀ i < 960,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 928 32 pSkip928 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 621142, 0, 6, 0, 0, 14, 0, 6, 26, 0, 0, 0, 6, 82, 0, 6, 14, 0, 6, 0, 22, 14, 38, 10, 14, 0, 0, 6914]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip992 : ∀ i < 992,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 960 32 pSkip960 ?_
  exact PrefixCertificate.compact_block (ws := [314, 0, 0, 0, 0, 0, 26, 6, 10, 0, 0, 6, 26, 0, 0, 6, 1354, 0, 0, 0, 0, 0, 6, 18698, 6, 0, 94, 0, 14, 6, 0, 542]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1024 : ∀ i < 1024,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 992 32 pSkip992 ?_
  exact PrefixCertificate.compact_block (ws := [82, 38, 10, 0, 0, 0, 26, 6, 0, 398, 5582, 5, 10, 0, 214, 6, 0, 82, 10, 634, 4822, 0, 22, 6, 0, 10, 0, 22, 0, 6, 14, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1056 : ∀ i < 1056,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1024 32 pSkip1024 ?_
  exact PrefixCertificate.compact_block (ws := [6, 106, 0, 0, 6, 0, 10, 64612086142, 22, 14, 10, 62, 14, 34, 10, 14, 0, 0, 62, 1837289400328882, 0, 0, 0, 106, 6, 94, 0, 0, 6, 517102, 6, 16922]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1088 : ∀ i < 1088,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1056 32 pSkip1056 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 6, 2182, 6, 0, 34, 0, 0, 0, 14, 6, 58, 6, 0, 0, 0, 1286, 8038, 14, 22, 0, 0, 0, 26, 0, 0, 6, 0, 118, 142]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1120 : ∀ i < 1120,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1088 32 pSkip1088 ?_
  exact PrefixCertificate.compact_block (ws := [58, 0, 0, 0, 10, 6, 0, 0, 279842, 6, 0, 1006, 0, 34, 6, 10, 6, 0, 14, 94, 86, 0, 14, 6, 0, 278, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1152 : ∀ i < 1152,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1120 32 pSkip1120 ?_
  exact PrefixCertificate.compact_block (ws := [0, 298, 6, 0, 223642, 0, 0, 166, 382, 5, 22, 0, 0, 0, 46, 0, 6, 0, 5, 0, 74, 0, 6, 0, 13201777001674, 0, 5, 6, 10, 0, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1184 : ∀ i < 1184,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1152 32 pSkip1152 ?_
  exact PrefixCertificate.compact_block (ws := [14, 6, 5, 6, 26, 6, 0, 14, 0, 0, 0, 0, 10, 1171147234, 0, 0, 5, 14, 0, 5, 0, 0, 6, 34, 0, 6, 14, 6, 0, 10, 2654, 34]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1216 : ∀ i < 1216,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1184 32 pSkip1184 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 5, 0, 10, 0, 0, 0, 0, 0, 6, 0, 10, 1325269891559374, 0, 0, 0, 147566, 6, 0, 0, 0, 0, 206, 0, 0, 6, 595066, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1248 : ∀ i < 1248,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1216 32 pSkip1216 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 6, 5, 0, 0, 6, 0, 0, 142, 0, 6, 0, 386, 58, 10, 278, 0, 0, 0, 22, 6, 0, 134, 0, 10, 0, 6, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1280 : ∀ i < 1280,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1248 32 pSkip1248 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 10, 0, 46, 0, 6, 0, 0, 26, 0, 6, 532222, 0, 0, 0, 6, 757898, 6, 14, 6, 0, 0, 46, 6, 0, 10, 0, 358, 6, 14, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1312 : ∀ i < 1312,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1280 32 pSkip1280 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 3725513968519418, 14, 22, 10, 0, 0, 0, 0, 14, 82, 0, 1966, 6, 10, 6, 0, 94, 734, 62, 0, 254, 6, 14, 0, 0, 0, 6, 118, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1344 : ∀ i < 1344,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1312 32 pSkip1312 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 10, 0, 0, 0, 0, 62, 14, 0, 0, 146, 74, 0, 0, 0, 0, 82, 0, 0, 2542823398, 10, 5, 0, 0, 0, 0, 0, 778, 6, 34]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1376 : ∀ i < 1376,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1344 32 pSkip1344 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 22, 0, 1094, 6, 14, 6, 0, 0, 8750310082, 6, 206, 0, 0, 6, 382, 0, 6, 14, 6, 358, 6, 22, 6, 0, 14, 0, 10, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1408 : ∀ i < 1408,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1376 32 pSkip1376 ?_
  exact PrefixCertificate.compact_block (ws := [6, 122, 6, 0, 58, 14, 26, 0, 0, 10, 0, 38, 6, 0, 9187911374, 0, 0, 10, 0, 0, 0, 2342, 6, 698, 0, 0, 0, 6, 26, 0, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1440 : ∀ i < 1440,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1408 32 pSkip1408 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 58, 0, 0, 14, 10, 0, 0, 298, 154479862, 10, 0, 0, 26, 58, 10, 86, 22, 0, 2078, 0, 0, 6, 74, 6, 0, 14, 94, 0, 1326334]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1472 : ∀ i < 1472,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1440 32 pSkip1440 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 0, 202, 6, 542, 6, 1346859168794, 0, 6, 0, 0, 0, 146, 10, 46, 932942026, 0, 0, 13346, 0, 0, 22, 10, 0, 0, 1358558, 0, 0, 913474, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1504 : ∀ i < 1504,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1472 32 pSkip1472 ?_
  exact PrefixCertificate.compact_block (ws := [34, 6, 22, 0, 6, 0, 0, 14, 6, 10, 6, 38, 6, 0, 0, 0, 0, 10, 0, 6, 0, 10, 0, 14, 6, 0, 0, 0, 5, 0, 0, 14]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1536 : ∀ i < 1536,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1504 32 pSkip1504 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 10, 19321154, 0, 0, 482, 0, 0, 0, 0, 0, 166, 6, 462127259879267782, 6, 146, 6, 34, 0, 6, 94, 0, 6, 26, 6, 0, 0, 106, 0, 6, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1568 : ∀ i < 1568,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1536 32 pSkip1536 ?_
  exact PrefixCertificate.compact_block (ws := [158, 0, 4326226, 0, 0, 0, 0, 6, 10, 6, 62, 6, 10, 0, 0, 6, 0, 0, 0, 0, 86, 6, 14, 6, 53422, 6, 5, 0, 0, 6, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1600 : ∀ i < 1600,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1568 32 pSkip1568 ?_
  exact PrefixCertificate.compact_block (ws := [0, 16466, 10, 0, 26, 6, 5961842, 6, 0, 0, 0, 14, 0, 0, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 202, 0, 0, 6, 0, 13606]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1632 : ∀ i < 1632,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1600 32 pSkip1600 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 10, 0, 46, 0, 0, 6, 0, 0, 0, 0, 74, 6, 0, 0, 0, 5, 5, 0, 142, 0, 6, 0, 34, 1042, 10, 0, 138101365562, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1664 : ∀ i < 1664,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1632 32 pSkip1632 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 2289601697426, 14, 8674, 0, 0, 142, 10, 240249722, 0, 0, 302, 0, 0, 2264130034, 5, 0, 14, 6, 10, 0, 6, 0, 0, 0, 10, 0, 0, 6434, 5, 10]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1696 : ∀ i < 1696,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1664 32 pSkip1664 ?_
  exact PrefixCertificate.compact_block (ws := [0, 13870637342, 6, 0, 5, 0, 0, 0, 0, 0, 10, 0, 6, 10, 0, 0, 0, 6, 0, 0, 0, 142, 0, 5, 0, 6, 0, 0, 0, 5, 0, 74]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1728 : ∀ i < 1728,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1696 32 pSkip1696 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 6, 10, 6, 14, 6, 0, 10, 166, 446, 0, 0, 218, 14, 0, 1524818, 6, 0, 0, 0, 0, 26, 6, 0, 0, 11128538, 6, 10, 6, 30142438786, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1760 : ∀ i < 1760,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1728 32 pSkip1728 ?_
  exact PrefixCertificate.compact_block (ws := [6, 446, 6, 0, 14, 10, 0, 0, 0, 22, 6, 4185877859102, 0, 0, 6, 10, 0, 0, 0, 6, 886, 0, 0, 6, 10, 6, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1792 : ∀ i < 1792,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1760 32 pSkip1760 ?_
  exact PrefixCertificate.compact_block (ws := [586, 0, 6, 429878294, 6, 0, 0, 14, 6, 158, 0, 6, 0, 22, 0, 38, 0, 6, 26, 6, 0, 10, 0, 38146, 6, 18592642, 6, 38, 0, 6, 0, 82]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1824 : ∀ i < 1824,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1792 32 pSkip1792 ?_
  exact PrefixCertificate.compact_block (ws := [10, 0, 51178538, 0, 0, 6, 22, 6, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 6, 5, 0, 0, 6, 0, 62126, 10, 0, 0, 0, 5, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1856 : ∀ i < 1856,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1824 32 pSkip1824 ?_
  exact PrefixCertificate.compact_block (ws := [1724164462334, 6, 10, 0, 6, 10, 6, 0, 0, 278, 0, 6, 0, 1522, 838, 14, 0, 0, 10, 142, 0, 0, 22, 0, 1094, 6, 0, 38, 8818, 54854, 0, 10]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1888 : ∀ i < 1888,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1856 32 pSkip1856 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 0, 10, 6, 62, 6, 10, 6, 0, 5, 14, 34, 914, 0, 0, 0, 0, 14, 0, 26, 6, 0, 0, 0, 0, 0, 0, 0, 38, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1920 : ∀ i < 1920,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1888 32 pSkip1888 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 82, 0, 6, 5, 6, 0, 0, 0, 22, 278, 0, 0, 0, 0, 5, 10, 14, 22, 38, 10, 26, 292706614, 14, 10, 2459822, 14, 58, 0, 10, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1952 : ∀ i < 1952,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1920 32 pSkip1920 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 26, 0, 6, 85502, 0, 6, 90854, 0, 0, 6, 10, 0, 6, 0, 0, 10, 0, 6, 0, 0, 0, 10, 0, 22, 0, 0, 0, 6, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip1984 : ∀ i < 1984,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1952 32 pSkip1952 ?_
  exact PrefixCertificate.compact_block (ws := [0, 208942, 0, 326, 0, 0, 6, 0, 5, 11338, 0, 38, 0, 0, 6, 14, 0, 0, 0, 0, 0, 6, 0, 0, 0, 58, 34, 6074, 10, 23257776691487482, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip2016 : ∀ i < 2016,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 1984 32 pSkip1984 ?_
  exact PrefixCertificate.compact_block (ws := [0, 38, 6, 0, 22, 0, 0, 10, 0, 0, 0, 0, 0, 26, 0, 0, 6, 0, 82, 0, 10, 0, 0, 0, 0, 0, 0, 6, 5, 6, 0, 14]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip2048 : ∀ i < 2048,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 2016 32 pSkip2016 ?_
  exact PrefixCertificate.compact_block (ws := [10, 22, 0, 0, 14, 118, 4874, 10, 22, 0, 6322586, 6, 0, 5498, 0, 14, 6, 22, 6, 46, 0, 0, 0, 0, 6, 0, 982, 0, 46, 6, 14, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip2080 : ∀ i < 2080,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 2048 32 pSkip2048 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 6, 0, 0, 0, 0, 34, 6, 0, 196413902, 0, 0, 86, 0, 5, 0, 0, 6, 10, 0, 0, 0, 0, 6, 34, 0, 6, 24818424094, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pSkip2086 : ∀ i < 2086,
    ¬ (((p ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((p ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (p ^ 2 - 1) 2080 6 pSkip2080 ?_
  exact PrefixCertificate.compact_block (ws := [0, 5, 10, 146, 0, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip32 : ∀ i < 32,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 0 32 (by omega) ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 6, 14, 0, 6, 2098, 6, 10, 0, 6, 10, 6, 202, 0, 6, 0, 0, 3062, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip64 : ∀ i < 64,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 32 32 qSkip32 ?_
  exact PrefixCertificate.compact_block (ws := [0, 202, 334, 14, 0, 0, 10, 838, 137727137854, 314, 0, 10, 0, 6, 0, 10, 0, 132214, 0, 6, 0, 0, 0, 394, 22, 0, 0, 298, 0, 10, 6, 46]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip96 : ∀ i < 96,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 64 32 qSkip64 ?_
  exact PrefixCertificate.compact_block (ws := [6, 10, 0, 6, 10, 6, 38, 6, 10, 6, 478, 0, 6, 14, 0, 0, 0, 0, 6, 0, 0, 0, 92693786, 0, 49189337546, 0, 0, 0, 6, 10, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip128 : ∀ i < 128,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 96 32 qSkip96 ?_
  exact PrefixCertificate.compact_block (ws := [6, 12685152855142, 0, 6, 14, 0, 6, 0, 0, 26, 0, 0, 0, 6, 0, 166, 10, 0, 10944028258, 0, 6, 0, 0, 0, 14, 34, 146, 0, 0, 0, 0, 14]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip160 : ∀ i < 160,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 128 32 qSkip128 ?_
  exact PrefixCertificate.compact_block (ws := [5, 0, 58, 6, 0, 94, 0, 14, 0, 0, 6, 10562918, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 5, 0, 0, 0, 178, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip192 : ∀ i < 192,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 160 32 qSkip160 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 58, 10, 0, 327025987306, 6, 5, 6, 74, 6, 0, 7834, 10, 0, 34, 0, 6, 0, 14, 10, 58, 0, 0, 0, 0, 14, 0, 0, 0, 0, 1622]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip224 : ∀ i < 224,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 192 32 qSkip192 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 10, 5102, 26, 0, 4162, 0, 6, 9634, 6, 26, 6, 122, 6, 5, 0, 0, 0, 6, 10, 0, 0, 0, 0, 0, 6, 10, 0, 6, 0, 10]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip256 : ∀ i < 256,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 224 32 qSkip224 ?_
  exact PrefixCertificate.compact_block (ws := [14, 898, 0, 0, 0, 0, 549034, 10, 94, 0, 0, 0, 0, 3518, 0, 0, 0, 0, 0, 0, 82, 0, 0, 34, 10, 14, 5, 0, 26, 6, 0, 10]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip288 : ∀ i < 288,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 256 32 qSkip256 ?_
  exact PrefixCertificate.compact_block (ws := [0, 14, 6, 0, 0, 62182, 0, 0, 0, 0, 6, 0, 0, 10, 6, 5, 6, 10, 0, 6, 10, 6, 0, 0, 0, 0, 22, 0, 6, 0, 326, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip320 : ∀ i < 320,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 288 32 qSkip288 ?_
  exact PrefixCertificate.compact_block (ws := [1438, 0, 0, 6, 0, 5, 0, 14, 6, 0, 226, 67839238, 0, 4106, 0, 0, 0, 6, 0, 0, 26, 6, 46, 6, 94, 0, 0, 6, 223369689098, 0, 6, 76888814]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip352 : ∀ i < 352,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 320 32 qSkip320 ?_
  exact PrefixCertificate.compact_block (ws := [6, 34, 6, 0, 214, 26, 10, 0, 158265571436842, 6, 0, 0, 0, 0, 0, 0, 14, 0, 0, 6, 2498, 0, 6, 26, 0, 6, 34, 0, 6, 982, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip384 : ∀ i < 384,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 352 32 qSkip352 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 14, 758, 10, 14, 0, 22, 6, 142, 0, 0, 0, 0, 6, 14671633903118, 6, 0, 26, 262, 0, 14, 0, 6, 0, 34, 0, 0, 0, 0, 14]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip416 : ∀ i < 416,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 384 32 qSkip384 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 10, 0, 34, 0, 6, 134, 0, 6, 14, 0, 6, 0, 0, 1454, 6, 0, 26, 14, 0, 10, 6, 82830688834, 0, 0, 0, 6, 122, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip448 : ∀ i < 448,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 416 32 qSkip416 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 7002194, 0, 0, 0, 0, 26, 0, 0, 166, 18031789822, 0, 0, 0, 58, 6, 0, 10, 14, 142, 3254, 0, 0, 10, 5, 2594, 14, 10, 22, 14, 338580754]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip480 : ∀ i < 480,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 448 32 qSkip448 ?_
  exact PrefixCertificate.compact_block (ws := [0, 10, 6, 0, 0, 22, 0, 6, 5, 6, 0, 5, 0, 5, 6, 38, 0, 0, 0, 0, 0, 0, 0, 0, 6, 14, 6, 106, 0, 6, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip512 : ∀ i < 512,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 480 32 qSkip480 ?_
  exact PrefixCertificate.compact_block (ws := [0, 22, 0, 10, 6, 626, 6, 0, 10, 5, 38, 22, 0, 10, 0, 0, 6, 0, 5, 0, 22, 6, 0, 0, 0, 10, 134, 22, 0, 0, 0, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip544 : ∀ i < 544,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 512 32 qSkip512 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 34, 127522, 0, 0, 0, 22, 6, 0, 0, 0, 10, 0, 303538, 6, 24298, 0, 0, 6, 0, 0, 0, 0, 0, 22, 0, 0, 0, 5, 6, 10]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip576 : ∀ i < 576,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 544 32 qSkip544 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 0, 14, 0, 6, 0, 302, 0, 14, 0, 6, 0, 1594, 0, 14, 6, 0, 0, 83518349674579044418, 6, 6778, 0, 0, 0, 6, 0, 0, 146, 6, 0, 26]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip608 : ∀ i < 608,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 576 32 qSkip576 ?_
  exact PrefixCertificate.compact_block (ws := [5, 158, 0, 10, 0, 6, 0, 10, 2306, 0, 1642, 0, 0, 6, 0, 10, 62, 5, 214, 0, 10, 0, 0, 6, 3386, 0, 0, 6, 692660674, 0, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip640 : ∀ i < 640,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 608 32 qSkip608 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 22, 6, 0, 1198718, 22, 0, 0, 10, 5, 46, 0, 8222, 0, 6, 0, 37583506, 0, 0, 5, 0, 0, 22, 0, 0, 0, 0, 10, 22, 0, 106]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip672 : ∀ i < 672,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 640 32 qSkip640 ?_
  exact PrefixCertificate.compact_block (ws := [6, 122, 0, 6, 19906912258, 0, 6, 1478222028994874, 0, 0, 6, 0, 0, 0, 818, 0, 478, 0, 0, 0, 0, 0, 0, 0, 6, 10, 6, 74, 6, 0, 10, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip704 : ∀ i < 704,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 672 32 qSkip672 ?_
  exact PrefixCertificate.compact_block (ws := [0, 58, 422, 10, 26, 0, 134, 6, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 122, 6, 5, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip736 : ∀ i < 736,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 704 32 qSkip704 ?_
  exact PrefixCertificate.compact_block (ws := [6, 106, 6, 0, 5, 14, 0, 0, 10, 0, 0, 34, 0, 110684065798, 6, 10, 0, 0, 0, 6, 14, 6, 0, 0, 214, 6, 0, 26, 0, 0, 10, 38]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip768 : ∀ i < 768,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 736 32 qSkip736 ?_
  exact PrefixCertificate.compact_block (ws := [118, 0, 22, 6, 10, 0, 6, 10, 0, 6, 10, 6, 0, 14, 26, 0, 22, 6, 26, 6, 5, 6, 0, 5, 0, 0, 0, 46, 6, 0, 34, 14]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip800 : ∀ i < 800,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 768 32 qSkip768 ?_
  exact PrefixCertificate.compact_block (ws := [0, 10, 0, 6, 0, 0, 10, 0, 0, 6, 5, 6, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 10, 22, 1838, 86, 10, 0, 131278868414, 6, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip832 : ∀ i < 832,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 800 32 qSkip800 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 134, 6, 0, 10, 0, 562, 0, 0, 0, 0, 0, 6, 178, 0, 0, 0, 6, 0, 10, 0, 2894, 6, 766, 0, 0, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip864 : ∀ i < 864,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 832 32 qSkip832 ?_
  exact PrefixCertificate.compact_block (ws := [10, 0, 13982, 6, 5282005486, 0, 0, 6, 5, 0, 0, 0, 0, 6, 10, 6, 14, 6, 0, 10, 0, 0, 0, 118, 0, 6, 14, 6, 0, 0, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip896 : ∀ i < 896,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 864 32 qSkip864 ?_
  exact PrefixCertificate.compact_block (ws := [118, 6, 10, 0, 6, 0, 10, 2846, 14, 0, 4306, 0, 0, 6, 0, 0, 218, 0, 0, 0, 6, 0, 14, 10, 0, 26, 0, 0, 6, 194, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip928 : ∀ i < 928,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 896 32 qSkip896 ?_
  exact PrefixCertificate.compact_block (ws := [6, 674, 0, 6, 22, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 62, 22, 278, 0, 0, 0, 0, 0, 0, 31520386, 10, 26, 494619462866, 0, 0, 46, 38]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip960 : ∀ i < 960,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 928 32 qSkip928 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 53367566669926406, 10, 26, 0, 0, 0, 38, 6, 22, 0, 0, 6, 7418, 0, 0, 6, 0, 0, 0, 26, 0, 0, 0, 14, 6, 0, 0, 392095076536486, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip992 : ∀ i < 992,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 960 32 qSkip960 ?_
  exact PrefixCertificate.compact_block (ws := [0, 694, 0, 0, 631054, 10, 0, 0, 52485242, 26, 10, 0, 69320638, 6, 14, 6, 5, 0, 0, 6, 0, 0, 0, 475714, 0, 0, 38, 0, 10, 0, 6, 10]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1024 : ∀ i < 1024,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 992 32 qSkip992 ?_
  exact PrefixCertificate.compact_block (ws := [6, 326, 0, 0, 6, 0, 14, 34, 9398462, 10, 22, 577370714, 14, 10, 4051272998, 0, 14, 0, 0, 0, 0, 6, 94, 6, 0, 0, 0, 0, 0, 662, 0, 74]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1056 : ∀ i < 1056,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1024 32 qSkip1024 ?_
  exact PrefixCertificate.compact_block (ws := [6, 22, 6, 0, 58, 0, 22, 0, 0, 6, 10, 0, 0, 6, 34, 0, 6, 2072006, 6, 0, 0, 0, 14, 5, 0, 0, 74, 0, 0, 0, 5, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1088 : ∀ i < 1088,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1056 32 qSkip1056 ?_
  exact PrefixCertificate.compact_block (ws := [10, 6, 526, 6, 0, 10, 38, 29985712282, 0, 0, 0, 26, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 14, 10, 122, 0, 0, 0, 0, 14, 5, 10]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1120 : ∀ i < 1120,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1088 32 qSkip1088 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 14, 348242, 5, 10, 0, 0, 442622, 22, 0, 0, 0, 0, 0, 0, 0, 10, 6, 14, 0, 0, 0, 6, 0, 130514029239926942, 0, 0, 314, 10]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1152 : ∀ i < 1152,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1120 32 qSkip1120 ?_
  exact PrefixCertificate.compact_block (ws := [0, 14, 0, 6, 446, 6, 178, 6, 46, 0, 6, 0, 0, 0, 0, 62, 0, 6, 85117358, 0, 0, 6, 11278, 6, 32138, 6, 22, 0, 6, 0, 0, 26]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1184 : ∀ i < 1184,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1152 32 qSkip1152 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 6, 34, 6, 10, 6, 49498, 6, 0, 10, 0, 0, 11878709468602, 46, 10, 38, 22, 17126, 10, 698, 0, 358, 0, 0, 6, 10, 0, 0, 0, 6, 14]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1216 : ∀ i < 1216,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1184 32 qSkip1184 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 5, 0, 0, 0, 0, 2896521182, 0, 154702, 6, 10, 0, 0, 6, 142, 6, 38, 6, 194, 0, 6, 0, 0, 34, 6, 0, 0, 10, 6, 0, 14]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1248 : ∀ i < 1248,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1216 32 qSkip1216 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 202, 10, 254, 22, 0, 38, 0, 6, 0, 0, 106, 6, 14, 6, 5, 6, 22, 0, 0, 6, 10, 6, 0, 0, 21466, 0, 0, 6, 26, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1280 : ∀ i < 1280,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1248 32 qSkip1248 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 6, 0, 0, 0, 0, 3334, 6, 0, 10, 134, 0, 0, 6418, 22, 14, 10, 0, 7664794, 0, 6, 142, 0, 0, 0, 0, 0, 0, 0, 0, 6]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1312 : ∀ i < 1312,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1280 32 qSkip1280 ?_
  exact PrefixCertificate.compact_block (ws := [8054, 0, 6, 1262, 6, 214, 6, 0, 0, 29686, 0, 6, 22, 0, 6, 14, 0, 0, 6, 22, 6, 0, 0, 10, 0, 6, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1344 : ∀ i < 1344,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1312 32 qSkip1312 ?_
  exact PrefixCertificate.compact_block (ws := [0, 10, 0, 22, 0, 6, 14, 6, 694, 6, 42122, 0, 0, 6, 226, 6, 10, 6, 5, 6, 0, 0, 10, 0, 0, 6, 346, 6, 14, 6, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1376 : ∀ i < 1376,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1344 32 qSkip1344 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 0, 5, 0, 0, 0, 202, 0, 0, 0, 6, 794, 6, 106, 6, 26, 6, 0, 122, 0, 0, 0, 34, 0, 6, 0, 0, 5, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1408 : ∀ i < 1408,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1376 32 qSkip1376 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 6, 62, 0, 0, 0, 6, 10, 6, 2558, 0, 6, 14, 6, 0, 0, 46, 0, 6, 0, 26, 0, 0, 0, 0, 346, 0, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1440 : ∀ i < 1440,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1408 32 qSkip1408 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 10, 0, 0, 0, 6, 0, 26, 0, 0, 14, 398, 5, 10, 0, 0, 3778, 0, 94, 0, 6, 0, 38, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1472 : ∀ i < 1472,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1440 32 qSkip1440 ?_
  exact PrefixCertificate.compact_block (ws := [26, 82, 1654, 0, 22, 6, 0, 14, 0, 22, 0, 0, 6, 0, 0, 0, 0, 0, 314, 38, 14, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1504 : ∀ i < 1504,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1472 32 qSkip1472 ?_
  exact PrefixCertificate.compact_block (ws := [22, 0, 14, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 10, 0, 14, 0, 0, 0, 6, 166, 6, 62, 6, 0, 14, 0, 10, 0, 0, 6, 34]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1536 : ∀ i < 1536,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1504 32 qSkip1504 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 6, 567849862, 0, 0, 0, 0, 6, 14, 0, 0, 6, 58126, 0, 0, 6, 0, 146, 0, 0, 0, 0, 0, 0, 14, 0, 10, 0, 0, 0, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1568 : ∀ i < 1568,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1536 32 qSkip1536 ?_
  exact PrefixCertificate.compact_block (ws := [6, 14, 6, 0, 0, 10, 6, 0, 0, 0, 0, 0, 50071370854, 0, 0, 62, 10, 58, 586, 0, 0, 0, 0, 0, 5, 6, 0, 0, 0, 10, 5, 14]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1600 : ∀ i < 1600,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1568 32 qSkip1568 ?_
  exact PrefixCertificate.compact_block (ws := [26, 0, 10, 6, 26, 0, 0, 0, 0, 0, 0, 0, 0, 6, 10, 6, 134, 0, 6, 0, 0, 0, 0, 22, 6, 0, 62, 10, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1632 : ∀ i < 1632,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1600 32 qSkip1600 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 26, 262, 10, 0, 1234, 6, 5, 6, 26, 6, 0, 0, 22, 6, 0, 10, 0, 22, 0, 0, 0, 6, 0, 0, 0, 0, 2328398, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1664 : ∀ i < 1664,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1632 32 qSkip1632 ?_
  exact PrefixCertificate.compact_block (ws := [0, 4871842, 0, 6, 3526005482, 6, 46, 0, 0, 6, 14, 6, 0, 2966, 38, 0, 0, 10, 478, 0, 0, 314, 0, 26, 6, 0, 500541394, 0, 0, 0, 118, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1696 : ∀ i < 1696,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1664 32 qSkip1664 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 6, 0, 94, 10, 7066, 0, 11318, 0, 0, 6, 10, 0, 6, 10, 0, 0, 6, 0, 0, 0, 2902, 0, 0, 0, 0, 0, 0, 14, 5, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1728 : ∀ i < 1728,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1696 32 qSkip1696 ?_
  exact PrefixCertificate.compact_block (ws := [106, 0, 0, 6, 0, 0, 0, 0, 0, 26, 0, 0, 22, 0, 0, 0, 0, 0, 0, 14, 142, 0, 0, 0, 22, 0, 0, 6, 106, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1760 : ∀ i < 1760,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1728 32 qSkip1728 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 10, 6, 0, 262, 5, 122, 34, 22, 46, 35362, 58, 0, 206, 6, 0, 5, 86, 0, 0, 0, 10, 0, 6, 10, 0, 6, 0, 0, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1792 : ∀ i < 1792,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1760 32 qSkip1760 ?_
  exact PrefixCertificate.compact_block (ws := [0, 5, 0, 274, 0, 0, 6, 0, 22, 202, 5, 0, 0, 0, 0, 58, 0, 748378, 6, 14, 6, 82, 0, 0, 0, 6, 0, 0, 0, 10, 22, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1824 : ∀ i < 1824,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1792 32 qSkip1792 ?_
  exact PrefixCertificate.compact_block (ws := [14, 6, 0, 0, 82, 0, 0, 0, 0, 6, 0, 122, 10, 0, 0, 0, 5, 0, 6, 0, 14, 0, 5, 6, 0, 0, 0, 0, 5, 0, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1856 : ∀ i < 1856,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1824 32 qSkip1824 ?_
  exact PrefixCertificate.compact_block (ws := [0, 14, 0, 10, 6, 46, 0, 6, 5, 0, 0, 6, 34, 6, 0, 0, 0, 0, 0, 12686, 358, 0, 10, 0, 6, 0, 10, 0, 0, 14, 2798, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1888 : ∀ i < 1888,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1856 32 qSkip1856 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 10, 0, 0, 6, 93696514966, 0, 0, 0, 0, 0, 0, 0, 6, 22, 0, 0, 6, 26, 6, 10, 6, 0, 0, 5, 0, 0, 6, 0, 0, 5]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1920 : ∀ i < 1920,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1888 32 qSkip1888 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 5242, 166, 3866, 0, 0, 0, 0, 10, 14, 158, 562, 10, 178, 3166, 14, 10, 0, 0, 1062562, 1594, 10, 26, 0, 0, 194, 14, 0, 94, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1952 : ∀ i < 1952,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1920 32 qSkip1920 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 6, 0, 0, 34, 0, 0, 0, 6, 14, 0, 0, 6, 0, 86, 0, 0, 10, 0, 26, 0, 0, 6, 0, 14, 10, 0, 934, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip1984 : ∀ i < 1984,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1952 32 qSkip1952 ?_
  exact PrefixCertificate.compact_block (ws := [5, 6, 0, 44060542, 1322, 0, 0, 10, 0, 0, 0, 22, 6, 5, 0, 6, 0, 0, 0, 0, 0, 0, 14, 0, 6, 0, 0, 22, 6, 5, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2016 : ∀ i < 2016,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 1984 32 qSkip1984 ?_
  exact PrefixCertificate.compact_block (ws := [0, 106, 194, 46, 10, 0, 5, 0, 0, 6, 0, 14, 10, 0, 26, 0, 0, 6, 0, 74, 0, 10, 6, 62, 0, 0, 6, 0, 0, 1226, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2048 : ∀ i < 2048,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2016 32 qSkip2016 ?_
  exact PrefixCertificate.compact_block (ws := [22, 6, 0, 0, 26, 6, 74408761142, 6, 0, 398, 14, 0, 4822, 0, 0, 0, 6, 38, 6, 10, 0, 6, 10, 0, 6, 0, 10, 0, 178, 6, 0, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2080 : ∀ i < 2080,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2048 32 qSkip2048 ?_
  exact PrefixCertificate.compact_block (ws := [22, 0, 0, 0, 0, 6, 10, 0, 6, 0, 10, 0, 3778, 0, 0, 0, 0, 0, 6, 454, 0, 0, 0, 0, 0, 0, 6, 5, 6, 10, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2112 : ∀ i < 2112,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2080 32 qSkip2080 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 302, 0, 0, 6, 10, 6, 0, 0, 0, 0, 1966, 6, 0, 0, 10, 0, 6, 0, 0, 0, 0, 10, 0, 0, 6, 0, 1766, 82, 10, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2144 : ∀ i < 2144,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2112 32 qSkip2112 ?_
  exact PrefixCertificate.compact_block (ws := [0, 122, 0, 118, 0, 6, 0, 0, 0, 32498, 14, 430558, 10, 0, 0, 14, 214, 10, 14, 22, 34, 10, 458, 1644738589580759181532598, 0, 0, 0, 14, 6, 0, 0, 482]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2176 : ∀ i < 2176,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2144 32 qSkip2144 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 0, 0, 0, 0, 8186, 38, 14, 10, 326, 0, 0, 14, 0, 0, 2614, 0, 0, 0, 22, 6, 26, 6, 0, 0, 0, 4034, 0, 22, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2208 : ∀ i < 2208,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2176 32 qSkip2176 ?_
  exact PrefixCertificate.compact_block (ws := [0, 62, 398, 0, 0, 0, 5, 0, 6, 5, 6, 0, 0, 274, 6, 0, 10, 0, 34, 0, 6, 0, 0, 150802, 6, 10, 6, 74, 6, 10, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2240 : ∀ i < 2240,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2208 32 qSkip2208 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 0, 0, 0, 10, 0, 543560976082, 6, 94, 6, 26, 0, 6, 0, 0, 0, 0, 30204418, 6, 202, 0, 0, 0, 6, 0, 22, 10, 1392806, 3254]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2272 : ∀ i < 2272,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2240 32 qSkip2240 ?_
  exact PrefixCertificate.compact_block (ws := [0, 2939974, 6, 10, 0, 6, 0, 0, 0, 0, 0, 0, 10, 6, 5, 0, 0, 6, 34, 0, 6, 0, 0, 0, 0, 22, 0, 0, 6, 77673252506, 6, 94]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2304 : ∀ i < 2304,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2272 32 qSkip2272 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 6, 0, 14, 395398, 66578, 10, 0, 0, 0, 5, 6, 0, 0, 0, 0, 0, 0, 14, 6, 0, 0, 0, 0, 38, 0, 0, 6, 26]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2336 : ∀ i < 2336,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2304 32 qSkip2304 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 6, 10, 0, 6, 10, 0, 6, 10, 0, 6, 10, 0, 6, 0, 0, 0, 10, 43222, 3998, 0, 0, 614, 14, 0, 22, 0, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2368 : ∀ i < 2368,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2336 32 qSkip2336 ?_
  exact PrefixCertificate.compact_block (ws := [3274, 6, 10, 0, 0, 6, 58, 6, 0, 0, 0, 0, 16085386, 0, 0, 6, 0, 0, 0, 0, 0, 0, 166, 6, 0, 0, 4255894, 6, 0, 0, 662, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2400 : ∀ i < 2400,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2368 32 qSkip2368 ?_
  exact PrefixCertificate.compact_block (ws := [58, 0, 6, 5, 6, 0, 0, 0, 22, 0, 46, 6, 0, 10, 14, 11138, 914, 0, 10, 6, 0, 5, 1042, 0, 0, 0, 194, 6, 10, 6, 38, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2432 : ∀ i < 2432,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2400 32 qSkip2400 ?_
  exact PrefixCertificate.compact_block (ws := [0, 10, 14, 0, 0, 0, 3697747498, 6, 0, 14, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 6, 0, 5, 0, 206, 6, 10, 0, 6, 0, 10, 14]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2464 : ∀ i < 2464,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2432 32 qSkip2432 ?_
  exact PrefixCertificate.compact_block (ws := [0, 122, 6, 46, 6, 0, 0, 0, 5, 458, 10, 0, 0, 0, 0, 0, 0, 22, 5, 0, 0, 0, 10, 0, 6, 0, 10, 11114, 30538114, 0, 0, 14]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2496 : ∀ i < 2496,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2464 32 qSkip2464 ?_
  exact PrefixCertificate.compact_block (ws := [4702, 22, 14, 0, 0, 0, 26, 0, 0, 6, 106874, 6, 0, 0, 0, 538, 202, 0, 10, 6, 0, 46, 0, 65632354, 6, 94, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2528 : ∀ i < 2528,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2496 32 qSkip2496 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 140314, 0, 10, 0, 0, 0, 6, 0, 122, 1238, 0, 34, 6, 10, 6, 26, 6, 10, 0, 0, 6, 26, 6, 0, 0, 5, 0, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2560 : ∀ i < 2560,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2528 32 qSkip2528 ?_
  exact PrefixCertificate.compact_block (ws := [1724962, 6, 0, 0, 0, 0, 974, 6, 38, 0, 6, 0, 0, 206, 6, 4934, 6, 0, 1489786, 0, 0, 10, 22, 1382, 14, 0, 0, 10, 0, 0, 0, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2592 : ∀ i < 2592,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2560 32 qSkip2560 ?_
  exact PrefixCertificate.compact_block (ws := [26, 274, 14, 0, 10, 0, 0, 6, 118, 6, 0, 18678574484782, 10, 62, 118, 5118262, 0, 0, 0, 0, 0, 0, 10, 3418, 5, 1546, 0, 10, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2624 : ∀ i < 2624,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2592 32 qSkip2592 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 10, 0, 6, 10, 0, 0, 0, 6, 0, 0, 38, 6, 0, 0, 0, 22, 0, 5, 0, 0, 0, 6, 0, 0, 10, 6, 0, 0, 1646, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2656 : ∀ i < 2656,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2624 32 qSkip2624 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 12386134, 86566, 5, 10, 26, 0, 3442, 0, 6, 0, 106, 9570766, 982, 0, 0, 110195748574, 10, 146, 398, 0, 14, 6, 0, 10, 0, 0, 1569026, 5, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2688 : ∀ i < 2688,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2656 32 qSkip2656 ?_
  exact PrefixCertificate.compact_block (ws := [0, 10, 74, 0, 4567442486, 6, 38, 6, 86, 0, 6, 14, 6, 0, 0, 0, 10, 0, 14, 6, 0, 0, 0, 0, 26, 0, 0, 6, 0, 0, 22, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2720 : ∀ i < 2720,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2688 32 qSkip2688 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 0, 0, 14, 10, 0, 0, 206, 0, 0, 0, 0, 0, 0, 5708522, 26, 146, 2159064818, 22, 5622758, 662, 34, 183514, 2066, 11138558, 0, 82, 6, 38, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2752 : ∀ i < 2752,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2720 32 qSkip2720 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 0, 1042, 6, 0, 10, 26, 0, 0, 382, 0, 14, 6, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 1718, 20745658, 0, 0, 14, 10, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2784 : ∀ i < 2784,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2752 32 qSkip2752 ?_
  exact PrefixCertificate.compact_block (ws := [2734, 6, 0, 22, 10, 0, 26, 6, 2066, 0, 0, 0, 0, 6, 365426, 0, 6, 0, 5, 10, 5, 0, 0, 0, 82, 0, 0, 0, 0, 6, 982, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2816 : ∀ i < 2816,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2784 32 qSkip2784 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 6, 0, 10, 5, 14, 11734, 0, 10, 0, 6, 0, 10, 46, 0, 0, 14, 44518, 0, 0, 0, 334, 0, 6, 0, 194, 0, 202, 6, 5386, 6]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2848 : ∀ i < 2848,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2816 32 qSkip2816 ?_
  exact PrefixCertificate.compact_block (ws := [0, 14, 0, 5, 6, 0, 0, 398, 0, 6, 5, 6, 14, 0, 6, 22, 0, 0, 0, 6, 10, 6, 5881786, 6, 0, 10, 0, 0, 14, 22, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2880 : ∀ i < 2880,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2848 32 qSkip2848 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 10, 22, 73829115938054, 62, 10, 34, 778, 274, 10, 0, 0, 0, 746, 6, 86, 0, 0, 0, 6, 38, 0, 0, 0, 6, 0, 5, 0, 0, 10, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2912 : ∀ i < 2912,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2880 32 qSkip2880 ?_
  exact PrefixCertificate.compact_block (ws := [14, 6, 0, 82, 10, 0, 0, 0, 0, 0, 0, 0, 58, 0, 0, 0, 0, 0, 0, 0, 6, 44246, 0, 0, 0, 0, 0, 0, 0, 0, 6, 333776206]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2944 : ∀ i < 2944,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2912 32 qSkip2912 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 254, 14, 0, 0, 0, 10, 0, 0, 6, 0, 62, 118, 10, 0, 59357551342, 0, 6, 263560442, 6, 14, 6, 0, 0, 0, 0, 118, 0, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip2976 : ∀ i < 2976,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2944 32 qSkip2944 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 314, 0, 6, 22, 0, 0, 0, 0, 0, 0, 6, 92490660057230278, 0, 6, 0, 0, 39880917384806, 6, 38, 0, 0, 0, 0, 6, 14, 0, 6, 82, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3008 : ∀ i < 3008,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 2976 32 qSkip2976 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 5, 0, 0, 0, 5, 6, 62, 6, 32522839654, 6, 0, 15578, 0, 0, 0, 10, 0, 6, 10, 0, 6, 0, 0, 10, 6, 86, 0, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3040 : ∀ i < 3040,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3008 32 qSkip3008 ?_
  exact PrefixCertificate.compact_block (ws := [22, 7706, 2798, 0, 0, 0, 0, 0, 0, 10, 10162, 0, 3998, 6, 0, 0, 14, 0, 0, 0, 6, 694574, 0, 0, 6, 0, 82, 26, 3958, 0, 0, 5]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3072 : ∀ i < 3072,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3040 32 qSkip3040 ?_
  exact PrefixCertificate.compact_block (ws := [0, 10, 0, 0, 0, 0, 0, 6, 10, 0, 0, 6, 554, 0, 6, 0, 0, 0, 0, 0, 0, 11614, 0, 0, 6, 6242, 0, 6, 14, 0, 0, 6]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3104 : ∀ i < 3104,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3072 32 qSkip3072 ?_
  exact PrefixCertificate.compact_block (ws := [26, 0, 0, 6, 0, 0, 10, 0, 0, 0, 0, 0, 6, 10, 0, 0, 0, 6, 74, 6, 0, 14, 0, 0, 5, 0, 0, 0, 34, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3136 : ∀ i < 3136,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3104 32 qSkip3104 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 5, 0, 6, 26, 0, 0, 6, 10, 6, 46, 0, 6, 0, 0, 0, 26, 0, 34, 6, 26, 6, 20842802, 6, 0, 118, 142, 0, 14, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3168 : ∀ i < 3168,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3136 32 qSkip3136 ?_
  exact PrefixCertificate.compact_block (ws := [0, 10, 6, 0, 0, 5, 6, 0, 0, 14, 6, 29518, 0, 0, 6, 10, 6, 0, 14, 0, 5, 6, 0, 0, 0, 22, 0, 0, 866, 0, 5, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3200 : ∀ i < 3200,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3168 32 qSkip3168 ?_
  exact PrefixCertificate.compact_block (ws := [274, 6, 394, 6, 141922254298906, 0, 0, 6, 0, 10, 986798, 82298, 0, 214, 0, 0, 0, 6, 0, 0, 22, 0, 6, 1238, 0, 0, 0, 0, 6, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3232 : ∀ i < 3232,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3200 32 qSkip3200 ?_
  exact PrefixCertificate.compact_block (ws := [0, 14, 0, 0, 6, 10, 0, 0, 6, 86, 6, 0, 157083694, 0, 0, 10, 58, 0, 142, 6, 133020072454, 0, 0, 6, 10, 0, 0, 0, 0, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3264 : ∀ i < 3264,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3232 32 qSkip3232 ?_
  exact PrefixCertificate.compact_block (ws := [10, 0, 0, 11602, 382, 10, 0, 0, 0, 706, 0, 6, 0, 14, 0, 21718, 0, 6, 14, 6, 0, 34, 0, 0, 0, 0, 0, 38, 6, 0, 14, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3296 : ∀ i < 3296,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3264 32 qSkip3264 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 74, 6, 0, 0, 3112526, 6, 5, 0, 0, 6, 0, 0, 302, 6, 38636522, 6, 0, 0, 16294, 6, 10, 6, 0, 14, 0, 0, 0, 34]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3328 : ∀ i < 3328,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3296 32 qSkip3296 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 0, 10, 0, 0, 6, 0, 178, 0, 0, 0, 56786, 0, 0, 6, 0, 482, 0, 0, 0, 5, 0, 0, 0, 6, 706, 0, 0, 0, 0, 6]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3360 : ∀ i < 3360,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3328 32 qSkip3328 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 10, 6, 22, 6, 10, 0, 6, 0, 10, 58, 0, 0, 0, 0, 0, 53918, 6, 315613994, 6, 0, 0, 46, 0, 0, 0, 6, 0, 0, 2126, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3392 : ∀ i < 3392,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3360 32 qSkip3360 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 0, 1286, 0, 6, 14, 6, 0, 0, 0, 10, 0, 14, 6, 0, 0, 0, 26, 14, 0, 0, 0, 482, 6, 10, 0, 0, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3424 : ∀ i < 3424,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3392 32 qSkip3392 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 6, 0, 1082, 17407822, 14, 0, 0, 0, 74, 0, 0, 6, 0, 0, 0, 34, 62, 0, 0, 10, 69182, 26, 166, 10, 194, 80305054, 321268966, 0, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3456 : ∀ i < 3456,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3424 32 qSkip3424 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 16340278, 0, 6, 1174, 0, 0, 0, 6, 38, 6, 14, 6, 26, 6, 0, 0, 13549159474, 6, 10, 0, 6, 10, 6, 5, 0, 6, 0, 5, 0, 22]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3488 : ∀ i < 3488,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3456 32 qSkip3456 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 6, 0, 14, 0, 34, 0, 6, 0, 0, 0, 14, 0, 26, 6, 10, 6, 5, 0, 0, 0, 6, 0, 0, 0, 0, 22, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3520 : ∀ i < 3520,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3488 32 qSkip3488 ?_
  exact PrefixCertificate.compact_block (ws := [0, 106, 0, 6, 22, 6, 0, 0, 10, 0, 0, 0, 6, 0, 22, 14, 62, 10, 14, 9603888483554, 0, 0, 0, 0, 202, 10, 0, 0, 22, 0, 41186, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3552 : ∀ i < 3552,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3520 32 qSkip3520 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 10, 0, 0, 0, 6, 0, 0, 0, 0, 0, 14, 5, 0, 878, 6, 0, 10, 14, 194, 46, 10, 34, 202, 0, 14, 6, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3584 : ∀ i < 3584,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3552 32 qSkip3552 ?_
  exact PrefixCertificate.compact_block (ws := [86, 0, 6, 194, 0, 6, 0, 14, 0, 0, 10, 0, 0, 0, 0, 0, 97466, 6, 26, 0, 6, 0, 0, 1366, 0, 0, 0, 6, 5, 6, 9874, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3616 : ∀ i < 3616,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3584 32 qSkip3584 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 314, 10, 0, 5, 6, 0, 0, 106, 6, 10, 6, 0, 34, 14, 118, 42802, 0, 0, 0, 0, 0, 0, 0, 0, 14, 4166, 1114, 14, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3648 : ∀ i < 3648,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3616 32 qSkip3616 ?_
  exact PrefixCertificate.compact_block (ws := [34, 10, 58, 0, 0, 7999858, 1706, 326, 10, 0, 0, 122, 0, 0, 1945802, 22, 14, 9974662, 158, 0, 0, 0, 14, 0, 6, 26, 6, 0, 0, 34, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3680 : ∀ i < 3680,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3648 32 qSkip3648 ?_
  exact PrefixCertificate.compact_block (ws := [0, 38, 62, 10, 0, 22, 0, 6, 0, 82, 0, 10, 6, 0, 14, 26, 22, 0, 0, 0, 0, 0, 14, 6, 382, 0, 6, 3166, 0, 6, 10491238, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3712 : ∀ i < 3712,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3680 32 qSkip3680 ?_
  exact PrefixCertificate.compact_block (ws := [3879922, 6, 0, 334, 14, 0, 30868307486, 6, 0, 10, 1706, 34, 0, 46, 6, 10, 6, 14, 6, 0, 0, 10, 0, 0, 0, 6, 194, 6, 22, 6, 0, 391388474]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3744 : ∀ i < 3744,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3712 32 qSkip3712 ?_
  exact PrefixCertificate.compact_block (ws := [14, 0, 106, 0, 0, 0, 6, 0, 0, 0, 86, 0, 0, 10, 10439822, 14, 278, 10, 0, 0, 14, 22, 10, 0, 0, 14, 26, 0, 0, 10, 0, 9946]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3776 : ∀ i < 3776,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3744 32 qSkip3744 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 26, 10, 1766242, 0, 106, 0, 0, 0, 0, 6, 0, 34, 0, 158, 6, 0, 0, 0, 46, 202, 0, 10, 6, 0, 0, 35162, 0, 6, 46]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3808 : ∀ i < 3808,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3776 32 qSkip3776 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 0, 26, 0, 6, 0, 0, 0, 0, 14, 0, 6, 0, 0, 9964102, 6, 0, 0, 0, 0, 0, 0, 40191045574, 6, 0, 0, 46, 6, 14, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3840 : ∀ i < 3840,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3808 32 qSkip3808 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 74, 0, 6, 0, 514, 718, 26, 0, 0, 17734, 0, 10, 6, 58, 6, 10, 6, 218, 0, 0, 0, 0, 0, 0, 6, 0, 5, 0, 2374, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3872 : ∀ i < 3872,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3840 32 qSkip3840 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 0, 0, 0, 166, 6, 10, 6, 0, 134391506, 37630580446, 26, 298, 0, 0, 5102, 10, 14, 94, 0, 1714, 0, 6, 38, 0, 0, 0, 0, 6, 0, 454]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3904 : ∀ i < 3904,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3872 32 qSkip3872 ?_
  exact PrefixCertificate.compact_block (ws := [0, 10, 0, 0, 6, 0, 38, 14, 0, 0, 10, 0, 38, 0, 6, 0, 0, 0, 62, 0, 0, 22, 10, 314, 46, 0, 26, 6, 10, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3936 : ∀ i < 3936,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3904 32 qSkip3904 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 10, 14, 0, 0, 5, 26794, 0, 58, 6, 10, 0, 0, 6, 0, 34, 0, 0, 902485838, 26, 62, 0, 1089334, 6, 0, 0, 17726, 0, 6, 38, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip3968 : ∀ i < 3968,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3936 32 qSkip3936 ?_
  exact PrefixCertificate.compact_block (ws := [10, 6, 0, 14, 62, 142, 14, 0, 5, 0, 0, 6, 10542771962, 6, 10, 6, 734, 0, 0, 0, 0, 0, 6, 0, 14, 454, 0, 10, 0, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4000 : ∀ i < 4000,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 3968 32 qSkip3968 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 26, 5, 14, 0, 22, 6, 5, 6, 26, 6, 2206, 0, 0, 0, 0, 6, 14, 6, 0, 166, 26, 10, 0, 106, 6, 651754, 0, 6, 14, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4032 : ∀ i < 4032,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4000 32 qSkip4000 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 0, 10, 0, 0, 6, 362, 6, 0, 22, 0, 0, 10, 0, 0, 0, 0, 14, 0, 10421258, 0, 0, 6, 0, 0, 10, 0, 6, 10, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4064 : ∀ i < 4064,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4032 32 qSkip4032 ?_
  exact PrefixCertificate.compact_block (ws := [6, 10, 0, 6, 10, 6, 62, 0, 0, 6, 22, 0, 6, 0, 0, 14, 6, 0, 94, 5017574, 0, 10, 0, 6, 0, 0, 10, 6, 146, 6, 10, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4096 : ∀ i < 4096,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4064 32 qSkip4064 ?_
  exact PrefixCertificate.compact_block (ws := [62, 6, 0, 10, 5, 0, 0, 14, 62, 34, 10, 58, 0, 0, 2066, 0, 0, 0, 22, 0, 6, 26, 0, 6, 62, 0, 6, 4694, 6, 0, 0, 10]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4128 : ∀ i < 4128,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4096 32 qSkip4096 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 0, 6, 0, 10, 0, 0, 0, 0, 17660533214, 0, 166, 6, 0, 5, 106, 14, 10, 0, 38, 0, 0, 0, 6, 0, 0, 123962, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4160 : ∀ i < 4160,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4128 32 qSkip4128 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 10, 0, 0, 0, 0, 169742, 0, 454, 0, 0, 0, 0, 6, 0, 0, 0, 0, 142, 6, 0, 74, 146, 14, 10, 22, 14, 158, 10]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4192 : ∀ i < 4192,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4160 32 qSkip4160 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 0, 0, 14, 218, 0, 10, 0, 0, 6, 0, 3254, 5, 0, 10, 6, 0, 5318, 0, 0, 0, 0, 22, 0, 14, 0, 0, 6, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4224 : ∀ i < 4224,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4192 32 qSkip4192 ?_
  exact PrefixCertificate.compact_block (ws := [34, 0, 0, 0, 0, 0, 0, 22, 0, 10, 6, 122, 0, 6, 0, 5, 0, 206, 6, 10, 6, 14, 0, 0, 0, 0, 0, 0, 0, 0, 6, 10]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4256 : ∀ i < 4256,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4224 32 qSkip4224 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 6, 22, 0, 6, 1142, 6, 10, 6, 14, 0, 0, 6, 842, 0, 6, 22, 6, 10, 6, 0, 14, 46, 5906, 0, 14, 6, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4288 : ∀ i < 4288,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4256 32 qSkip4256 ?_
  exact PrefixCertificate.compact_block (ws := [226, 0, 0, 14, 0, 0, 26, 7054, 58294, 0, 10, 0, 0, 6, 5, 6, 0, 22, 10, 58, 0, 0, 3046, 236102, 8902, 0, 0, 0, 10, 6, 0, 146]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4320 : ∀ i < 4320,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4288 32 qSkip4288 ?_
  exact PrefixCertificate.compact_block (ws := [22, 38, 0, 0, 0, 0, 0, 9242, 6, 0, 0, 34, 6, 0, 0, 0, 5, 26, 10, 0, 0, 0, 0, 0, 382, 0, 0, 6, 0, 0, 74, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4352 : ∀ i < 4352,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4320 32 qSkip4320 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 6, 146, 6, 0, 0, 0, 10, 1370741417854, 4994934989126, 26, 0, 10, 0, 6, 10, 6, 0, 14, 0, 0, 38, 10, 0, 0, 34, 0, 0, 0, 0, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4384 : ∀ i < 4384,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4352 32 qSkip4352 ?_
  exact PrefixCertificate.compact_block (ws := [38, 6, 0, 0, 0, 10, 0, 3746, 6, 16342, 0, 6, 0, 0, 14, 0, 6, 144842, 0, 6, 0, 38, 3758, 0, 5422, 0, 0, 6, 62, 0, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4416 : ∀ i < 4416,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4384 32 qSkip4384 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 6, 0, 6242, 5, 0, 0, 0, 0, 10, 0, 5, 0, 6, 0, 0, 0, 26, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4448 : ∀ i < 4448,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4416 32 qSkip4416 ?_
  exact PrefixCertificate.compact_block (ws := [0, 2154200018, 206, 0, 10, 6, 0, 0, 0, 0, 0, 514, 1286, 0, 14, 6, 1322, 6, 5, 6, 0, 0, 14, 6, 5, 0, 6, 0, 214, 0, 26, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4480 : ∀ i < 4480,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4448 32 qSkip4448 ?_
  exact PrefixCertificate.compact_block (ws := [0, 6, 0, 29714534, 0, 0, 0, 12107086, 0, 6, 0, 0, 446, 0, 0, 0, 0, 6, 0, 0, 0, 13942, 0, 5, 6, 10, 6, 58, 0, 0, 0, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4512 : ∀ i < 4512,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4480 32 qSkip4480 ?_
  exact PrefixCertificate.compact_block (ws := [0, 46, 0, 5, 0, 6, 6474673306, 6, 1240434259838, 0, 6, 0, 0, 4054, 0, 0, 0, 6, 0, 0, 0, 10, 0, 5, 0, 0, 0, 6, 0, 178, 10, 34]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4544 : ∀ i < 4544,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4512 32 qSkip4512 ?_
  exact PrefixCertificate.compact_block (ws := [38, 14, 10, 22, 14, 0, 0, 0, 26, 0, 0, 0, 0, 6, 802, 0, 6, 0, 0, 0, 0, 14, 0, 6, 0, 0, 0, 0, 934, 0, 6, 28148449034]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4576 : ∀ i < 4576,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4544 32 qSkip4544 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 10, 398, 5794, 0, 0, 14, 0, 0, 0, 0, 22, 1942, 0, 662, 6, 0, 0, 22622, 0, 6, 0, 0, 0, 14786, 0, 10, 6, 0, 1155958, 5]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4608 : ∀ i < 4608,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4576 32 qSkip4576 ?_
  exact PrefixCertificate.compact_block (ws := [38, 0, 0, 0, 0, 22, 262, 386, 0, 586, 6, 0, 0, 0, 0, 14, 6, 0, 166, 0, 10, 6, 5, 6, 0, 10, 26, 14, 2966, 10, 14, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4640 : ∀ i < 4640,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4608 32 qSkip4608 ?_
  exact PrefixCertificate.compact_block (ws := [0, 5, 1396154, 0, 706, 0, 0, 0, 6, 14, 0, 0, 0, 0, 6, 0, 10, 14, 86, 0, 1017026, 0, 6, 46, 0, 0, 6, 0, 0, 0, 30062, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4672 : ∀ i < 4672,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4640 32 qSkip4640 ?_
  exact PrefixCertificate.compact_block (ws := [22, 0, 6, 0, 0, 26, 6, 0, 53282, 0, 0, 10, 0, 0, 0, 0, 0, 62, 6, 14, 0, 6, 0, 38, 14, 5, 10, 0, 0, 0, 14, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4704 : ∀ i < 4704,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4672 32 qSkip4672 ?_
  exact PrefixCertificate.compact_block (ws := [6, 62, 6, 10, 0, 0, 6, 0, 22, 0, 0, 34, 0, 26, 6, 0, 394, 34066, 0, 0, 10, 0, 14, 0, 0, 6, 62, 6, 1622, 6, 5, 6]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4736 : ∀ i < 4736,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4704 32 qSkip4704 ?_
  exact PrefixCertificate.compact_block (ws := [0, 0, 0, 0, 0, 22, 0, 74, 6, 10, 0, 6, 0, 0, 0, 10, 26, 142, 0, 0, 82, 0, 0, 22, 0, 0, 0, 0, 0, 10, 0, 0]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4768 : ∀ i < 4768,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4736 32 qSkip4736 ?_
  exact PrefixCertificate.compact_block (ws := [6, 422, 0, 6, 26, 0, 0, 6, 5, 6, 10, 0, 6, 10, 0, 0, 6, 314, 0, 0, 0, 6, 0, 12442, 0, 10, 6, 0, 14, 58, 0, 146]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4800 : ∀ i < 4800,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4768 32 qSkip4768 ?_
  exact PrefixCertificate.compact_block (ws := [6, 0, 0, 5, 6, 1126, 6, 0, 22, 0, 86, 0, 0, 6, 10, 6, 0, 46, 14, 0, 5, 0, 6, 0, 0, 0, 14, 74, 0, 0, 10, 233587138]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem qSkip4815 : ∀ i < 4815,
    ¬ (((q ^ 2 - 1) / 2 ^ i).Prime ∧ Odd ((q ^ 2 - 1) / 2 ^ i)) := by
  refine PrefixCertificate.extend_skip (q ^ 2 - 1) 4800 15 qSkip4800 ?_
  exact PrefixCertificate.compact_block (ws := [5, 0, 0, 122, 0, 194, 0, 0, 0, 0, 0, 0, 6, 0, 0]) (by decide +kernel)

end A339991.Cycle

namespace A339991.Cycle

theorem pPrime : p.Prime := pPrime15

theorem qPrime : q.Prime := qPrime17

theorem pSkip : ∀ i < 2086, ¬ (((p^2-1)/2^i).Prime ∧ Odd ((p^2-1)/2^i)) := pSkip2086

theorem qSkip : ∀ i < 4815, ¬ (((q^2-1)/2^i).Prime ∧ Odd ((q^2-1)/2^i)) := qSkip4815

theorem pEdge : (p ^ 2 - 1) / 2 ^ 2086 = q := by decide +kernel

theorem qEdge : (q ^ 2 - 1) / 2 ^ 4815 = p := by decide +kernel

end A339991.Cycle

namespace A339991.Cycle

open OMA.S_oeis_a339991

def prefixSteps (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => prefixSteps (v / 2) k + (if v % 2 = 0 then 1 else 2)

private theorem halve (v : ℕ) (h : ¬ (v.Prime ∧ Odd v)) :
    f^[if v % 2 = 0 then 1 else 2] v = v / 2 := by
  by_cases hv : v % 2 = 0
  · have he : Even v := Nat.even_iff.mpr hv
    simp [hv, f, he]
  · have ho : Odd v := Nat.odd_iff.mpr (by omega)
    have he : ¬ Even v := Nat.not_even_iff_odd.mpr ho
    have hp : ¬ v.Prime := fun hp => h ⟨hp, ho⟩
    have he' : Even (v - 1) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k, by omega⟩
    have hdiv : (v - 1) / 2 = v / 2 := by
      have := Nat.odd_iff.mp ho
      omega
    rw [if_neg hv, Function.iterate_succ_apply]
    simp only [Function.iterate_one]
    rw [show f v = v - 1 from by simp [f, he, hp], f, if_pos he', hdiv]

private theorem follows (v w : ℕ) (h : ∀ i < w, ¬ ((v / 2 ^ i).Prime ∧ Odd (v / 2 ^ i))) :
    f^[prefixSteps v w] v = v / 2 ^ w := by
  induction w generalizing v with
  | zero => simp [prefixSteps]
  | succ w ih =>
    have h0 : ¬ (v.Prime ∧ Odd v) := by simpa using h 0 (by omega)
    have hshift (i : ℕ) (hi : i < w) :
        ¬ (((v / 2) / 2 ^ i).Prime ∧ Odd ((v / 2) / 2 ^ i)) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact h (i + 1) (by omega)
    rw [prefixSteps, Function.iterate_add_apply, halve v h0, ih _ hshift,
      Nat.div_div_eq_div_mul, ← pow_succ']

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem period (pPrime : p.Prime) (qPrime : q.Prime)
    (pSkip : ∀ i < 2086, ¬ (((p^2-1)/2^i).Prime ∧ Odd ((p^2-1)/2^i)))
    (qSkip : ∀ i < 4815, ¬ (((q^2-1)/2^i).Prime ∧ Odd ((q^2-1)/2^i)))
    (pEdge : (p^2-1)/2^2086 = q) (qEdge : (q^2-1)/2^4815 = p) :
    ∃ length : ℕ, 0 < length ∧ f^[length] p = p := by
  have hp0 : Odd p := by decide +kernel
  have hq0 : Odd q := by decide +kernel
  have hjp : f p = p ^ 2 - 1 := by
    simp [f, Nat.not_even_iff_odd.mpr hp0, pPrime]
  have hjq : f q = q ^ 2 - 1 := by
    simp [f, Nat.not_even_iff_odd.mpr hq0, qPrime]
  have hpq : f^[prefixSteps (p ^ 2 - 1) 2086 + 1] p = q := by
    rw [Function.iterate_succ_apply, hjp, follows _ _ pSkip, pEdge]
  have hqp : f^[prefixSteps (q ^ 2 - 1) 4815 + 1] q = p := by
    rw [Function.iterate_succ_apply, hjq, follows _ _ qSkip, qEdge]
  have hpos (a b : ℕ) : 0 < (a + 1) + (b + 1) := by omega
  refine ⟨_, hpos (prefixSteps (q ^ 2 - 1) 4815) (prefixSteps (p ^ 2 - 1) 2086), ?_⟩
  rw [Function.iterate_add_apply, hpq, hqp]

private theorem iter_one_le (k : ℕ) : f^[k] 1 ≤ 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply, show f 1 = 0 by decide]
    have keepZero : ∀ j, f^[j] 0 = 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply, show f 0 = 0 by decide, ih]
    rw [keepZero]
    decide

theorem never_hits_one {length : ℕ} (hpos : 0 < length) (cycle : f^[length] p = p) :
    ∀ t, f^[t] p ≠ 1 := by
  intro t ht
  have repeatPeriod (j : ℕ) : f^[j * length] p = p := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul, Function.iterate_add_apply, cycle, ih]
  have hmul := Nat.mul_le_mul_left (t + 1) hpos
  have bound : t ≤ (t + 1) * length :=
    (Nat.le_succ t).trans (by simpa only [Nat.mul_one] using hmul)
  have later := (Nat.sub_add_cancel bound).symm
  have hit := repeatPeriod (t + 1)
  rw [later, Function.iterate_add_apply, ht] at hit
  have hp : 1 < p := by decide +kernel
  have hl := iter_one_le ((t + 1) * length - t)
  omega

theorem root_disproof (cycle : ∃ length : ℕ, 0 < length ∧ f^[length] p = p) :
    ¬ (type_of% @OMA.S_oeis_a339991.main) := by
  intro h
  obtain ⟨t, ht⟩ := h p (by decide +kernel)
  obtain ⟨length, hpos, hcycle⟩ := cycle
  exact never_hits_one hpos hcycle t ht

end A339991.Cycle

open A339991.Cycle

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a339991.main) :=
  root_disproof (period pPrime qPrime pSkip qSkip pEdge qEdge)
