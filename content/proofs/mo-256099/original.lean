import OMAStatements.S_mo_256099
import Mathlib.Tactic.Ring

namespace OMA.S_mo_256099

variable {V : Type} (m : V → V → V)

private def lead (f : List V → ℂ) (x : V) : List V → ℂ
  | [] => 0
  | y :: ys => f (m x y :: ys)

private theorem bar_cons (f : List V → ℂ) (x : V) (xs : List V) :
    bar m f (x :: xs) = lead m f x xs - bar m (fun ys => f (x :: ys)) xs := by
  cases xs <;> simp [lead, bar]

private theorem bar_sub (f g : List V → ℂ) (xs : List V) :
    bar m (fun ys => f ys - g ys) xs = bar m f xs - bar m g xs := by
  induction xs generalizing f g with
  | nil => simp [bar]
  | cons x xs ih => simp only [bar_cons, lead]; cases xs <;> simp [lead, bar, ih] <;> ring

private theorem bar_mul (a : ℂ) (f : List V → ℂ) (xs : List V) :
    bar m (fun ys => a * f ys) xs = a * bar m f xs := by
  induction xs generalizing f with
  | nil => simp [bar]
  | cons x xs ih => simp only [bar_cons, lead]; cases xs <;> simp [lead, bar, ih] <;> ring

private theorem lead_bar (hm : IsAssociative m) (f : List V → ℂ) (x : V) (xs : List V) :
    lead m (bar m f) x xs = bar m (lead m f x) xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    cases ys with
    | nil => rfl
    | cons z zs => simp only [lead, bar, hm x y z]

private theorem bar_sq (hm : IsAssociative m) (f : List V → ℂ) (xs : List V) :
    bar m (bar m f) xs = 0 := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih =>
    simp only [bar_cons m (bar m f), lead_bar m hm]
    have h : (fun ys => bar m f (x :: ys)) =
        fun ys => lead m f x ys - bar m (fun ws => f (x :: ws)) ys :=
      funext (bar_cons m f x)
    rw [h, bar_sub, ih, sub_zero, sub_self]

private theorem bar_congr_length (f g : List V → ℂ) (xs : List V)
    (h : ∀ ys, ys.length + 1 = xs.length → f ys = g ys) :
    bar m f xs = bar m g xs := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih =>
    rw [bar_cons, bar_cons]
    congr 1
    · cases xs with
      | nil => rfl
      | cons y ys => exact h (m x y :: ys) (by simp)
    · exact ih _ _ (fun ys hy => h (x :: ys) (by simpa using congrArg Nat.succ hy))

private theorem bar_snoc (f : List V → ℂ) (xs : List V) (y z : V) :
    bar m f (xs ++ [y, z]) = bar m (fun ys => f (ys ++ [z])) (xs ++ [y]) +
      (-1) ^ xs.length * f (xs ++ [m y z]) := by
  induction xs generalizing f with
  | nil => simp [bar]
  | cons a xs ih =>
    cases xs with
    | nil => simp [bar, pow_succ]; ring
    | cons b bs =>
      simp only [List.cons_append, List.length_cons, bar]
      rw [← List.cons_append, ← List.cons_append, ih]
      simp [pow_succ]
      ring

private theorem cyclic_snoc (f : List V → ℂ) (x : V) (xs : List V) (z : V) :
    cyclic m f (x :: xs ++ [z]) = (-1) ^ (xs.length + 1) * f (m z x :: xs) := by
  simp [cyclic, List.getLast?_append]

private theorem bar_cyclic (hm : IsAssociative m) (f : List V → ℂ)
    (a y z : V) (xs : List V) :
    bar m (cyclic m f) (a :: xs ++ [y, z]) +
      cyclic m (bar m f) (a :: xs ++ [y, z]) +
      cyclic m (cyclic m f) (a :: xs ++ [y, z]) = 0 := by
  have hb := bar_snoc m (cyclic m f) (a :: xs) y z
  change bar m (cyclic m f) (a :: xs ++ [y, z]) =
    bar m (fun l => cyclic m f (l ++ [z])) (a :: xs ++ [y]) +
    (-1) ^ (xs.length + 1) * cyclic m f (a :: xs ++ [m y z]) at hb
  have hbar : bar m (fun l => cyclic m f (l ++ [z])) (a :: xs ++ [y]) =
      (-1) ^ (xs.length + 1) * bar m f (m z a :: xs ++ [y]) := by
    have hlead := lead_bar m hm f z (a :: xs ++ [y])
    change bar m f (m z a :: xs ++ [y]) = bar m (lead m f z) (a :: xs ++ [y]) at hlead
    rw [hlead, ← bar_mul]
    apply bar_congr_length
    intro l hl
    cases l with
    | nil => simp at hl
    | cons b bs =>
      rw [cyclic_snoc, lead]
      have : bs.length = xs.length := by
        simp [List.length_cons, List.length_append] at hl
        omega
      rw [this]
  have hshape : a :: xs ++ [y, z] = (a :: (xs ++ [y])) ++ [z] := by simp
  rw [hb, hbar, hshape, cyclic_snoc, cyclic_snoc, cyclic_snoc]
  have hinner : cyclic m f (m z a :: (xs ++ [y])) = _ := cyclic_snoc m f (m z a) xs y
  rw [hinner]
  rw [hm y z a]
  simp only [List.cons_append, List.length_append, List.length_singleton, pow_succ]
  ring

private theorem bar_add (f g : List V → ℂ) (xs : List V) :
    bar m (fun ys => f ys + g ys) xs = bar m f xs + bar m g xs := by
  induction xs generalizing f g with
  | nil => simp [bar]
  | cons x xs ih => simp only [bar_cons, lead]; cases xs <;> simp [bar, ih] <;> ring

private theorem cyclic_add (f g : List V → ℂ) (xs : List V) :
    cyclic m (fun ys => f ys + g ys) xs = cyclic m f xs + cyclic m g xs := by
  cases xs with
  | nil => simp [cyclic]
  | cons x xs => cases h : xs.getLast? <;> simp [cyclic, h, mul_add]

private theorem differential_sq (hm : IsAssociative m) (f : List V → ℂ)
    (a y z : V) (xs : List V) : differential m (differential m f) (a :: xs ++ [y, z]) = 0 := by
  change bar m (fun l => bar m f l + cyclic m f l) _ +
    cyclic m (fun l => bar m f l + cyclic m f l) _ = 0
  simp only [bar_add, cyclic_add, bar_sq m hm, zero_add, ← add_assoc]
  exact bar_cyclic m hm f a y z xs

private theorem bar_zero (xs : List V) : bar m (fun _ => 0) xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [bar_cons]; cases xs <;> simp [lead, ih]

private theorem bar_two_units (f : List V → ℂ) (e : V) (u : ∀ x, m e x = x)
    (xs : List V) (hn : xs ≠ []) :
    bar m f (e :: e :: xs) = bar m (fun l => f (e :: e :: l)) xs := by
  cases xs <;> simp_all [bar, u]

private def listMatrix {n : ℕ} (l : List (Vec n)) : Fin n → Vec n :=
  fun i j => (l[i.val]?.getD 0) j

private theorem listMatrix_ofFn {n : ℕ} (x : Fin n → Vec n) :
    listMatrix (List.ofFn x) = x := by
  funext i
  change (List.ofFn x)[i.val]?.getD 0 = x i
  rw [List.getElem?_ofFn, dif_pos i.isLt]
  rfl

private theorem ofFn_listMatrix {n : ℕ} (l : List (Vec n)) (h : l.length = n) :
    List.ofFn (listMatrix l) = l := by
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  rw [List.getElem_ofFn]
  change l[i]?.getD 0 = l[i]
  rw [List.getElem?_eq_getElem hj]
  rfl

private theorem determinant_zero_of_units {k : ℕ}
    (m : Vec (k + 1) → Vec (k + 1) → Vec (k + 1)) (e : Vec (k + 1))
    (hm : IsAssociative m) (ul : ∀ x, m e x = x) (ur : ∀ x, m x e = x)
    (f : Cochain (k + 1) k)
    (hf : ∀ x : Fin (k + 1) → Vec (k + 1),
      differential m (liftCochain f) (List.ofFn x) = Matrix.det x)
    (xs : List (Vec (k + 1))) (y z : Vec (k + 1)) (hk : xs.length + 3 = k + 1) :
    Matrix.det (listMatrix (z :: e :: xs ++ [y])) = 0 := by
  let F := differential m (liftCochain f)
  have hF (l : List (Vec (k + 1))) (hl : l.length = k + 1) : F l = Matrix.det (listMatrix l) := by
    simpa only [ofFn_listMatrix l hl] using hf (listMatrix l)
  have hd := differential_sq m hm (liftCochain f) e y z (e :: xs)
  change differential m F ((e :: e :: xs) ++ [y, z]) = 0 at hd
  have hbar : bar m F ((e :: e :: xs) ++ [y, z]) = 0 := by
    change bar m F (e :: e :: (xs ++ [y, z])) = 0
    rw [bar_two_units m F e ul _ (by simp), ← bar_zero m (xs ++ [y, z])]
    apply bar_congr_length
    intro l hl
    rw [hF]
    · exact Matrix.det_zero_of_row_eq (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (fun h => by have := congrArg Fin.val h; contradiction) (by rfl)
    · simp at hl ⊢
      omega
  have hcyc : cyclic m F ((e :: e :: xs) ++ [y, z]) =
      (-1) ^ (xs.length + 2 + 1) * F (z :: e :: xs ++ [y]) := by
    have heq : (e :: e :: xs) ++ [y, z] = (e :: ((e :: xs) ++ [y])) ++ [z] := by simp
    rw [heq, cyclic_snoc, ur]
    simp only [List.length_cons, List.length_append, List.length_nil]
    congr 2 <;> omega
  have hl : (z :: e :: xs ++ [y]).length = k + 1 := by simp at *; omega
  rw [differential, hbar, zero_add, hcyc] at hd
  have hs : (-1 : ℂ) ^ (xs.length + 2 + 1) ≠ 0 := pow_ne_zero _ (by simp)
  exact (hF _ hl).symm.trans ((mul_eq_zero.mp hd).resolve_left hs)

private def lap {k : ℕ} (f : List (Vec (k + 1)) → ℂ) : List (Vec (k + 1)) → ℂ
  | [] => 0
  | a :: xs => a 0 * f xs - lap (fun l => f (a :: l)) xs

private def Factors {k : ℕ} (f : List (Vec (k + 1)) → ℂ) (n : ℕ) : Prop :=
  ∀ pre a b post, pre.length + post.length + 1 = n →
    f (pre ++ product a b :: post) = a 0 * f (pre ++ b :: post)

private theorem lap_snoc {k : ℕ} (f : List (Vec (k + 1)) → ℂ)
    (xs : List (Vec (k + 1))) (z : Vec (k + 1)) (h : Factors f xs.length) :
    lap f (xs ++ [z]) = bar product f (xs ++ [z]) + (-1) ^ xs.length * z 0 * f xs := by
  induction xs generalizing f with
  | nil => simp [lap, bar]
  | cons a xs ih =>
    have hg : Factors (fun l => f (a :: l)) xs.length := by
      intro pre b c post hl
      exact h (a :: pre) b c post (by simp at *; omega)
    simp only [List.cons_append, lap, bar_cons, ih _ hg, List.length_cons, pow_succ]
    have ht : lead product f a (xs ++ [z]) = a 0 * f (xs ++ [z]) := by
      cases xs with
      | nil => exact h [] a z [] rfl
      | cons b bs => exact h [] a b (bs ++ [z]) (by simp)
    rw [ht]
    ring

private theorem lap_sum {k : ℕ} (f : List (Vec (k + 1)) → ℂ) (xs : List (Vec (k + 1))) :
    lap f xs = ∑ i : Fin xs.length, (-1) ^ i.val * xs[i] 0 * f (xs.eraseIdx i.val) := by
  induction xs generalizing f with
  | nil => simp [lap]
  | cons a xs ih =>
    rw [lap, ih]
    simp only [List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero, List.eraseIdx_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, pow_succ, mul_neg_one,
      neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    rfl

private def tailMatrix {k : ℕ} (l : List (Vec (k + 1))) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => (l[i.val]?.getD 0) j.succ

private theorem primitive_val {k : ℕ} (l : List (Vec (k + 1))) :
    liftCochain (primitive k) l = (tailMatrix l).det := rfl

private theorem primitive_factors (k : ℕ) : Factors (liftCochain (primitive k)) k := by
  intro pre a b post hl
  simp only [primitive_val]
  have hi : pre.length < k := by omega
  let i : Fin k := ⟨pre.length, hi⟩
  have hset : (pre ++ b :: post).set pre.length (product a b) = pre ++ product a b :: post := by
    simp [List.set_append_right]
  have hr : tailMatrix (pre ++ product a b :: post) =
      (tailMatrix (pre ++ b :: post)).updateRow i (a 0 • tailMatrix (pre ++ b :: post) i) := by
    ext j c
    rw [← hset]
    by_cases hj : j = i
    · subst j
      simp [i, tailMatrix, List.getElem?_set_self, List.getElem?_append_right, product]
    · have hv : j.val ≠ pre.length := fun he => hj (Fin.ext he)
      rw [Matrix.updateRow_ne hj]
      change ((pre ++ b :: post).set pre.length (product a b))[j.val]?.getD 0 c.succ = _
      rw [List.getElem?_set_ne (Ne.symm hv)]
      rfl
  rw [hr, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

private theorem bilinear_product (k : ℕ) : Bilinear (product (k := k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intros
    ext j
    refine Fin.cases ?_ (fun t => ?_) j <;> simp [product, add_mul, mul_add] <;> ring

private theorem not_assoc_product (k : ℕ) (hk : 1 ≤ k) : ¬ IsAssociative (product (k := k)) := by
  intro h
  let e : Vec (k + 1) := Fin.cons 1 (fun _ => 0)
  let w : Vec (k + 1) := Fin.cons 0 (fun _ => 1)
  let j : Fin k := ⟨0, by omega⟩
  have hh := congrFun (h e e w) j.succ
  simp [product, e, w] at hh

private theorem erase_tailMatrix {k : ℕ} (x : Fin (k + 1) → Vec (k + 1))
    (i : Fin (k + 1)) : tailMatrix ((List.ofFn x).eraseIdx i.val) =
      Matrix.submatrix x i.succAbove Fin.succ := by
  ext j c
  change ((List.ofFn x).eraseIdx i.val)[j.val]?.getD 0 c.succ = x (i.succAbove j) c.succ
  by_cases h : j.val < i.val
  · rw [List.getElem?_eraseIdx_of_lt h, List.getElem?_ofFn, dif_pos (by omega),
      Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [List.getElem?_eraseIdx_of_ge (by omega), List.getElem?_ofFn, dif_pos (by omega),
      Fin.succAbove_of_le_castSucc _ _ (by exact Nat.le_of_not_gt h)]
    rfl

private theorem primitive_differential {k : ℕ} (hk : 1 ≤ k)
    (x : Fin (k + 1) → Vec (k + 1)) :
    differential product (liftCochain (primitive k)) (List.ofFn x) = Matrix.det x := by
  let f := liftCochain (primitive k)
  let xs : List (Vec (k + 1)) := List.ofFn fun j : Fin k => x j.castSucc
  let z := x (Fin.last k)
  have hx : xs.length = k := List.length_ofFn
  have he : List.ofFn x = xs ++ [z] := List.ofFn_succ_last
  have hfac : Factors f xs.length := hx.symm ▸ primitive_factors k
  have hc : cyclic product f (xs ++ [z]) = (-1) ^ xs.length * z 0 * f xs := by
    cases hs : xs with
    | nil => simp [hs] at hx; omega
    | cons a as =>
      rw [cyclic_snoc]
      have hh := hfac [] z a as (by simp [hs])
      simp only [List.nil_append] at hh
      rw [hh, List.length_cons, mul_assoc]
  have hd := Matrix.det_succ_column_zero (Matrix.of x)
  change Matrix.det x = _ at hd
  rw [he, differential, hc, ← lap_snoc f xs z hfac, ← he, lap_sum, hd]
  apply Fintype.sum_equiv (finCongr List.length_ofFn)
  intro i
  have hi : i.val < k + 1 := calc
    i.val < (List.ofFn x).length := i.isLt
    _ = k + 1 := List.length_ofFn
  change (-1 : ℂ) ^ i.val * (List.ofFn x)[i.val] 0 * f ((List.ofFn x).eraseIdx i.val) =
    (-1) ^ i.val * x ⟨i.val, hi⟩ 0 * (Matrix.submatrix x (⟨i.val, hi⟩ : Fin (k + 1)).succAbove Fin.succ).det
  rw [List.getElem_ofFn]
  have ht := congrArg Matrix.det (erase_tailMatrix x ⟨i.val, hi⟩)
  exact congrArg (fun q => (-1 : ℂ) ^ i.val * x ⟨i.val, hi⟩ 0 * q)
    ((primitive_val _).trans ht)

private theorem associative_impossible (k : ℕ) (hk : 2 ≤ k)
    (m : Vec (k + 1) → Vec (k + 1) → Vec (k + 1)) (e : Vec (k + 1))
    (hb : Bilinear m) (hm : IsAssociative m) (ul : ∀ x, m e x = x) (ur : ∀ x, m x e = x)
    (f : Cochain (k + 1) k)
    (hf : ∀ x : Fin (k + 1) → Vec (k + 1),
      differential m (liftCochain f) (List.ofFn x) = Matrix.det x) : False := by
  obtain ⟨q, rfl⟩ : ∃ q, k = q + 2 := ⟨k - 2, by omega⟩
  let j₀ : Fin (q + 2 + 1) := (0 : Fin (q + 2)).succ
  have hzero (A : Fin (q + 2 + 1) → Vec (q + 2 + 1)) (hA : A j₀ = e) : Matrix.det A = 0 := by
    let w : Fin (q + 1) → Vec (q + 2 + 1) := fun j => A j.succ.succ
    let xs := List.ofFn (fun j : Fin q => w j.castSucc)
    have hshape : List.ofFn A = A 0 :: e :: xs ++ [w (Fin.last q)] := by
      rw [List.ofFn_succ, List.ofFn_succ, show A (0 : Fin (q + 2)).succ = e from hA]
      have hw : List.ofFn w = xs ++ [w (Fin.last q)] := List.ofFn_succ_last
      change A 0 :: e :: List.ofFn w = _
      rw [hw]
      rfl
    have hh := determinant_zero_of_units m e hm ul ur f hf xs (w (Fin.last q)) (A 0)
      (by simp [xs])
    rw [← hshape, listMatrix_ofFn] at hh
    exact hh
  have he : e = 0 := by
    funext i
    let A : Matrix (Fin (q + 2 + 1)) (Fin (q + 2 + 1)) ℂ := (1 : Matrix _ _ ℂ).updateRow i e
    let σ := Equiv.swap j₀ i
    have hz := hzero (A.submatrix σ id) (by
      change A (σ j₀) = e
      rw [Equiv.swap_apply_left]
      exact Matrix.updateRow_self)
    rw [Matrix.det_permute] at hz
    have hsign : ((↑(Equiv.Perm.sign σ) : ℤ) : ℂ) ≠ 0 := by
      exact Int.cast_ne_zero.mpr (Units.ne_zero _)
    have ha := (mul_eq_zero.mp hz).resolve_left hsign
    have hsum : (∑ j, e j • (1 : Matrix (Fin (q + 2 + 1)) (Fin (q + 2 + 1)) ℂ) j) = e := by
      funext c
      simp [Finset.sum_apply, Pi.smul_apply, Matrix.one_apply, mul_ite]
    have hd := Matrix.det_updateRow_sum (1 : Matrix (Fin (q + 2 + 1)) (Fin (q + 2 + 1)) ℂ) i e
    rw [hsum, Matrix.det_one, smul_eq_mul, mul_one] at hd
    exact hd.symm.trans ha
  let v : Vec (q + 2 + 1) := 1
  have h := hb.1 e e v
  rw [he, add_zero] at h
  have hv := ul v
  rw [he] at hv
  rw [hv] at h
  have hcoord := congrFun h 0
  norm_num [v] at hcoord

/-- In dimension one there are no product faces, and the determinant of the
identity matrix is nonzero. -/
private theorem dimension_one_impossible (mul : Vec 1 → Vec 1 → Vec 1)
    (f : Cochain 1 0)
    (hf : ∀ x : Fin 1 → Vec 1,
      differential mul (liftCochain f) (List.ofFn x) = Matrix.det x) : False := by
  let I : Matrix (Fin 1) (Fin 1) ℂ := 1
  have h := hf I
  change differential mul (liftCochain f) [I 0] = Matrix.det I at h
  simpa [differential, bar, cyclic, I] using h

end OMA.S_mo_256099

theorem OMA.solution : type_of% @OMA.S_mo_256099.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk m e hb hm ul ur h
    obtain ⟨f, hf⟩ := h
    exact OMA.S_mo_256099.associative_impossible k hk m e hb hm ul ur f hf
  · intro k hk
    exact ⟨OMA.S_mo_256099.bilinear_product k, OMA.S_mo_256099.not_assoc_product k hk,
      OMA.S_mo_256099.primitive_differential hk⟩
  · rintro mul ⟨f, hf⟩
    exact OMA.S_mo_256099.dimension_one_impossible mul f hf
