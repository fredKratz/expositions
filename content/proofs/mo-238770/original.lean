import OMAStatements.S_mo_238770

-- Credit: @AgenticEdge-CA
/-
Let X and Y be the nonabelian groups of orders 21 and 39. In A = X × Y,
take the inverse images of the diagonal and the antidiagonal of T = C₃ × C₃.
These are distinguished by the simultaneous conjugation actions on their
7- and 13-subgroups. Glue A along T to C₃ × B, where B is an infinite
acyclic permutation group containing C₃. Both inverse images then induce
integral homology isomorphisms into the resulting amalgam.

The chain calculations below use homogeneous tuples. The map dec passes
to successive quotients and Hit relates these chains to Mathlib homology.
-/
open CategoryTheory OMA.S_mo_238770
namespace Twin

abbrev C := Multiplicative (ZMod 3)
abbrev N (p : ℕ) := Multiplicative (ZMod p)

def rotation {p : ℕ} [NeZero p] (r : ZMod p) (hr : r ^ 3 = 1) :
    C →* MulAut (N p) := by
  let u (i : C) : ZMod p := r ^ i.toAdd.val
  have hm (i j : C) : u (i * j) = u i * u j := by
    change r ^ (i.toAdd + j.toAdd).val = _ * _
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hr, pow_add]
  have hu : u 1 = 1 := pow_zero r
  let a (i : C) (x : N p) : N p := Multiplicative.ofAdd (u i * x.toAdd)
  have inv (i : C) (x : N p) : a i⁻¹ (a i x) = x := by
    change Multiplicative.ofAdd (u i⁻¹ * (u i * x.toAdd)) = x
    rw [← mul_assoc, ← hm, inv_mul_cancel, hu, one_mul]
    rfl
  refine ⟨⟨fun i => ⟨⟨a i, a i⁻¹, inv i, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro x
    simpa only [inv_inv] using inv i⁻¹ x
  · intro x y
    exact congrArg Multiplicative.ofAdd (mul_add (u i) x.toAdd y.toAdd)
  · apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd (u 1 * x.toAdd) = x
    rw [hu, one_mul]
    rfl
  · intro i j
    apply MulEquiv.ext
    intro x
    exact congrArg Multiplicative.ofAdd (show u (i*j) * x.toAdd = u i * (u j * x.toAdd) by
      rw [hm, mul_assoc])

abbrev X := N 7 ⋊[rotation (2 : ZMod 7) (by decide)] C
abbrev Y := N 13 ⋊[rotation (3 : ZMod 13) (by decide)] C
abbrev A := X × Y
abbrev T := C × C

def pair (e : C ≃* C) : Subgroup A where
  carrier := {a | e a.1.right = a.2.right}
  one_mem' := e.map_one
  mul_mem' := by
    intro a b ha hb
    exact (map_mul e a.1.right b.1.right).trans (congrArg₂ (· * ·) ha hb)
  inv_mem' := by
    intro a ha
    exact (map_inv e a.1.right).trans (congrArg Inv.inv ha)

abbrev plus : C ≃* C := MulEquiv.refl C
abbrev minus : C ≃* C := MulEquiv.inv C

def splitPair (e : C ≃* C) : pair e ≃ N 7 × N 13 × C where
  toFun a := (a.val.1.left, a.val.2.left, a.val.1.right)
  invFun z := ⟨(⟨z.1, z.2.2⟩, ⟨z.2.1, e z.2.2⟩), rfl⟩
  left_inv a := Subtype.ext (Prod.ext rfl (SemidirectProduct.ext rfl a.property))
  right_inv _ := rfl

instance finitePair (e : C ≃* C) : Finite (pair e) := Finite.of_injective _ (splitPair e).injective

def topPair (e : C ≃* C) : C →* pair e where
  toFun c := ⟨(⟨1,c⟩, ⟨1,e c⟩), rfl⟩
  map_one' := Subtype.ext (Prod.ext rfl (SemidirectProduct.ext rfl e.map_one))
  map_mul' i j := Subtype.ext (Prod.ext
    (SemidirectProduct.ext (by simp) rfl)
    (SemidirectProduct.ext (by simp) (map_mul e i j)))

def gen : C := Multiplicative.ofAdd 1

set_option maxHeartbeats 1800000 in
theorem acts (x : pair plus) :
    (x ^ 7 = 1 → topPair plus gen * x = x ^ 2 * topPair plus gen) ∧
    (x ^ 13 = 1 → topPair plus gen * x = x ^ 3 * topPair plus gen) := by
  have hx : ∀ (a : N 7) (c : C), let z : X := ⟨a,c⟩;
      let g : X := ⟨1,gen⟩;
      (z ^ 7 = 1 → g * z = z ^ 2 * g) ∧ (z ^ 13 = 1 → g * z = z ^ 3 * g) := by
    decide +kernel
  have hy : ∀ (a : N 13) (c : C), let z : Y := ⟨a,c⟩;
      let g : Y := ⟨1,gen⟩;
      (z ^ 7 = 1 → g * z = z ^ 2 * g) ∧ (z ^ 13 = 1 → g * z = z ^ 3 * g) := by
    decide +kernel
  let p := (MonoidHom.fst X Y).comp (pair plus).subtype
  let q := (MonoidHom.snd X Y).comp (pair plus).subtype
  constructor
  · intro h
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change p (topPair plus gen * x) = p (x ^ 2 * topPair plus gen)
      rw [map_mul, map_mul, map_pow]
      exact ((hx x.val.1.left x.val.1.right).1 ((map_pow p x 7).symm.trans ((congrArg p h).trans p.map_one)))
    · change q (topPair plus gen * x) = q (x ^ 2 * topPair plus gen)
      rw [map_mul, map_mul, map_pow]
      exact ((hy x.val.2.left x.val.2.right).1 ((map_pow q x 7).symm.trans ((congrArg q h).trans q.map_one)))
  · intro h
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change p (topPair plus gen * x) = p (x ^ 3 * topPair plus gen)
      rw [map_mul, map_mul, map_pow]
      exact ((hx x.val.1.left x.val.1.right).2 ((map_pow p x 13).symm.trans ((congrArg p h).trans p.map_one)))
    · change q (topPair plus gen * x) = q (x ^ 3 * topPair plus gen)
      rw [map_mul, map_mul, map_pow]
      exact ((hy x.val.2.left x.val.2.right).2 ((map_pow q x 13).symm.trans ((congrArg q h).trans q.map_one)))

def u : pair minus := ⟨(⟨Multiplicative.ofAdd 1, 1⟩, 1), rfl⟩
def v : pair minus := ⟨(1, ⟨Multiplicative.ofAdd 1, 1⟩), rfl⟩

set_option maxHeartbeats 1200000 in
theorem distinct : ¬ Nonempty (pair plus ≃* pair minus) := by
  rintro ⟨e⟩
  have hu : u ^ 7 = 1 := by apply Subtype.ext; decide +kernel
  have hv : v ^ 13 = 1 := by apply Subtype.ext; decide +kernel
  let g := e (topPair plus gen)
  have a : g * u = u ^ 2 * g := by
    apply e.symm.injective
    simpa only [g, map_mul, map_pow, MulEquiv.symm_apply_apply] using
      (acts (e.symm u)).1 (by rw [← map_pow, hu, map_one])
  have b : g * v = v ^ 3 * g := by
    apply e.symm.injective
    simpa only [g, map_mul, map_pow, MulEquiv.symm_apply_apply] using
      (acts (e.symm v)).2 (by rw [← map_pow, hv, map_one])
  have ha : ∀ (x : N 7) (c : C), let z : X := ⟨x,c⟩;
      z * u.val.1 = (u ^ 2).val.1 * z → c = gen := by decide +kernel
  have hb : ∀ (y : N 13) (c : C), let z : Y := ⟨y,c⟩;
      z * v.val.2 = (v ^ 3).val.2 * z → c = gen := by decide +kernel
  have ag := ha g.val.1.left g.val.1.right (congrArg (fun t : pair minus => t.val.1) a)
  have bg := hb g.val.2.left g.val.2.right (congrArg (fun t : pair minus => t.val.2) b)
  exact (by decide : minus gen ≠ gen) ((congrArg minus ag.symm).trans (g.property.trans bg))

noncomputable section
variable {D E F : Type} [Group D] [Group E] [Group F]

abbrev H (D : Type) [Group D] (n : ℕ) := groupHomology (Rep.trivial ℤ D ℤ) n
def M (f : D →* E) (n : ℕ) : H D n ⟶ H E n :=
  groupHomology.map (A := Rep.trivial ℤ D ℤ) (B := Rep.trivial ℤ E ℤ) f (𝟙 _) n

theorem compM (g : E →* F) (f : D →* E) (n : ℕ) (z : H D n) :
    M g n (M f n z) = M (g.comp f) n z := by
  have h : M (g.comp f) n = M f n ≫ M g n :=
    groupHomology.map_comp (A := Rep.trivial ℤ D ℤ) (B := Rep.trivial ℤ E ℤ)
      (C := Rep.trivial ℤ F ℤ) f g (𝟙 _) (𝟙 _) n
  rw [h]
  rfl

theorem retractM (g : E →* D) (f : D →* E) (h : ∀ x, g (f x) = x)
    (n : ℕ) (z : H D n) : M g n (M f n z) = z := by
  rw [compM, show g.comp f = MonoidHom.id D from MonoidHom.ext h]
  have he : M (MonoidHom.id D) n = 𝟙 _ := groupHomology.map_id _ 
  rw [he]
  rfl

def tx : C →* X := SemidirectProduct.inr
def ty : C →* Y := SemidirectProduct.inr
def px : X →* C := SemidirectProduct.rightHom
def py : Y →* C := SemidirectProduct.rightHom
def j : T →* A := tx.prodMap ty
def r : A →* T := px.prodMap py
def q : T →* C := MonoidHom.fst C C
def l (e : C ≃* C) : C →* T := (MonoidHom.id C).prod e.toMonoidHom
def k (e : C ≃* C) := (pair e).subtype
def d (e : C ≃* C) : pair e →* C := q.comp (r.comp (k e))
def ax (e : C ≃* C) : X →* pair e :=
  ((MonoidHom.id X).prod (ty.comp (e.toMonoidHom.comp px))).codRestrict (pair e) (fun _ => rfl)
def ay (e : C ≃* C) : Y →* pair e :=
  ((tx.comp (e.symm.toMonoidHom.comp py)).prod (MonoidHom.id Y)).codRestrict (pair e)
    (fun y => e.apply_symm_apply (py y))
def bx (e : C ≃* C) := (MonoidHom.fst X Y).comp (k e)
def byy (e : C ≃* C) := (MonoidHom.snd X Y).comp (k e)


namespace Bar
open Finsupp
abbrev L (D : Type) (n : ℕ) := (Fin n → D) →₀ ℤ
variable {n m : ℕ}
def b (s : Fin n → D) : L D n := single s 1
def extend {V : Type} [AddCommGroup V] (w : (Fin n → D) → V) : L D n →ₗ[ℤ] V :=
  Finsupp.linearCombination ℤ w

@[simp] lemma extend_b {V : Type} [AddCommGroup V] (w : (Fin n → D) → V) (s : Fin n → D) :
    extend w (b s) = w s := by simp [extend,b]

lemma step {P : L D n → Prop} (x : L D n) (z : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (sm : ∀ (a : ℤ) x, P x → P (a • x))
    (gen : ∀ s, P (b s)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact z
  | add x y hx hy => exact add x y hx hy
  | single i a => simpa [b, Finsupp.smul_single] using sm a (b i) (gen i)

lemma extL {V : Type} [AddCommGroup V] {f g : L D n →ₗ[ℤ] V}
    (h : ∀ t, f (b t) = g (b t)) : f = g := by
  apply LinearMap.ext
  intro x
  exact step (P := fun x => f x = g x) x (by simp)
    (by intros; simp_all only [map_add]) (by intros; simp_all only [map_smul]) h

def send (f : D → E) : L D n →ₗ[ℤ] L E n := extend fun s => b (f ∘ s)
def tr (g : D) : L D n →ₗ[ℤ] L D n := send (g * ·)
def bd : L D (n+1) →ₗ[ℤ] L D n :=
  extend fun s => ∑ i : Fin (n+1), (-1:ℤ)^i.val • b (s ∘ i.succAbove)
def pre (g : D) : L D n →ₗ[ℤ] L D (n+1) := extend fun s => b (Fin.cons g s)

@[simp] lemma send_b (f : D → E) (s : Fin n → D) : send f (b s) = b (f ∘ s) := extend_b _ _
@[simp] lemma tr_b (g : D) (s : Fin n → D) : tr g (b s) = b (g • s) := extend_b _ _
@[simp] lemma pre_b (g : D) (s : Fin n → D) : pre g (b s) = b (Fin.cons g s) := extend_b _ _
lemma bd_b (s : Fin (n+1) → D) :
    bd (b s) = ∑ i : Fin (n+1), (-1:ℤ)^i.val • b (s ∘ i.succAbove) := extend_b _ _

lemma send_send (f : E → F) (g : D → E) (x : L D n) :
    send f (send g x) = send (f ∘ g) x := by
  exact LinearMap.congr_fun (show (send f).comp (send g) = (send (n:=n) (f ∘ g)) from
    extL fun s => by simp [Function.comp_assoc]) x

@[simp] lemma send_id (x : L D n) : send id x = x := by
  exact LinearMap.congr_fun (show send (n:=n) (id : D → D) = LinearMap.id from
    extL fun s => by simp) x

lemma tr_tr (g h : D) (x : L D n) : tr g (tr h x) = tr (g*h) x := by
  unfold tr
  rw [send_send]
  rw [show (g * ·) ∘ (h * ·) = (g*h * ·) from funext fun t => (mul_assoc g h t).symm]

@[simp] lemma tr_one (x : L D n) : tr 1 x = x := by
  unfold tr
  rw [show ((1:D) * ·) = id from funext one_mul, send_id]

lemma bd_send (f : D → E) (x : L D (n+1)) : bd (send f x) = send f (bd x) := by
  exact LinearMap.congr_fun (show bd.comp (send f) = (send f).comp (bd (n:=n)) from
    extL fun s => by simp [bd_b,map_sum, Function.comp_assoc]) x

lemma bd_tr (g : D) (x : L D (n+1)) : bd (tr g x) = tr g (bd x) := bd_send _ _

lemma bd_pre (g : D) (x : L D (n+1)) : bd (pre g x) = x - pre g (bd x) := by
  have h : bd.comp (pre g) = LinearMap.id - (pre g).comp (bd (n:=n)) := by
    apply extL
    intro s
    have key (i : Fin (n+1)) :
        (Fin.cons g s : Fin (n+2) → D) ∘ i.succ.succAbove =
        Fin.cons g (s ∘ i.succAbove) := by
      funext k
      cases k using Fin.cases <;> simp
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, pre_b, bd_b]
    rw [Fin.sum_univ_succ]
    simp [key, map_sum, pow_succ, sub_eq_add_neg]
  exact LinearMap.congr_fun h x

lemma bd_bd (x : L D (n+2)) : bd (bd x) = 0 := by
  induction n with
  | zero =>
    refine step (P := fun x => bd (bd x) = 0) x (by simp) (by intros; simp_all only [map_add,add_zero])
      (by intros; simp_all only [map_smul,smul_zero]) ?_
    intro s
    simp [bd_b, Fin.sum_univ_two, Subsingleton.elim (α := Fin 0 → D) _ (fun _ => 1)]
  | succ n ih =>
    refine step (P := fun x => bd (bd x) = 0) x (by simp) (by intros; simp_all only [map_add,add_zero])
      (by intros; simp_all only [map_smul,smul_zero]) ?_
    intro s
    rw [← Fin.cons_self_tail s, ← pre_b, bd_pre, map_sub, bd_pre, ih, map_zero, sub_zero, sub_self]

-- Relations for coinvariants under the image of f acting by left translation.
def R (f : D →* E) (n : ℕ) : Submodule ℤ (L E n) :=
  Submodule.span ℤ {z | ∃ (g : D) (x : L E n), z = tr (f g) x - x}

lemma diff (f : D →* E) (g : D) (x : L E n) : tr (f g) x - x ∈ R f n :=
  Submodule.subset_span ⟨g,x,rfl⟩

lemma Rmap {D' E' : Type} [Group D'] [Group E'] {f : D →* E} {f' : D' →* E'}
    (w : L E n →ₗ[ℤ] L E' m) (h : ∀ g x, w (tr (f g) x) - w x ∈ R f' m)
    {x : L E n} (hx : x ∈ R f n) : w x ∈ R f' m := by
  suffices R f n ≤ (R f' m).comap w from this hx
  apply Submodule.span_le.mpr
  rintro _ ⟨g,y,rfl⟩
  change w (tr (f g) y - y) ∈ R f' m
  rw [map_sub]
  exact h g y

lemma Rbd {f : D →* E} {x : L E (n+1)} (hx : x ∈ R f (n+1)) : bd x ∈ R f n :=
  Rmap bd (fun g y => by rw [bd_tr]; exact diff _ _ _) hx

def dec : L D (n+1) →ₗ[ℤ] L D n :=
  extend fun s => b (fun i : Fin n => (s i.castSucc)⁻¹ * s i.succ)
def enc : L D n →ₗ[ℤ] L D (n+1) := extend fun s => b (Fin.partialProd s)

lemma dec_b (s : Fin (n+1) → D) :
    dec (b s) = b (fun i : Fin n => (s i.castSucc)⁻¹ * s i.succ) := extend_b _ _
lemma dec_tr (g : D) (x : L D (n+1)) : dec (tr g x) = dec x := by
  exact LinearMap.congr_fun (show dec.comp (tr g) = dec (n:=n) from
    extL fun s => by simp [dec_b]) x
@[simp] lemma dec_enc (x : L D n) : dec (enc x) = x := by
  exact LinearMap.congr_fun (show dec.comp enc = (LinearMap.id : L D n →ₗ[ℤ] _) from
    extL fun s => by simp [enc, dec_b, Fin.partialProd_right_inv]) x

abbrev U (D : Type) [Group D] (n : ℕ) := R (MonoidHom.id D) n

lemma dec_zero {x : L D (n+1)} : dec x = 0 ↔ x ∈ U D (n+1) := by
  constructor
  · intro hx
    have h : x - enc (dec x) ∈ U D (n+1) := by
      refine step (P := fun x => x - enc (dec x) ∈ U D (n+1)) x (by simp) ?_ ?_ ?_
      · intro a c ha hc
        rw [map_add, map_add, add_sub_add_comm]
        exact Submodule.add_mem _ ha hc
      · intro a c hc
        rw [map_smul, map_smul, ← smul_sub]
        exact Submodule.smul_mem _ _ hc
      · intro s
        rw [dec_b, enc, extend_b]
        have ht := diff (MonoidHom.id D) (s 0)
          (b (Fin.partialProd fun i : Fin n => (s i.castSucc)⁻¹ * s i.succ))
        rw [MonoidHom.id_apply, tr_b, Fin.partialProd_left_inv] at ht
        exact ht
    simpa [hx] using h
  · intro hx
    suffices U D (n+1) ≤ LinearMap.ker dec from this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨g,y,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, dec_tr, sub_self]

abbrev V (D : Type) [Group D] := Rep.trivial ℤ D ℤ
abbrev barD (D : Type) [Group D] (n : ℕ) : L D (n+1) →ₗ[ℤ] L D n :=
  (groupHomology.inhomogeneousChains.d (V D) n).hom

lemma dec_bd (x : L D (n+2)) : dec (bd x) = barD D n (dec x) := by
  have hh : dec.comp bd = (barD D n).comp dec := by
    apply extL
    intro s
    let g : Fin (n+1) → D := fun i => (s i.castSucc)⁻¹ * s i.succ
    have hs : b s = tr (s 0) (b (Fin.partialProd g)) := by
      rw [tr_b, Fin.partialProd_left_inv]
    simp only [LinearMap.comp_apply]
    rw [hs, bd_tr, dec_tr, dec_tr, dec_b, show
      (fun i : Fin (n+1) => (Fin.partialProd g i.castSucc)⁻¹ * Fin.partialProd g i.succ) = g
      from funext (Fin.partialProd_right_inv g)]
    have hh0 : (Fin.partialProd g ∘ (0 : Fin (n+2)).succAbove) =
        g 0 • Fin.partialProd (Fin.tail g) := by funext i; simp [Fin.partialProd_succ']
    rw [bd_b, Fin.sum_univ_succ, hh0, ← tr_b]
    simp only [map_add, map_sum, map_smul, dec_tr, ← Fin.partialProd_contractNth,
      dec_b, Fin.partialProd_right_inv, Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
    change _ = groupHomology.inhomogeneousChains.d (V D) n (single g 1)
    rw [groupHomology.inhomogeneousChains.d_single]
    rfl
  exact LinearMap.congr_fun hh x

abbrev cm (f : D →* E) :=
  groupHomology.chainsMap (A := V D) (B := V E) f (𝟙 _) 
lemma dec_send (f : D →* E) (x : L D (n+1)) :
    dec (send f x) = (cm f).f n (dec x) := by
  have hh : dec.comp (send f) = ((cm f).f n).hom.comp dec := by
    apply extL
    intro s
    rw [LinearMap.comp_apply, send_b, dec_b, LinearMap.comp_apply, dec_b]
    refine Eq.trans ?_ (groupHomology.chainsMap_f_single (A:=V D) (B:=V E)
      f (𝟙 _) n (fun i : Fin n => (s i.castSucc)⁻¹ * s i.succ) 1).symm
    exact congrArg b (funext fun i => by simp)
  exact LinearMap.congr_fun hh x

open groupHomology
abbrev Z (f : D →* E) (x : L E (n+2)) := bd x ∈ R f (n+1)
def Hit (x : L D (n+2)) (z : H D (n+1)) :=
  ∃ c : cycles (V D) (n+1), iCycles (V D) (n+1) c = dec x ∧ π (V D) (n+1) c = z

lemma Hit.cycle {x : L D (n+2)} {z : H D (n+1)} (h : Hit x z) : Z (MonoidHom.id D) x := by
  obtain ⟨c,hc,rfl⟩ := h
  apply dec_zero.mp
  rw [dec_bd, ← hc]
  let P := inhomogeneousChains (V D)
  have hh := P.iCycles_d (n+1) n
  unfold P at hh
  rw [inhomogeneousChains.d_def] at hh
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) c

lemma hit_of_cycle {x : L D (n+2)} (h : Z (MonoidHom.id D) x) : ∃ z, Hit x z := by
  have hz := dec_zero.mpr h
  rw [dec_bd] at hz
  let c := cyclesMk (A := V D) (n+1) n (by simp) (dec x) (by rw [inhomogeneousChains.d_def]; exact hz)
  exact ⟨_,c,iCycles_mk _ _ _,rfl⟩

lemma hit_surj (z : H D (n+1)) : ∃ x, Hit x z := by
  induction z using groupHomology_induction_on with
  | h c => exact ⟨enc (iCycles (V D) (n+1) c), c, (dec_enc _).symm,rfl⟩

lemma Hit.send {x : L D (n+2)} {z : H D (n+1)} (h : Hit x z) (f : D →* E) :
    Hit (Bar.send f x) (M f (n+1) z) := by
  obtain ⟨c,hc,rfl⟩ := h
  refine ⟨HomologicalComplex.cyclesMap (cm f) _ c, ?_, ?_⟩
  · rw [dec_send, ← hc]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.cyclesMap_i (cm f) (n+1))) c
  · exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
      (π_map (A := V D) (B := V E) f (𝟙 _) (n+1)).symm) c

lemma Hit.sub {x y : L D (n+2)} {z w : H D (n+1)} (h : Hit x z) (k : Hit y w) :
    Hit (x-y) (z-w) := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨d,hd,rfl⟩ := k
  exact ⟨c-d,by rw [map_sub,map_sub,hc,hd],map_sub _ _ _⟩

def Null (f : D →* E) (x : L E (n+1)) := ∃ y, x - bd y ∈ R f (n+1)

lemma Hit.null {x : L D (n+2)} {z : H D (n+1)} (h : Hit x z) :
    z = 0 ↔ Null (MonoidHom.id D) x := by
  obtain ⟨c,hc,rfl⟩ := h
  let P := inhomogeneousChains (V D)
  let S := ShortComplex.mk (P.toCycles (n+2) (n+1)) (P.homologyπ (n+1))
    (P.toCycles_comp_homologyπ _ _)
  have he : S.Exact := S.exact_of_g_is_cokernel (P.homologyIsCokernel _ _ (by simp))
  have hz : π (V D) (n+1) c = 0 ↔ ∃ y : L D (n+2), barD D (n+1) y = dec x := by
    change c ∈ LinearMap.ker S.g.hom ↔ _
    rw [← he.moduleCat_range_eq_ker]
    have key (y : L D (n+2)) : iCycles (V D) (n+1) (S.f y) = barD D (n+1) y :=
      by
        have hh := P.toCycles_i (n+2) (n+1)
        unfold P at hh
        rw [inhomogeneousChains.d_def] at hh
        exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hh) y
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y, (key y).symm.trans hc⟩
    · rintro ⟨y,hy⟩
      refine ⟨y, (ModuleCat.mono_iff_injective (iCycles (V D) (n+1))).mp inferInstance ?_⟩
      exact (key y).trans (hy.trans hc.symm)
  rw [hz]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨enc y, dec_zero.mp (by rw [map_sub,dec_bd,dec_enc,hy,sub_self])⟩
  · rintro ⟨y,hy⟩
    have hh := dec_zero.mpr hy
    rw [map_sub,dec_bd,sub_eq_zero] at hh
    exact ⟨dec y, hh.symm⟩

variable {D' E' : Type} [Group D'] [Group E']
lemma equivRet (f : D →* E) (hf : Function.Injective f) :
    ∃ a : E → D, ∀ g x, a (f g * x) = g * a x := by
  have hh (x : E) : x * (QuotientGroup.mk x⁻¹ : E ⧸ f.range).out ∈ f.range := by
    obtain ⟨y,hy⟩ := QuotientGroup.mk_out_eq_mul f.range x⁻¹
    rw [hy, mul_inv_cancel_left]
    exact y.property
  choose a ha using (show ∀ x : E, ∃ g, f g =
      x * (QuotientGroup.mk x⁻¹ : E ⧸ f.range).out from hh)
  refine ⟨a, fun g x => hf ?_⟩
  rw [ha, map_mul, ha, mul_inv_rev,
    QuotientGroup.mk_mul_of_mem _ (show (f g)⁻¹ ∈ f.range from ⟨g⁻¹, map_inv f g⟩), mul_assoc]

lemma send_tr {a : E → E'} {g : E} {h : E'} (ha : ∀ x, a (g*x) = h*a x) (x : L E n) :
    send a (tr g x) = tr h (send a x) := by
  unfold tr
  rw [send_send, send_send, show a ∘ (g * ·) = (h * ·) ∘ a from funext ha]

lemma Rsend {f : D →* E} {g : D' →* E'} {a : E → E'}
    (ha : ∀ d, ∃ d', ∀ x, a (f d * x) = g d' * a x)
    {x : L E n} (hx : x ∈ R f n) : send a x ∈ R g n := by
  refine Rmap _ ?_ hx
  intro d y
  obtain ⟨d',hd'⟩ := ha d
  rw [send_tr hd']
  exact diff _ _ _

lemma tr_pre (h g : D) (x : L D n) : tr h (pre g x) = pre (h*g) (tr h x) := by
  have hh : (tr h).comp (pre g) = (pre (h*g)).comp (tr (n:=n) h) := by
    apply extL
    intro t
    simp only [LinearMap.comp_apply, pre_b, tr_b]
    exact congrArg b (funext fun k => by cases k using Fin.cases <;> simp)
  exact LinearMap.congr_fun hh x

def Cov (f : D →* E) (g : D →* E') (w : L E n →ₗ[ℤ] L E' m) :=
  ∀ d x, w (tr (f d) x) = tr (g d) (w x)

lemma Cov.rel {f : D →* E} {g : D →* E'} {w : L E n →ₗ[ℤ] L E' m}
    (h : Cov f g w) {x} (hx : x ∈ R f n) : w x ∈ R g m :=
  Rmap w (fun d y => by rw [h d]; exact diff _ _ _) hx

lemma fill {f : D →* E} {g : D →* E'} (w : L E (n+1) →ₗ[ℤ] L E' (n+1))
    (hw : Cov f g w) (hz : ∀ x, bd (w x) = 0) (a : E → E')
    (ha : ∀ d x, a (f d * x) = g d * a x) :
    ∃ u : L E (n+1) →ₗ[ℤ] L E' (n+2), Cov f g u ∧ ∀ x, bd (u x) = w x := by
  let u := extend fun s : Fin (n+1) → E => pre (a (s 0)) (w (b s))
  refine ⟨u, ?_, ?_⟩
  · intro d x
    have he : u.comp (tr (f d)) = (tr (g d)).comp u := by
      apply extL
      intro s
      simp only [LinearMap.comp_apply, u, tr_b, extend_b, Pi.smul_apply, smul_eq_mul,
        ha, tr_pre, ← hw d, tr_b]
    exact LinearMap.congr_fun he x
  · have he : bd.comp u = w := by
      apply extL
      intro s
      simp only [LinearMap.comp_apply, u, extend_b, bd_pre, hz, map_zero, sub_zero]
    exact LinearMap.congr_fun he

lemma homotopy {f : D →* E} {g : D →* E'} {a c : E → E'}
    (ha : ∀ d x, a (f d * x) = g d * a x)
    (hc : ∀ d x, c (f d * x) = g d * c x) (n : ℕ) :
    ∃ (u : L E (n+1) →ₗ[ℤ] L E' (n+2)) (v : L E n →ₗ[ℤ] L E' (n+1)),
      Cov f g u ∧ Cov f g v ∧ ∀ x, bd (u x) = send a x - send c x - v (bd x) := by
  induction n with
  | zero =>
    have eq (x : L E 0) : send a x = send c x := by
      have ht : send (n:=0) a = send c :=
        extL fun s => by rw [send_b, send_b, Subsingleton.elim (a ∘ s) (c ∘ s)]
      rw [ht]
    obtain ⟨u,hu,h⟩ := fill (f:=f) (g:=g) (n:=0) (send a - send c)
      (fun d x => by simp only [LinearMap.sub_apply, send_tr (ha d), send_tr (hc d), map_sub])
      (fun x => by rw [LinearMap.sub_apply,map_sub,bd_send,bd_send,eq,sub_self]) a ha
    exact ⟨u,0,hu,fun d x => by simp,fun x => by simpa using h x⟩
  | succ n ih =>
    obtain ⟨v,w,hv,hw,h⟩ := ih
    obtain ⟨u,hu,hh⟩ := fill (f:=f) (g:=g) (send a - send c - v.comp bd)
      (fun d x => by simp only [LinearMap.sub_apply, LinearMap.comp_apply, send_tr (ha d),
        send_tr (hc d), map_sub, bd_tr, hv d])
      (fun x => by simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, bd_send,
        h, bd_bd, map_zero, sub_zero, sub_self]) a ha
    exact ⟨u,v,hu,hv,hh⟩

lemma homNull {f : D →* E} {g : D →* E'} {a c : E → E'}
    (ha : ∀ d x, a (f d * x) = g d * a x) (hc : ∀ d x, c (f d * x) = g d * c x)
    {x : L E (n+1)} (hx : bd x ∈ R f n) : Null g (send a x - send c x) := by
  obtain ⟨u,v,_,hv,h⟩ := homotopy ha hc n
  refine ⟨u x, ?_⟩
  rw [h, sub_sub_cancel]
  exact hv.rel hx

lemma Null.send {f : D →* E} {g : D' →* E'} {a : E → E'} {x : L E (n+1)}
    (h : Null f x) (ha : ∀ d, ∃ d', ∀ t, a (f d * t) = g d' * a t) :
    Null g (Bar.send a x) := by
  obtain ⟨y,hy⟩ := h
  exact ⟨Bar.send a y, by rw [bd_send, ← map_sub]; exact Rsend ha hy⟩

lemma Null.add {f : D →* E} {x y : L E (n+1)} (h : Null f x) (k : Null f y) :
    Null f (x+y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc⟩ := k
  exact ⟨a+c, by rw [map_add,add_sub_add_comm]; exact Submodule.add_mem _ ha hc⟩

lemma Null.sub {f : D →* E} {x y : L E (n+1)} (h : Null f x) (k : Null f y) :
    Null f (x-y) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc⟩ := k
  exact ⟨a-c, by rw [map_sub,sub_sub_sub_comm]; exact Submodule.sub_mem _ ha hc⟩

lemma Null.of_mem {f : D →* E} {x : L E (n+1)} (h : x ∈ R f (n+1)) :
    Null f x := ⟨0, by simpa using h⟩

lemma represent (f : D →* E) (hf : Function.Injective f) {x : L E (n+2)} (hx : Z f x) :
    ∃ (y : L D (n+2)) (z : H D (n+1)), Hit y z ∧ Null f (send f y - x) := by
  obtain ⟨a,ha⟩ := equivRet f hf
  have hc : Z (MonoidHom.id D) (send a x) := by
    unfold Z
    rw [bd_send]
    exact Rsend (fun d => ⟨d, ha d⟩) hx
  obtain ⟨z,hz⟩ := hit_of_cycle hc
  refine ⟨_,z,hz,?_⟩
  rw [send_send]
  have ht := homNull (f:=f) (g:=f) (a:=f ∘ a) (c:=id)
    (fun d t => by simp [ha]) (fun _ _ => rfl) hx
  rwa [send_id] at ht

lemma Null.up {f : D →* E} {x : L E (n+1)} (h : Null f x) :
    Null (MonoidHom.id E) x := by
  have ht := h.send (g:=MonoidHom.id E) (a:=id) (fun d => ⟨f d, fun _ => rfl⟩)
  rwa [send_id] at ht

lemma Hit.smul {x : L D (n+2)} {z : H D (n+1)} (h : Hit x z) (a : ℕ) :
    Hit (a • x) (a • z) := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨a • c,by rw [map_nsmul,map_nsmul,hc],map_nsmul _ _ _⟩

lemma zero_comp (f : D →* E) (g : E →* D) (x : H D 0) :
    M g 0 (M f 0 x) = x := by
  have hh : H0π (V D) ≫ M (g.comp f) 0 = H0π (V D) ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact (H0π_comp_map (A:=V D) (B:=V D) (g.comp f) (𝟙 _)).trans (Category.id_comp _)
  rw [compM,(cancel_epi (H0π (V D))).mp hh]
  rfl

lemma average (f : D →* E) [Fintype (E ⧸ f.range)] {x : L E (n+2)}
    (hx : Z (MonoidHom.id E) x) :
    ∃ y, Z f y ∧ y - Fintype.card (E ⧸ f.range) • x ∈ U E (n+2) := by
  let Q := E ⧸ f.range
  let w (m : ℕ) : L E m →ₗ[ℤ] L E m := ∑ t : E ⧸ f.range, tr t.out⁻¹
  have app (m : ℕ) (y : L E m) : w m y = ∑ t : E ⧸ f.range, tr t.out⁻¹ y := by
    simp [w,LinearMap.sum_apply]
  refine ⟨w _ x, ?_, ?_⟩
  · unfold Z
    rw [app,map_sum]
    simp only [bd_tr]
    rw [← app]
    refine Rmap _ ?_ hx
    intro g y
    rw [app, app]
    let e := MulAction.toPerm (β:=E ⧸ f.range) g⁻¹
    have eq : (∑ t : E ⧸ f.range, tr t.out⁻¹ y) =
        ∑ t : E ⧸ f.range, tr (e t).out⁻¹ y :=
      (Equiv.sum_comp e (fun t => tr t.out⁻¹ y)).symm
    rw [eq, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun t _ => ?_
    have ht : (t.out⁻¹ * g) * (e t).out ∈ f.range := by
      rw [show t.out⁻¹ * g = (g⁻¹ * t.out)⁻¹ by rw [mul_inv_rev,inv_inv], ← QuotientGroup.eq, QuotientGroup.out_eq']
      exact MulAction.Quotient.mk_smul_out f.range g⁻¹ t
    obtain ⟨a,ha⟩ := ht
    have hh := diff f a (tr (e t).out⁻¹ y)
    rw [ha, tr_tr, mul_inv_cancel_right] at hh
    rw [MonoidHom.id_apply,tr_tr]
    exact hh
  · rw [app, ← Finset.card_univ, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun t _ => diff (MonoidHom.id E) t.out⁻¹ x

lemma transferAux [Finite D] [Finite E] (f : D →* E) (hf : Function.Injective f)
    (m : ℕ) (hm : Nat.card E = m * Nat.card D) (n : ℕ) (z : H E n) :
    ∃ x, M f n x = m • z := by
  classical
  cases n with
  | zero => exact ⟨_,zero_comp (1 : E →* D) f (m • z)⟩
  | succ n =>
    letI := Fintype.ofFinite (E ⧸ f.range)
    have hc : Fintype.card (E ⧸ f.range) = m := by
      rw [← Nat.card_eq_fintype_card]
      have hcard : Nat.card f.range = Nat.card D := Nat.card_range_of_injective hf
      have hh := f.range.index_mul_card
      rw [hcard,hm] at hh
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hh
    obtain ⟨x,hx⟩ := hit_surj z
    obtain ⟨y,hy,hu⟩ := average f hx.cycle
    obtain ⟨t,w,ht,hw⟩ := represent f hf hy
    refine ⟨w, sub_eq_zero.mp (((ht.send f).sub (hx.smul m)).null.mpr ?_)⟩
    rw [hc] at hu
    have hh := hw.up.add (Null.of_mem hu)
    rwa [sub_add_sub_cancel] at hh

lemma Rin {f : D →* E} (g : F →* D) (n : ℕ) : R (f.comp g) n ≤ R f n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,x,rfl⟩
  exact diff f (g a) x

lemma Rall (f : D →* E) (n : ℕ) : R f n ≤ U E n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,x,rfl⟩
  exact diff (MonoidHom.id E) (f a) x

lemma Rzero (f : D →* E) : R f 0 = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨a,x,rfl⟩
  have h : tr (n:=0) (f a) = LinearMap.id := by
    apply extL
    intro s
    rw [tr_b,Subsingleton.elim (f a • s) s]
    rfl
  rw [h,LinearMap.id_apply,sub_self]
  exact Submodule.zero_mem _

lemma hom_retract {f : D →* E} (hf : Function.Injective f)
    {x : L D (n+2)} (hx : Z (MonoidHom.id D) x) (h : Null f (send f x)) :
    Null (MonoidHom.id D) x := by
  obtain ⟨a,ha⟩ := equivRet f hf
  have hr := h.send (g:=MonoidHom.id D) (a:=a) (fun d => ⟨d,ha d⟩)
  rw [send_send] at hr
  have hn := homNull (f:=MonoidHom.id D) (g:=MonoidHom.id D) (a:=a ∘ f) (c:=id)
    (fun d t => by simp [ha]) (fun _ _ => rfl) hx
  rw [send_id] at hn
  simpa only [sub_sub_cancel] using hr.sub hn

lemma split_cycle {i : D →* E} {o : F →* E} {j : D' →* D} {r : D →* D'}
    (hi : Function.Injective i) (hr : ∀ x, r (j x) = x)
    (ho : R (i.comp j) (n+1) ≤ R o (n+1))
    (hs : U E (n+1) ≤ R i (n+1) ⊔ R o (n+1))
    (ht : R i n ⊓ R o n ≤ R (i.comp j) n)
    {x : L E (n+2)} (hx : Z (MonoidHom.id E) x) :
    ∃ y, Z i (x-y) ∧ Z o y := by
  obtain ⟨a,ha,c,hc,he⟩ := Submodule.mem_sup.mp (hs hx)
  have hdc : bd c ∈ R (i.comp j) n := by
    apply ht
    refine ⟨?_,Rbd hc⟩
    rw [show c = bd x - a by rw [← he]; abel, map_sub,bd_bd,zero_sub]
    exact Submodule.neg_mem _ (Rbd ha)
  obtain ⟨p,hp⟩ := equivRet i hi
  let w : E → E := (i.comp j) ∘ r ∘ p
  have hw (g : D) (t : E) : w (i g * t) = (i.comp j) (r g) * w t := by simp [w,hp]
  have ht' : Null (i.comp j) (send w c) := by
    refine ⟨send w x, ?_⟩
    rw [bd_send, ← map_sub, ← he, show c - (a+c) = -a by abel]
    exact Rsend (fun d => ⟨r d,hw d⟩) (Submodule.neg_mem _ ha)
  have hn := homNull (f:=i.comp j) (g:=i.comp j) (a:=w) (c:=id)
    (fun d t => (hw (j d) t).trans (by rw [hr])) (fun _ _ => rfl) hdc
  rw [send_id] at hn
  have hh : Null (i.comp j) c := by simpa only [sub_sub_cancel] using ht'.sub hn
  obtain ⟨y,hy⟩ := hh
  refine ⟨y,?_,?_⟩
  · unfold Z
    rw [map_sub, ← he, add_sub_assoc]
    exact Submodule.add_mem _ ha (Rin j _ hy)
  · have hsub := Submodule.sub_mem _ hc (ho hy)
    rwa [sub_sub_cancel] at hsub

structure Join (j : D' →* D) (k : D' →* F) (i : D →* E) (o : F →* E) : Prop where
  left : Function.Injective i
  right : Function.Injective o
  glue : i.comp j = o.comp k
  ind : ∀ P : E → Prop, (∀ a, P (i a)) → (∀ c, P (o c)) →
    (∀ a c, P a → P c → P (a*c)) → ∀ x, P x
  lift : ∀ (W : Type) [Group W] (a : D →* W) (c : F →* W), a.comp j = c.comp k →
    ∃ t : E →* W, (∀ x, t (i x) = a x) ∧ ∀ x, t (o x) = c x

open Monoid.PushoutI in
lemma joinExists (j : D' →* D) (k : D' →* F)
    (hj : Function.Injective j) (hk : Function.Injective k) :
    ∃ (K : Type) (_ : Group K) (i : D →* K) (o : F →* K), Join j k i o := by
  let family : Bool → Type := Bool.rec (motive:=fun _ => Type) D F
  letI gr : ∀ b, Group (family b) := Bool.rec (motive:=fun b => Group (family b))
    (inferInstance : Group D) (inferInstance : Group F)
  let φ : ∀ b, D' →* family b := Bool.rec (motive:=fun b => D' →* family b) j k
  have hinj : ∀ b, Function.Injective (φ b) := by
    intro b
    cases b
    · exact hj
    · exact hk
  let K := Monoid.PushoutI φ
  let i : D →* K := of (φ:=φ) false
  let o : F →* K := of (φ:=φ) true
  refine ⟨K, inferInstance, i, o, of_injective hinj false, of_injective hinj true,
    (of_comp_eq_base (φ:=φ) false).trans (of_comp_eq_base (φ:=φ) true).symm, ?_, ?_⟩
  · intro P ha hc hm x
    refine Monoid.PushoutI.induction_on (φ:=φ) (motive:=P) x ?_ ?_ hm
    · intro b
      cases b
      · exact ha
      · exact hc
    · intro y
      rw [← of_apply_eq_base φ false]
      exact ha (j y)
  · intro W _ a c h
    let w : ∀ b, family b →* W := Bool.rec (motive:=fun b => family b →* W) a c
    have hw : ∀ b, (w b).comp (φ b) = a.comp j := by
      intro b
      cases b
      · rfl
      · exact h.symm
    exact ⟨Monoid.PushoutI.lift w _ hw, fun x => lift_of w _ hw (i:=false) x,
      fun x => lift_of w _ hw (i:=true) x⟩

variable {i : D →* E} {o : F →* E} {j' : D' →* D} {k' : D' →* F}

lemma Join.sup (h : Join j' k' i o) (n : ℕ) : U E n ≤ R i n ⊔ R o n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,x,rfl⟩
  refine h.ind (fun g => ∀ x : L E n, tr g x - x ∈ R i n ⊔ R o n)
    (fun d t => (le_sup_left : R i n ≤ R i n ⊔ R o n) (diff i d t))
    (fun c t => (le_sup_right : R o n ≤ R i n ⊔ R o n) (diff o c t)) ?_ g x
  intro a c ha hc t
  rw [← tr_tr, ← sub_add_sub_cancel _ (tr c t) t]
  exact Submodule.add_mem _ (ha _) (hc _)

def slide {V : Type} [AddCommGroup V] (w : E → V) : E →* Equiv.Perm (E × V) where
  toFun g := {
    toFun := fun p => (g*p.1, p.2 + w (g*p.1) - w p.1)
    invFun := fun p => (g⁻¹*p.1, p.2 + w (g⁻¹*p.1) - w p.1)
    left_inv := by intro p; simp
    right_inv := by intro p; simp }
  map_one' := by apply Equiv.ext; intro p; exact Prod.ext (one_mul _) (by simp)
  map_mul' := by
    intro a c
    apply Equiv.ext
    intro p
    refine Prod.ext (mul_assoc a c p.1) ?_
    change p.2 + w (a*c*p.1) - w p.1 =
      p.2 + w (c*p.1) - w p.1 + w (a*(c*p.1)) - w (c*p.1)
    rw [mul_assoc]
    abel

-- The universal property extends the two actions by translations on the second coordinate.
lemma Join.potential (h : Join j' k' i o) {V : Type} [AddCommGroup V] (w : E → V)
    (hw : ∀ d t, w ((i.comp j') d * t) = w t) :
    ∃ u : E → V, (∀ d t, u (i d * t) = u t + w (i d * t) - w t) ∧
      ∀ c t, u (o c * t) = u t := by
  have he : ((slide w).comp i).comp j' = ((slide (fun _ : E => (0:V))).comp o).comp k' := by
    apply MonoidHom.ext
    intro d
    apply Equiv.ext
    intro p
    have eq := DFunLike.congr_fun h.glue d
    change ((i.comp j') d * p.1,p.2 + w ((i.comp j') d * p.1) - w p.1) =
      ((o.comp k') d * p.1,p.2 + 0 - 0)
    rw [hw,eq,add_sub_cancel_right,add_zero,sub_zero]
  obtain ⟨t,ha,hc⟩ := h.lift _ _ _ he
  have ht (x : E) : ∀ p, (t x p).1 = x * p.1 := by
    refine h.ind (fun x => ∀ p, (t x p).1 = x * p.1) ?_ ?_ ?_ x
    · intro d p; rw [ha]; rfl
    · intro c p; rw [hc]; rfl
    · intro a c h₁ h₂ p
      rw [map_mul,Equiv.Perm.mul_apply,h₁,h₂,mul_assoc]
  refine ⟨fun x => (t x (1,0)).2, ?_, ?_⟩
  · intro d x
    dsimp only
    rw [map_mul,Equiv.Perm.mul_apply,ha]
    change (t x (1,0)).2 + w (i d * (t x (1,0)).1) - w (t x (1,0)).1 = _
    rw [ht,mul_one]
  · intro c x
    dsimp only
    rw [map_mul,Equiv.Perm.mul_apply,hc]
    change (t x (1,0)).2 + 0 - 0 = _
    rw [add_zero,sub_zero]

-- The potential splits the two sets of relations modulo the common subgroup.
lemma Join.inf (h : Join j' k' i o) (n : ℕ) : R i n ⊓ R o n ≤ R (i.comp j') n := by
  cases n with
  | zero => simp [Rzero]
  | succ n =>
    let S := R (i.comp j') (n+1)
    let w (s : Fin (n+1) → E) (x : E) := S.mkQ (tr x (b s))
    have hw (s : Fin (n+1) → E) (d : D') (t : E) :
        w s ((i.comp j') d * t) = w s t := by
      unfold w
      rw [← tr_tr, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact diff _ _ _
    choose u ha hc using fun s => h.potential (w s) (hw s)
    let norm (s : Fin (n+1) → E) := (s 0)⁻¹ • s
    let P := extend fun s : Fin (n+1) → E => u (norm s) (s 0)
    have hn (g : E) (s : Fin (n+1) → E) : norm (g • s) = norm s := by
      simp [norm,mul_smul]
    have hA : R i (n+1) ≤ LinearMap.ker (P - S.mkQ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨d,y,rfl⟩
      have hh : (P - S.mkQ).comp (tr (i d)) = P - S.mkQ := by
        apply extL
        intro s
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, tr_b, P, extend_b, hn,
          Pi.smul_apply, smul_eq_mul,ha,w, tr_b]
        simp [norm,mul_smul]
        abel
      rw [SetLike.mem_coe, LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact LinearMap.congr_fun hh y
    have hB : R o (n+1) ≤ LinearMap.ker P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨c,y,rfl⟩
      have hh : P.comp (tr (o c)) = P := by
        apply extL
        intro s
        simp only [LinearMap.comp_apply,tr_b,P,extend_b,hn,Pi.smul_apply,smul_eq_mul,hc]
      rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,sub_eq_zero]
      exact LinearMap.congr_fun hh y
    intro x hx
    have h₁ := LinearMap.mem_ker.mp (hA hx.1)
    have h₂ := LinearMap.mem_ker.mp (hB hx.2)
    rw [LinearMap.sub_apply,h₂,zero_sub,neg_eq_zero] at h₁
    exact (show x ∈ S by rw [← S.ker_mkQ,LinearMap.mem_ker]; exact h₁)

lemma Z.send {f : D →* E} {g : D' →* E'} {a : E → E'} {x : L E (n+2)}
    (h : Z f x) (ha : ∀ d, ∃ d', ∀ t, a (f d * t) = g d' * a t) :
    Z g (Bar.send a x) := by
  unfold Z
  rw [bd_send]
  exact Rsend ha h

lemma Hit.inc {x : L D (n+2)} {z : H D (n+1)} (h : Hit x z) (f : D →* E) :
    Z f (Bar.send f x) :=
  h.cycle.send (fun d => ⟨d,fun t => map_mul f d t⟩)

lemma Join.generate (h : Join j' k' i o) (r : D →* D') (hr : ∀ x, r (j' x) = x)
    (z : H E (n+1)) :
    ∃ a c, M i (n+1) a = z - M o (n+1) c := by
  obtain ⟨x,hx⟩ := hit_surj z
  have ho : R (i.comp j') (n+1) ≤ R o (n+1) := by rw [h.glue]; exact Rin k' _
  obtain ⟨y,ha,hc⟩ := split_cycle h.left hr ho (h.sup _) (h.inf _) hx.cycle
  obtain ⟨s,a,hs,hu⟩ := represent i h.left ha
  obtain ⟨t,c,ht,hv⟩ := represent o h.right hc
  refine ⟨a,c,sub_eq_zero.mp (((hs.send i).sub (hx.sub (ht.send o))).null.mpr ?_)⟩
  convert hu.up.add hv.up using 1
  abel

lemma Join.kernel (h : Join j' k' i o) (hj : Function.Injective j')
    (a : H D (n+1)) (hz : M i (n+1) a = 0) :
    ∃ t, a = M j' (n+1) t ∧ M k' (n+1) t = 0 := by
  obtain ⟨s,hs⟩ := hit_surj a
  obtain ⟨y,hy⟩ := (hs.send i).null.mp hz
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (h.sup _ hy)
  have hv' : Z (i.comp j') v := by
    apply h.inf
    refine ⟨?_,Rbd hv⟩
    rw [show v = send i s - bd y - u by rw [← he]; abel,map_sub,map_sub,bd_bd,sub_zero]
    exact Submodule.sub_mem _ (hs.inc i) (Rbd hu)
  obtain ⟨t,w,ht,hw⟩ := represent (i.comp j') (h.left.comp hj) hv'
  refine ⟨w,?_,?_⟩
  · apply sub_eq_zero.mp
    apply (hs.sub (ht.send j')).null.mpr
    apply hom_retract h.left (hs.sub (ht.send j')).cycle
    rw [map_sub,send_send]
    obtain ⟨l,hl⟩ := hw
    refine ⟨y-l,?_⟩
    rw [map_sub]
    convert Submodule.sub_mem _ hu (Rin j' _ hl) using 1
    change send i s - send (i.comp j') t - (bd y - bd l) = u - (send (i.comp j') t - v - bd l)
    rw [sub_sub_sub_comm, ← he]
    abel
  · apply (ht.send k').null.mpr
    apply hom_retract h.right (ht.send k').cycle
    rw [send_send]
    rw [h.glue] at hw
    obtain ⟨l,hl⟩ := hw
    refine ⟨l, ?_⟩
    have ht' := Submodule.add_mem _ (Rin k' _ hl) hv
    rw [sub_right_comm,sub_add_cancel] at ht'
    exact ht'

lemma collapse (k' : T →* F) (p : F →* C) (hk : Function.Injective k')
    (hp : p.comp k' = q) (he : ∀ n, Function.Injective (M p (n+1))) [Infinite F] :
    ∃ (K : Type) (_ : Group K) (i : A →* K),
      Infinite K ∧ Function.Injective i ∧ ∀ n, Function.Surjective (M i n) ∧
        ∀ z, M i n z = 0 ↔ ∃ t, z = M j n t ∧ M q n t = 0 := by
  have hj : Function.Injective j :=
    Function.LeftInverse.injective (show Function.LeftInverse r j from fun _ => rfl)
  obtain ⟨K, g, a, c, h⟩ := joinExists j k' hj hk
  refine ⟨K,g,a,Infinite.of_injective _ h.right,h.left,?_⟩
  intro m
  cases m with
  | zero =>
    refine ⟨fun z => ⟨_,zero_comp (1 : K →* A) a z⟩, ?_⟩
    intro z
    constructor
    · intro hz
      have h₁ := zero_comp a (1 : K →* A) z
      rw [hz,map_zero] at h₁
      exact ⟨0,h₁.symm.trans (map_zero _).symm,map_zero _⟩
    · rintro ⟨t,rfl,ht⟩
      have h₁ := zero_comp q (1 : C →* T) t
      rw [ht,map_zero] at h₁
      rw [← h₁,map_zero,map_zero]
  | succ n =>
    have eq (x : H T (n+1)) : M a (n+1) (M j (n+1) x) = M c (n+1) (M k' (n+1) x) := by
      rw [compM,h.glue,compM]
    constructor
    · intro z
      obtain ⟨u,v,hu⟩ := h.generate r (fun _ => rfl) z
      let t := M (l plus) (n+1) (M p (n+1) v)
      have hv : M k' (n+1) t = v := by
        apply he n
        rw [compM,hp]
        exact retractM q (l plus) (fun _ => rfl) _ _
      exact ⟨u + M j (n+1) t, by rw [map_add,eq,hv,hu,sub_add_cancel]⟩
    · intro z
      constructor
      · intro hz
        obtain ⟨t,ht,hh⟩ := h.kernel hj z hz
        exact ⟨t,ht,by rw [← hp,← compM,hh,map_zero]⟩
      · rintro ⟨t,rfl,ht⟩
        have hh : M k' (n+1) t = 0 := by apply he n; rw [compM,hp,ht,map_zero]
        rw [eq,hh,map_zero]

lemma Rtr (f : D →* E) (a : E) (ha : ∀ d, ∃ d', a * f d = f d' * a)
    {x : L E n} (hx : x ∈ R f n) : tr a x ∈ R f n := by
  refine Rmap _ ?_ hx
  intro d y
  obtain ⟨d',hd'⟩ := ha d
  rw [tr_tr,hd',← tr_tr]
  exact diff _ _ _

lemma Rtest {f : D →* E} (w : L F n →ₗ[ℤ] L E m)
    (h : ∀ s, w (b s) ∈ R f m) (x : L F n) : w x ∈ R f m :=
  step (P:=fun x => w x ∈ R f m) x (by simp)
    (fun a c ha hc => by rw [map_add]; exact Submodule.add_mem _ ha hc)
    (fun r a ha => by rw [map_smul]; exact Submodule.smul_mem _ _ ha) h

def Van (E : Type) [Group E] (n : ℕ) := ∀ z : H E (n+1), z = 0

lemma null_of_van {f : D →* E} (hf : Function.Injective f) (hv : Van D n)
    {x : L E (n+2)} (hx : Z f x) : Null f x := by
  obtain ⟨y,z,hy,ht⟩ := represent _ hf hx
  have h := (hy.null.mp (hv z)).send (g:=f) (a:=f) (fun d => ⟨d,fun t => map_mul f d t⟩)
  simpa only [sub_sub_cancel] using h.sub ht

lemma trivial_map (z : H D (n+1)) : M (1 : D →* E) (n+1) z = 0 := by
  obtain ⟨x,hx⟩ := hit_surj z
  apply (hx.send _).null.mpr
  have hd := hx.inc (1 : D →* E)
  have hzero (m : ℕ) : R (1 : D →* E) m = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨d,y,rfl⟩
    simp
  unfold Z at hd
  rw [hzero,Submodule.mem_bot] at hd
  exact ⟨pre 1 (send (1 : D →* E) x), by rw [bd_pre,hd,map_zero,sub_zero,sub_self]; simp⟩

section Product
abbrev ii (D E : Type) [Group D] [Group E] := MonoidHom.inr D E
abbrev pp (D E : Type) [Group D] [Group E] :=
  (MonoidHom.inl D E).comp (MonoidHom.fst D E)

lemma stable (a : D × E) {x : L (D × E) n} (hx : x ∈ R (ii D E) n) :
    tr a x ∈ R (ii D E) n :=
  Rtr _ a (fun d => ⟨a.2*d*a.2⁻¹,Prod.ext (by simp [ii]) (by simp [ii,mul_assoc])⟩) hx

lemma split_trans (a : D × E) (x : L (D × E) n) :
    tr a x - tr (pp D E a) x ∈ R (ii D E) n := by
  have h := diff (ii D E) a.2 (tr (pp D E a) x)
  rw [tr_tr,show ii D E a.2 * pp D E a = a from Prod.ext (one_mul _) (mul_one _)] at h
  exact h

-- Fill on normalized tuples and translate back using the first factor.
lemma fillMod (w : L (D × E) (n+1) →ₗ[ℤ] L (D × E) (n+1))
    (hw : ∀ g x, w (tr g x) - tr (pp D E g) (w x) ∈ R (ii D E) (n+1))
    (hz : ∀ x, Null (ii D E) (w x)) :
    ∃ u : L (D × E) (n+1) →ₗ[ℤ] L (D × E) (n+2),
      Cov (MonoidHom.id _) (pp D E) u ∧ ∀ x, w x - bd (u x) ∈ R (ii D E) (n+1) := by
  choose y hy using fun s => (show ∃ t, w (b s) - bd t ∈ R (ii D E) (n+1) from hz (b s))
  let norm (s : Fin (n+1) → D × E) := (s 0)⁻¹ • s
  let u := extend fun s : Fin (n+1) → D × E => tr (pp D E (s 0)) (y (norm s))
  refine ⟨u, ?_, ?_⟩
  · intro g x
    have h : u.comp (tr g) = (tr (pp D E g)).comp u := by
      apply extL
      intro s
      have he : norm (g • s) = norm s := by simp [norm,mul_smul]
      simp only [LinearMap.comp_apply,u,tr_b,extend_b,he,Pi.smul_apply,smul_eq_mul,map_mul,tr_tr]
    exact LinearMap.congr_fun h x
  · refine Rtest (w - bd.comp u) ?_
    intro s
    have h := Submodule.add_mem _ (hw (s 0) (b (norm s)))
      (stable (pp D E (s 0)) (hy (norm s)))
    rw [map_sub,sub_add_sub_cancel,tr_b,show s 0 • norm s = s by simp [norm]] at h
    rw [LinearMap.sub_apply,LinearMap.comp_apply,show u (b s) = _ from extend_b _ _,bd_tr]
    exact h
lemma prodAux (D E : Type) [Group D] [Group E] (m : ℕ) (v : L (D × E) m →ₗ[ℤ] L (D × E) (m+1))
      (hv : Cov (MonoidHom.id _) (pp D E) v)
      (g : D × E) (x : L (D × E) (m+1)) :
      (tr g x - send (pp D E) (tr g x) - v (bd (tr g x))) -
        tr (pp D E g) (x - send (pp D E) x - v (bd x)) ∈ R (ii D E) (m+1) := by
    have he : v (tr g (bd x)) = tr (pp D E g) (v (bd x)) := hv g _
    rw [bd_tr,he,send_tr (map_mul (pp D E) g),map_sub,map_sub]
    rw [sub_sub_sub_comm, sub_self, sub_zero, sub_sub_sub_comm, sub_self, sub_zero]
    exact split_trans _ _


set_option maxHeartbeats 900000 in
lemma prodHT (D E : Type) [Group D] [Group E] (n : ℕ) (h : ∀ m < n, Van E m) :
    ∃ (u : L (D × E) (n+1) →ₗ[ℤ] L (D × E) (n+2))
      (v : L (D × E) n →ₗ[ℤ] L (D × E) (n+1)),
      Cov (MonoidHom.id _) (pp D E) u ∧ Cov (MonoidHom.id _) (pp D E) v ∧
      ∀ x, x - send (pp D E) x - v (bd x) - bd (u x) ∈ R (ii D E) (n+1) := by
  induction n with
  | zero =>
    have hh (x : L (D × E) 1) : Null (ii D E) (x - send (pp D E) x) := by
      have he : send (n:=0) (pp D E) = LinearMap.id :=
        extL fun s => by rw [send_b,Subsingleton.elim (pp D E ∘ s) s]; rfl
      refine ⟨pre 1 (x - send (pp D E) x),?_⟩
      rw [bd_pre,map_sub,bd_send,he,LinearMap.id_apply,sub_self,map_zero,sub_zero,sub_self]
      exact Submodule.zero_mem _
    have hv : Cov (MonoidHom.id (D × E)) (pp D E) (0 : L (D × E) 0 →ₗ[ℤ] L (D × E) 1) :=
      fun _ _ => by simp
    obtain ⟨u,hu,hw⟩ := fillMod (D:=D) (E:=E) (n:=0) (LinearMap.id - send (pp D E))
      (fun g x => by simpa only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, sub_zero] using prodAux D E 0 0 hv g x) hh
    exact ⟨u,0,hu,hv,fun x => by simpa only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, sub_zero] using hw x⟩
  | succ n ih =>
    obtain ⟨v,t,hv,_,ht⟩ := ih (fun m hm => h m (by omega))
    have hh (x : L (D × E) (n+2)) : Null (ii D E) (x - send (pp D E) x - v (bd x)) := by
      apply null_of_van (f:=ii D E) (fun _ _ he => congrArg Prod.snd he) (h n (by omega))
      unfold Z
      rw [map_sub,map_sub,bd_send]
      simpa only [bd_bd,map_zero,sub_zero] using ht (bd x)
    obtain ⟨u,hu,hw⟩ := fillMod (D:=D) (E:=E) (n:=n+1)
      (LinearMap.id - send (pp D E) - v.comp bd)
      (by
        intro g x
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
        exact prodAux D E (n+1) v hv g x)
      (by
        intro x
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
        exact hh x)
    refine ⟨u,v,hu,hv,?_⟩
    simpa only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply] using hw

lemma product_gen (h : ∀ m < n, Van E m) (z : H (D × E) (n+1)) :
    ∃ t, z - M (pp D E) (n+1) z = M (ii D E) (n+1) t := by
  obtain ⟨x,hx⟩ := hit_surj z
  obtain ⟨u,v,hu,_,hv⟩ := prodHT D E n h
  have hc : Z (ii D E) (x - send (pp D E) x - u (bd x)) := by
    unfold Z
    rw [map_sub,map_sub,bd_send]
    simpa only [bd_bd,map_zero,sub_zero] using hv (bd x)
  obtain ⟨y,t,hy,ht⟩ := represent (ii D E) (fun _ _ he => congrArg Prod.snd he) hc
  refine ⟨t,(sub_eq_zero.mp (((hy.send (ii D E)).sub (hx.sub (hx.send (pp D E)))).null.mpr ?_)).symm⟩
  have hh := ht.up.sub (Null.of_mem (Rall _ _ (hu.rel hx.cycle)))
  convert hh using 1
  abel

lemma second_eq (h : ∀ m < n, Van E m) (z : H (D × E) (n+1)) :
    z - M (pp D E) (n+1) z = M (ii D E) (n+1) (M (MonoidHom.snd D E) (n+1) z) := by
  obtain ⟨t,ht⟩ := product_gen h z
  have he := congrArg (M (MonoidHom.snd D E) (n+1)) ht
  rw [map_sub,compM, show (MonoidHom.snd D E).comp (pp D E) = 1 from MonoidHom.ext fun _ => rfl,
    trivial_map, sub_zero, retractM _ (ii D E) (fun _ => rfl)] at he
  rw [he,ht]

end Product

lemma conj_map (f g : D →* E) (a : E) (ha : ∀ d, a * f d = g d * a)
    (z : H D (n+1)) : M f (n+1) z = M g (n+1) z := by
  obtain ⟨x,hx⟩ := hit_surj z
  apply sub_eq_zero.mp
  apply ((hx.send f).sub (hx.send g)).null.mpr
  have hn := homNull (f:=MonoidHom.id D) (g:=g) (a:=(a * ·) ∘ f) (c:=g)
    (fun d t => by simp only [Function.comp_apply,MonoidHom.id_apply,map_mul]; rw [← mul_assoc,ha,mul_assoc])
    (fun d t => map_mul g d t) hx.cycle
  rw [← send_send] at hn
  have hh := hn.up.sub (Null.of_mem (diff (MonoidHom.id E) a (send f x)))
  change Null _ (tr a (send f x) - send g x - (tr a (send f x) - send f x)) at hh
  convert hh using 1
  abel

structure Copies (f : D →* E) where
  tail : E →* E
  repeatMap : D →* E
  shift : E
  commute : ∀ d y, Commute (f d) (tail y)
  move : ∀ d, shift * tail (repeatMap d) = f d * tail (repeatMap d) * shift

lemma swindle {f : D →* E} (c : Copies f) (h : ∀ m < n, Van E m)
    (z : H D (n+1)) : M f (n+1) z = 0 := by
  let w : D × E →* E := {
    toFun := fun x => f x.1 * c.tail x.2
    map_one' := by simp
    map_mul' := by
      intro x y
      simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
      rw [mul_assoc,← mul_assoc (f y.1), (c.commute y.1 x.2).eq, mul_assoc, mul_assoc] }
  let diag := (MonoidHom.id D).prod c.repeatMap
  have hk := second_eq h (M diag (n+1) z)
  have he := congrArg (M w (n+1)) hk
  rw [map_sub] at he
  simp only [compM] at he
  have h₁ : w.comp ((pp D E).comp diag) = f := by
    apply MonoidHom.ext
    intro d
    change f d * c.tail 1 = f d
    rw [map_one,mul_one]
  have h₂ : w.comp ((ii D E).comp ((MonoidHom.snd D E).comp diag)) =
      c.tail.comp c.repeatMap := by
    apply MonoidHom.ext
    intro d
    change f 1 * c.tail (c.repeatMap d) = _
    rw [map_one,one_mul]
    rfl
  rw [h₁,h₂,← conj_map (c.tail.comp c.repeatMap) (w.comp diag) c.shift c.move] at he
  exact (sub_eq_self.mp he)

lemma send_inj {f : D →* E} (hf : Function.Injective f) : Function.Injective (send (n:=n) f) := by
  intro x y h
  have ht := congrArg (send (Function.invFun f)) h
  rwa [send_send,send_send, Function.LeftInverse.id (Function.leftInverse_invFun hf), send_id,send_id] at ht

lemma van_of_copies (E : Type) [Group E] (h : ∀ s : Finset E, ∃ (D : Type) (_ : Group D)
    (f : D →* E), Function.Injective f ∧ Nonempty (Copies f) ∧ ∀ x ∈ s, x ∈ Set.range f)
    (n : ℕ) : Van E n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z
    obtain ⟨x,hx⟩ := hit_surj z
    let s := x.support.biUnion fun t => Finset.univ.image t
    obtain ⟨D,gD,f,hf,⟨c⟩,hs⟩ := h s
    let p := Function.invFun f
    have he : send f (send p x) = x := by
      rw [send_send]
      rw [← Finsupp.sum_single x]
      unfold Finsupp.sum
      rw [map_sum]
      refine Finset.sum_congr rfl ?_
      intro t ht
      have hh : (f ∘ p) ∘ t = t := by
        funext j
        exact Function.invFun_eq (hs (t j) (Finset.mem_biUnion.mpr
          ⟨t,ht,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩))
      rw [← Finsupp.smul_single_one, map_smul]
      exact congrArg (fun y => x t • y) ((send_b _ t).trans (congrArg b hh))
    have hc : Z (MonoidHom.id D) (send p x) := by
      apply dec_zero.mp
      apply send_inj hf
      have hm : ∀ y : L D (n+2), dec (bd (send f y)) = send f (dec (bd y)) := by
        intro y
        rw [bd_send]
        generalize bd y = t
        refine step (P:=fun t => dec (send f t) = send f (dec t)) t (by simp) ?_ ?_ ?_
        · intro a b ha hb; simp only [map_add,ha,hb]
        · intro a b hb; simp only [map_smul,hb]
        · intro s
          rw [send_b,dec_b,dec_b,send_b]
          exact congrArg b (funext fun i => by simp)
      rw [← hm,he,map_zero]
      exact dec_zero.mpr hx.cycle
    obtain ⟨t,ht⟩ := hit_of_cycle hc
    have hh := ht.send f
    rw [he,swindle c ih] at hh
    exact hx.null.mpr (hh.null.mp rfl)

namespace Rows
open Equiv
abbrev Ω := ℕ × ℕ
-- Each permutation fixes all rows beyond some bound, but may move a whole infinite row.
def bounded : Subgroup (Perm Ω) where
  carrier := {p | ∃ n : ℕ, ∀ x : Ω, n ≤ x.1 → p x = x}
  one_mem' := ⟨0,fun _ _ => rfl⟩
  mul_mem' := by
    rintro p q ⟨n,hp⟩ ⟨m,hq⟩
    exact ⟨max n m,fun x hx => by rw [Perm.mul_apply,hq x (by omega),hp x (by omega)]⟩
  inv_mem' := by
    rintro p ⟨n,hp⟩
    refine ⟨n,fun x hx => p.injective ?_⟩
    exact (p.apply_symm_apply x).trans (hp x hx).symm

abbrev B := ↥bounded
abbrev Cell (n : ℕ) := {x : Ω // x.1 < n}
def inc (n : ℕ) : Cell n ↪ Ω := ⟨Subtype.val,Subtype.val_injective⟩
def offset (n : ℕ) : Ω ↪ Ω where
  toFun t := (n+t.1,t.2)
  inj' := by rintro ⟨x,y⟩ ⟨a,c⟩ h; simpa using h

lemma via {S : Type} (e : S ↪ Ω) (p : Perm S) (x : S) :
    (Perm.viaEmbeddingHom e p) (e x) = e (p x) :=
  Perm.viaEmbedding_apply _ _ _

lemma off {S : Type} (e : S ↪ Ω) (p : Perm S) (x : Ω) (hx : x ∉ Set.range e) :
    (Perm.viaEmbeddingHom e p) x = x :=
  Perm.viaEmbedding_apply_of_notMem _ _ _ hx

def block {S : Type} (e : S ↪ Ω) (n : ℕ) (h : ∀ x, (e x).1 < n) : Perm S →* B :=
  (Perm.viaEmbeddingHom e).codRestrict bounded fun p =>
    ⟨n,fun x hx => off e p x (by rintro ⟨y,rfl⟩; exact (h y).not_ge hx)⟩

def src (n : ℕ) : Perm (Cell n) →* B := block (inc n) n (fun x => x.property)

def back (n : ℕ) : B →* B := by
  refine ((Perm.viaEmbeddingHom (offset n)).comp bounded.subtype).codRestrict bounded ?_
  intro p
  obtain ⟨m,hm⟩ := p.property
  refine ⟨n+m,fun x hx => ?_⟩
  change Perm.viaEmbeddingHom (offset n) p.val x = x
  by_cases h : x ∈ Set.range (offset n)
  · obtain ⟨y,rfl⟩ := h
    change n+m ≤ n+y.1 at hx
    rw [via,hm y (by omega)]
  · exact off _ _ _ h

lemma src_app (d : Perm (Cell n)) (t : Cell n) :
    (src n d).val (inc n t) = inc n (d t) := via _ _ _

lemma back_app (p : B) (x : Ω) :
    (back n p).val (offset n x) = offset n (p.val x) := via _ _ _

lemma src_fix (d : Perm (Cell n)) (x : Ω) (hx : n ≤ x.1) : (src n d).val x = x :=
  off (inc n) d x (by rintro ⟨y,rfl⟩; exact y.property.not_ge hx)

lemma back_fix (p : B) (t : Cell n) : (back n p).val (inc n t) = inc n t := by
  apply off (offset n) p.val
  rintro ⟨x,hx⟩
  have h : n+x.1 = t.val.1 := congrArg Prod.fst hx
  have := t.property
  omega

lemma region (n : ℕ) (x : Ω) : (∃ t, x = inc n t) ∨ (∃ y, x = offset n y) := by
  by_cases hx : x.1 < n
  · exact .inl ⟨⟨x,hx⟩,rfl⟩
  · exact .inr ⟨(x.1-n,x.2),Prod.ext (by change x.1 = n + (x.1-n); omega) rfl⟩

lemma src_back (d : Perm (Cell n)) (p : B) : Commute (src n d) (back n p) := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change (src n d).val ((back n p).val x) = (back n p).val ((src n d).val x)
  rcases region n x with ⟨t,rfl⟩|⟨y,rfl⟩
  · rw [back_fix,src_app,back_fix]
  · have he (t : Ω) : (src n d).val (offset n t) = offset n t :=
      src_fix d _ (Nat.le_add_right _ _)
    rw [back_app,he,he,back_app]

lemma src_range (p : B) (hp : ∀ x : Ω, n ≤ x.1 → p.val x = x) : p ∈ Set.range (src n) := by
  have he (x : Ω) : (p.val x).1 < n ↔ x.1 < n := by
    constructor
    · intro hh
      by_contra! hn
      rw [hp _ hn] at hh
      omega
    · intro hx
      by_contra! hn
      have hh := p.val.injective (hp _ hn)
      rw [hh] at hn
      exact hx.not_ge hn
  let d : Perm (Cell n) := p.val.subtypePerm he
  refine ⟨d,Subtype.ext (Equiv.ext fun x => ?_)⟩
  by_cases hx : x.1 < n
  · exact src_app d ⟨x,hx⟩
  · rw [src_fix _ _ (le_of_not_gt hx),hp _ (le_of_not_gt hx)]

lemma common (s : Finset B) : ∃ n, ∀ p ∈ s, p ∈ Set.range (src n) := by
  choose m hm using fun p : B => (show ∃ t, ∀ x : Ω, t ≤ x.1 → p.val x = x from p.property)
  exact ⟨s.sup m,fun p hp => src_range p (fun x hx => hm p x ((Finset.le_sup hp).trans hx))⟩

def row (n : ℕ) : (ℤ × Cell n) ↪ Ω :=
  (nonempty_embedding_nat (ℤ × Cell n)).some.trans ⟨fun a => (0,a),fun _ _ h => congrArg Prod.snd h⟩

lemma row_zero (s : ℤ × Cell n) : (row n s).1 = 0 := rfl

def grid (n : ℕ) : (ℤ × Cell n) ↪ Ω where
  toFun s := if s.1 = 0 then inc n s.2 else offset n (row n s)
  inj' := by
    rintro ⟨i,t⟩ ⟨j,u⟩ h
    dsimp only at h
    split at h <;> split at h
    · exact Prod.ext (by omega) ((inc n).injective h)
    · have he : t.val.1 = n + (row n (j,u)).1 := congrArg Prod.fst h
      have := t.property
      omega
    · have he : n + (row n (i,t)).1 = u.val.1 := congrArg Prod.fst h
      have := u.property
      omega
    · exact (row n).injective ((offset n).injective h)

lemma grid0 (t : Cell n) : grid n (0,t) = inc n t := by
  change (if (0:ℤ) = 0 then inc n t else offset n (row n (0,t))) = _
  rw [if_pos rfl]
lemma gridnz {i : ℤ} (hi : i ≠ 0) (t : Cell n) :
    grid n (i,t) = offset n (row n (i,t)) := by
  change (if i = 0 then inc n t else offset n (row n (i,t))) = _
  rw [if_neg hi]

def copiesOnRow (n : ℕ) : Perm (Cell n) →* Perm (ℤ × Cell n) where
  toFun d := {
    toFun := fun p => (p.1, if 0 < p.1 then d p.2 else p.2)
    invFun := fun p => (p.1, if 0 < p.1 then d.symm p.2 else p.2)
    left_inv := by rintro ⟨i,t⟩; by_cases hi : 0 < i <;> simp [hi]
    right_inv := by rintro ⟨i,t⟩; by_cases hi : 0 < i <;> simp [hi] }
  map_one' := by apply Equiv.ext; rintro ⟨i,t⟩; simp
  map_mul' := by
    intro a c
    apply Equiv.ext
    rintro ⟨i,t⟩
    by_cases hi : 0 < i <;> simp [hi]

def many (n : ℕ) : Perm (Cell n) →* B :=
  (block (row n) 1 (fun _ => by rw [row_zero]; decide)).comp (copiesOnRow n)

def moveDown (n : ℕ) : Perm (ℤ × Cell n) where
  toFun s := (s.1-1,s.2)
  invFun s := (s.1+1,s.2)
  left_inv := by rintro ⟨i,t⟩; simp
  right_inv := by rintro ⟨i,t⟩; simp

lemma grid_lt (s : ℤ × Cell n) : (grid n s).1 < n+1 := by
  rcases s with ⟨i,t⟩
  by_cases hi : i = 0
  · subst i
    rw [grid0]
    exact Nat.lt_succ_of_lt t.property
  · rw [gridnz hi]
    change n+(row n (i,t)).1 < n+1
    rw [row_zero]
    omega

def shift (n : ℕ) : B := block (grid n) (n+1) grid_lt (moveDown n)

lemma shift_grid (i : ℤ) (t : Cell n) :
    (shift n).val (grid n (i,t)) = grid n (i-1,t) := via (grid n) (moveDown n) (i,t)

lemma many_grid (d : Perm (Cell n)) (i : ℤ) (t : Cell n) :
    (back n (many n d)).val (grid n (i,t)) = grid n (i,if 0 < i then d t else t) := by
  by_cases hi : i = 0
  · subst i
    rw [grid0,back_fix,grid0,if_neg (lt_irrefl _)]
  · rw [gridnz hi,back_app,gridnz hi]
    exact congrArg (offset n) (via (row n) (copiesOnRow n d) (i,t))

lemma src_grid (d : Perm (Cell n)) (i : ℤ) (t : Cell n) :
    (src n d).val (grid n (i,t)) = grid n (i,if i = 0 then d t else t) := by
  by_cases hi : i = 0
  · subst i
    simp only [grid0,src_app,if_true]
  · rw [if_neg hi,gridnz hi,src_fix _ _ (Nat.le_add_right _ _)]

lemma many_off (d : Perm (Cell n)) (x : Ω) (hx : x ∉ Set.range (grid n)) :
    (back n (many n d)).val x = x := by
  rcases region n x with ⟨t,rfl⟩|⟨y,rfl⟩
  · exact back_fix _ _
  rw [back_app]
  apply congrArg (offset n)
  by_cases hy : y ∈ Set.range (row n)
  · obtain ⟨⟨i,t⟩,rfl⟩ := hy
    by_cases hi : i = 0
    · subst i
      change Perm.viaEmbeddingHom (row n) (copiesOnRow n d) (row n (0,t)) = _
      rw [via]
      rfl
    · exact (hx ⟨(i,t),gridnz hi t⟩).elim
  · exact off (row n) _ y hy

-- Moving the positive copies down by one adds the original block at index zero.
lemma move_eq (d : Perm (Cell n)) :
    shift n * back n (many n d) = src n d * back n (many n d) * shift n := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change (shift n).val ((back n (many n d)).val x) =
    (src n d).val ((back n (many n d)).val ((shift n).val x))
  by_cases hx : x ∈ Set.range (grid n)
  · obtain ⟨⟨i,t⟩,rfl⟩ := hx
    rw [many_grid,shift_grid,shift_grid,many_grid,src_grid]
    by_cases hi : i = 1
    · subst i
      norm_num
    · rw [if_neg (show i-1 ≠ 0 by omega)]
      by_cases hp : 0 < i
      · rw [if_pos hp, if_pos (show 0 < i-1 by omega)]
      · rw [if_neg hp, if_neg (show ¬ 0 < i-1 by omega)]
  · have hg : (shift n).val x = x := off (grid n) (moveDown n) x hx
    have hs : (src n d).val x = x := off (inc n) d x (by
      rintro ⟨t,rfl⟩
      exact hx ⟨(0,t),grid0 t⟩)
    rw [many_off d x hx,hg,many_off d x hx,hs]

lemma acyclic (n : ℕ) : Van B n := by
  apply van_of_copies
  intro s
  obtain ⟨m,hm⟩ := common s
  refine ⟨Perm (Cell m), inferInstance,src m, ?_,
    ⟨⟨back m,many m,shift m,src_back,move_eq⟩⟩,hm⟩
  intro p q hp
  exact Perm.viaEmbeddingHom_injective (inc m) (congrArg Subtype.val hp)

lemma contains (D : Type) [Group D] [Countable D] :
    ∃ f : D →* B, Function.Injective f := by
  let e : D ↪ Ω := (nonempty_embedding_nat D).some.trans
    ⟨fun a => (0,a),fun _ _ h => congrArg Prod.snd h⟩
  refine ⟨(block e 1 (fun _ => Nat.zero_lt_one)).comp (MulAction.toPermHom D D), ?_⟩
  intro a c he
  apply MulAction.toPerm_injective (β:=D)
  exact Perm.viaEmbeddingHom_injective e (congrArg Subtype.val he)

lemma projection (n : ℕ) : Function.Injective (M (MonoidHom.fst C B) (n+1)) := by
  have hh (z : H (C × B) (n+1)) : z =
      M (MonoidHom.inl C B) (n+1) (M (MonoidHom.fst C B) (n+1) z) := by
    have he := second_eq (D:=C) (E:=B) (fun m _ => acyclic m) z
    rw [acyclic n (M (MonoidHom.snd C B) (n+1) z),map_zero,sub_eq_zero] at he
    rw [compM]
    exact he
  intro x y e
  exact (hh x).trans ((congrArg (M (MonoidHom.inl C B) (n+1)) e).trans (hh y).symm)

end Rows

end Bar

-- Combine the projections to X and Y, subtracting the overlap on the cyclic quotient.
def patch (e : C ≃* C) (n : ℕ) : H A n →+ H (pair e) n where
  toFun z := M (ax e) n (M (MonoidHom.fst X Y) n z) +
    M (ay e) n (M (MonoidHom.snd X Y) n z) -
    M (topPair e) n (M (e.symm.toMonoidHom.comp ((MonoidHom.snd C C).comp r)) n z)
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; abel

theorem patch_apply (e : C ≃* C) (n : ℕ) (z : H A n) : patch e n z =
    M (ax e) n (M (MonoidHom.fst X Y) n z) +
    M (ay e) n (M (MonoidHom.snd X Y) n z) -
    M (topPair e) n (M (e.symm.toMonoidHom.comp ((MonoidHom.snd C C).comp r)) n z) := rfl

theorem patch_j (e : C ≃* C) (n : ℕ) (z : H T n) :
    patch e n (M j n z) = M (topPair e) n (M q n z) := by
  rw [patch_apply]
  simp only [compM]
  rw [show (ay e).comp ((MonoidHom.snd X Y).comp j) =
    (topPair e).comp ((e.symm.toMonoidHom.comp ((MonoidHom.snd C C).comp r)).comp j) from
      MonoidHom.ext fun t => Subtype.ext (Prod.ext rfl
        (SemidirectProduct.ext rfl (e.apply_symm_apply t.2).symm))]
  rw [add_sub_cancel_right]
  rfl

theorem patch_x (e : C ≃* C) (n : ℕ) (z : H X n) :
    patch e n (M (k e) n (M (ax e) n z)) = M (ax e) n z := by
  rw [patch_apply, compM (MonoidHom.fst X Y), compM (MonoidHom.snd X Y)]
  rw [retractM ((MonoidHom.fst X Y).comp (k e)) (ax e) (fun _ => rfl)]
  simp only [compM]
  rw [show (ay e).comp (((MonoidHom.snd X Y).comp (k e)).comp (ax e)) =
    (topPair e).comp ((e.symm.toMonoidHom.comp ((MonoidHom.snd C C).comp r)).comp
      ((k e).comp (ax e))) from MonoidHom.ext fun x => Subtype.ext (Prod.ext rfl
        (SemidirectProduct.ext rfl (e.apply_symm_apply (e (px x))).symm))]
  exact add_sub_cancel_right _ _

theorem patch_y (e : C ≃* C) (n : ℕ) (z : H Y n) :
    patch e n (M (k e) n (M (ay e) n z)) = M (ay e) n z := by
  rw [patch_apply, compM (MonoidHom.fst X Y), compM (MonoidHom.snd X Y)]
  rw [retractM ((MonoidHom.snd X Y).comp (k e)) (ay e) (fun _ => rfl)]
  simp only [compM]
  rw [show (ax e).comp (((MonoidHom.fst X Y).comp (k e)).comp (ay e)) =
    (topPair e).comp ((e.symm.toMonoidHom.comp ((MonoidHom.snd C C).comp r)).comp
      ((k e).comp (ay e))) from MonoidHom.ext fun _ => rfl]
  exact add_sub_cancel_left _ _

theorem transfer [Finite D] [Finite E] (f : D →* E) (hf : Function.Injective f)
    (m : ℕ) (hm : Nat.card E = m * Nat.card D) (n : ℕ) (z : H E n) :
    ∃ x, M f n x = m • z := by
  exact Bar.transferAux f hf m hm n z

theorem cardX : Nat.card X = 21 := by
  rw [SemidirectProduct.card]
  simp [N, C, Nat.card_eq_fintype_card, ZMod.card]
theorem cardY : Nat.card Y = 39 := by
  rw [SemidirectProduct.card]
  simp [N, C, Nat.card_eq_fintype_card, ZMod.card]
theorem cardPair (e : C ≃* C) : Nat.card (pair e) = 273 := by
  rw [Nat.card_congr (splitPair e), Nat.card_prod, Nat.card_prod]
  simp [N, C, Nat.card_eq_fintype_card, ZMod.card]

instance finX : Finite X := Finite.of_injective _ SemidirectProduct.equivProd.injective
instance finY : Finite Y := Finite.of_injective _ SemidirectProduct.equivProd.injective

theorem patch_k (e : C ≃* C) (n : ℕ) (z : H (pair e) n) :
    patch e n (M (k e) n z) = z := by
  obtain ⟨x,hx⟩ := transfer (ax e) (Function.LeftInverse.injective
    (show Function.LeftInverse ((MonoidHom.fst X Y).comp (k e)) (ax e) from fun _ => rfl)) 13
    (by rw [cardPair, cardX]) n z
  obtain ⟨y,hy⟩ := transfer (ay e) (Function.LeftInverse.injective
    (show Function.LeftInverse ((MonoidHom.snd X Y).comp (k e)) (ay e) from fun _ => rfl)) 7
    (by rw [cardPair, cardY]) n z
  have hz : z = 2 • M (ay e) n y - M (ax e) n x := by rw [hy, hx]; abel
  rw [hz, map_sub, map_nsmul, map_sub, map_nsmul, patch_x, patch_y]

theorem j_inj : Function.Injective j :=
  Function.LeftInverse.injective (show Function.LeftInverse r j from fun _ => rfl)

theorem spans (e : C ≃* C) (n : ℕ) (z : H A n) :
    ∃ x t, z = M j n t - M (k e) n x := by
  obtain ⟨x,hx⟩ := transfer (k e) Subtype.val_injective 3
    (by rw [cardPair, Nat.card_prod, cardX, cardY]) n z
  obtain ⟨t,ht⟩ := transfer j j_inj 91
    (by rw [Nat.card_prod, cardX, cardY, Nat.card_prod]
        simp [C, Nat.card_eq_fintype_card, ZMod.card]) n z
  exact ⟨30 • x, t, by rw [map_nsmul, hx, ht]; abel⟩

theorem compare (e : C ≃* C) (i : A →* D) (n : ℕ)
    (sur : Function.Surjective (M i n))
    (ker : ∀ z, M i n z = 0 ↔ ∃ t, z = M j n t ∧ M q n t = 0) :
    IsIso (M (i.comp (k e)) n) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro x y h
    simp only [← compM] at h
    obtain ⟨t, ht, hq⟩ := (ker (M (k e) n (x-y))).mp (by rw [map_sub, map_sub, h, sub_self])
    apply sub_eq_zero.mp
    rw [← patch_k e n (x-y), ht, patch_j, hq, map_zero]
  · intro z
    obtain ⟨a,rfl⟩ := sur z
    obtain ⟨x,t,rfl⟩ := spans e n a
    refine ⟨M (topPair e) n (M q n t) - x, ?_⟩
    rw [← compM, map_sub, map_sub, map_sub, sub_left_inj]
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (ker _).mpr
    refine ⟨M (l e) n (M q n t) - t, ?_, ?_⟩
    · rw [map_sub, compM (k e), compM j]
      rfl
    · rw [map_sub, retractM q (l e) (fun _ => rfl), sub_self]

theorem ambient : ∃ (K : Type) (_ : Group K) (i : A →* K),
    Infinite K ∧ Function.Injective i ∧ ∀ n, Function.Surjective (M i n) ∧
      ∀ z, M i n z = 0 ↔ ∃ t, z = M j n t ∧ M q n t = 0 := by
  obtain ⟨f,hf⟩ := Bar.Rows.contains C
  obtain ⟨u,hu⟩ := Bar.Rows.contains (Multiplicative ℤ)
  letI : Infinite Bar.Rows.B := Infinite.of_injective _ hu
  let k' : T →* C × Bar.Rows.B := (MonoidHom.id C).prodMap f
  refine Bar.collapse k' (MonoidHom.fst C Bar.Rows.B) ?_ rfl Bar.Rows.projection
  intro x y h
  exact Prod.ext (congrArg (fun t : C × Bar.Rows.B => t.1) h)
    (hf (congrArg (fun t : C × Bar.Rows.B => t.2) h))

end
end Twin

open Twin

theorem OMA.solution : type_of% @OMA.S_mo_238770.main := by
  obtain ⟨K, gK, i, hi, hm, h⟩ := ambient
  refine ⟨K, pair plus, pair minus, gK, inferInstance, inferInstance, hi,
    inferInstance, inferInstance, distinct, i.comp (k plus), i.comp (k minus),
    hm.comp Subtype.val_injective, hm.comp Subtype.val_injective, ?_, ?_⟩
  · exact fun n => Twin.compare plus i n (h n).1 (h n).2
  · exact fun n => Twin.compare minus i n (h n).1 (h n).2

