import OMAStatements.S_arxiv_2608_27425

/-!
We associate to each color a normalized integer potential on dual faces.
Transferring one unit between two potentials on a superlevel set can be
implemented by reversing entire two-color components. Minimizing a quadratic
energy produces a unique ordered, balanced vector on each face.
-/
namespace WebConnectivity
open OMA.S_arxiv_2608_27425 Finset
variable {v e n f : ℕ} {D : Diagram v e} {w : Fin e → ℕ}
private abbrev State (D : Diagram v e) (n : ℕ) (w : Fin e → ℕ) := D.Stranding n w
private abbrev Both (s t : State D n w) :=
  Relation.ReflTransGen Reversal s t ∧ Relation.ReflTransGen Reversal t s

private theorem both_refl (s : State D n w) : Both s s := ⟨.refl,.refl⟩
private theorem both_trans {s t u : State D n w} (a : Both s t) (b : Both t u) :
    Both s u := ⟨a.1.trans b.1,b.2.trans a.2⟩

private theorem boundary_sub (D : Diagram v e) (a b : Fin e → ℤ) (x : Fin v) :
    D.boundary (fun k => a k-b k) x = D.boundary a x - D.boundary b x := by
  simp [Diagram.boundary,mul_sub,Finset.sum_sub_distrib]

private theorem circ_sub {a b : Fin e → ℤ} (ha : D.Circulation a) (hb : D.Circulation b) :
    D.Circulation (fun k => a k-b k) := by
  intro x hx
  rw [boundary_sub,ha _ hx,hb _ hx,sub_self]

private theorem potential_inj (T : HalfPlaneDual D f) {u z : Fin f → ℤ}
    (hu : u T.exterior=0) (hz : z T.exterior=0)
    (h : ∀ a, u (T.right a)-u (T.left a)= z (T.right a)-z (T.left a)) : u=z := by
  have zero : D.Circulation (fun _ => 0) := by simp [Diagram.Circulation,Diagram.boundary]
  obtain ⟨p,_,uniq⟩ := (T.gradients _).mp zero
  let d : {g : Fin f → ℤ // g T.exterior=0} := ⟨fun k => u k-z k,by simp [hu,hz]⟩
  let b : {g : Fin f → ℤ // g T.exterior=0} := ⟨fun _ => 0,rfl⟩
  have hd : d=p := uniq d (fun a => by change 0 = (u _ - z _) - (u _ - z _); linarith [h a])
  have hb : b=p := uniq b (fun a => by change (0:ℤ)=0-0;ring)
  have eq := hd.trans hb.symm
  funext k
  have h' := congrArg (fun a : {g : Fin f → ℤ // g T.exterior=0} => a.val k) eq
  change u k-z k=0 at h'
  omega

private theorem grad_circ (T : HalfPlaneDual D f) (u : Fin f → ℤ) (hu : u T.exterior=0) :
    D.Circulation (fun a => u (T.right a)-u (T.left a)) := by
  apply (T.gradients _).mpr
  refine ⟨⟨u,hu⟩,fun _ => rfl,?_⟩
  intro z hz
  exact Subtype.ext (potential_inj T z.property hu (fun a => (hz a).symm))

private theorem other_edge {c : Fin e → ℤ} (hc : D.Circulation c) {x : Fin v}
    (hx : D.interior x = true) {a : Fin e} (ha : D.sign x a * c a ≠ 0) :
    ∃ b, b ≠ a ∧ D.sign x b * c b ≠ 0 := by
  by_contra! none
  have eq := Finset.sum_eq_single a (s:=Finset.univ) (f:=fun b => D.sign x b * c b)
    (fun b _ hb => none b hb) (by simp)
  exact ha (eq.symm.trans (hc x hx))

private theorem signed_incident {x : Fin v} {a : Fin e} (h : D.sign x a ≠ 0) :
    D.tail a=some x ∨ D.head a=some x := by
  by_contra! nope
  simp [Diagram.sign,nope] at h

-- Two disjoint circulations cannot both pass through an interior trivalent vertex.
/-- Two edge-disjoint circulations cannot both use an interior trivalent vertex. -/
private theorem disjoint_at_vertex {c d : Fin e → ℤ} (hc : D.Circulation c) (hd : D.Circulation d)
    (disj : ∀ z, c z = 0 ∨ d z = 0) {x : Fin v} (hx : D.interior x=true) {a b : Fin e}
    (ha : D.sign x a*c a ≠ 0) (hb : D.sign x b*d b ≠ 0) : False := by
  obtain ⟨a',aa',ha'⟩ := other_edge hc hx ha
  obtain ⟨b',bb',hb'⟩ := other_edge hd hx hb
  have diff {u z : Fin e} (h : D.sign x u*c u ≠ 0) (g : D.sign x z*d z ≠ 0) : u≠z := by
    rintro rfl
    rcases disj u with e|e <;> simp_all
  let inc := Finset.univ.filter (fun z => D.tail z=some x ∨ D.head z=some x)
  have hinc {u : Fin e} {m : ℤ} (h : D.sign x u*m ≠ 0) : u∈inc :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,signed_incident (left_ne_zero_of_mul h)⟩
  have sub : ({a,a',b,b'} : Finset _) ⊆ inc := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact hinc ha
    · exact hinc ha'
    · exact hinc hb
    · exact hinc hb'
  have bound := Finset.card_le_card sub
  have sz : inc.card=3 := (D.degree x).trans (if_pos hx)
  have all : ({a,a',b,b'} : Finset _).card=4 := by
    simp [aa'.symm,bb'.symm,diff ha hb,diff ha hb',diff ha' hb,diff ha' hb']
  omega

private def marked (s : State D n w) (i j : Fin n) (a : Fin e) := s.val i a ≠ s.val j a
private def closedMask (s : State D n w) (i j : Fin n) (S : Finset (Fin e)) :=
  (∀ a ∈ S, marked s i j a) ∧
  ∀ a ∈ S, ∀ b, D.Adjacent a b → marked s i j b → b∈S

private theorem circ_closed {s : State D n w} {i j : Fin n} {c : Fin e → ℤ}
    (hc : D.Circulation c)
    (choice : ∀ a, c a=0 ∨ c a=s.val i a-s.val j a) :
    closedMask s i j (Finset.univ.filter (fun a => c a ≠ 0)) := by
  have full := s.property.2.2 i j
  let d := fun a => s.val i a - s.val j a - c a
  have hd : D.Circulation d := circ_sub full hc
  have dis : ∀ a, c a=0 ∨ d a=0 := by
    intro a
    rcases choice a with h|h
    · exact Or.inl h
    · exact Or.inr (by dsimp [d];omega)
  constructor
  · intro a ha
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha
    have := (choice a).resolve_left ha
    unfold marked; omega
  · intro a ha b adj mb
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
    intro cb
    obtain ⟨x,hx,sa,sb⟩ := adj
    apply disjoint_at_vertex hc hd dis hx (mul_ne_zero sa ha) (mul_ne_zero sb ?_)
    change s.val i b - s.val j b - c b ≠ 0
    unfold marked at mb
    omega

private theorem circ_mask {s : State D n w} {i j : Fin n} {S : Finset (Fin e)}
    (h : closedMask s i j S) :
    D.Circulation (fun a => if a∈S then s.val i a-s.val j a else 0) := by
  classical
  intro x hx
  unfold Diagram.boundary
  by_cases any : ∃ a ∈ S, D.sign x a≠0
  · obtain ⟨a,ha,sa⟩ := any
    convert s.property.2.2 i j x hx using 1
    unfold Diagram.boundary
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b∈S
    · simp [hb]
    by_cases ss : D.sign x b=0
    · simp [ss]
    have eq : s.val i b=s.val j b := by
      by_contra ne
      exact hb (h.2 _ ha _ ⟨x,hx,sa,ss⟩ ne)
    simp [hb,eq]
  · apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b∈S
    · have sb : D.sign x b=0 := by by_contra ne; exact any ⟨b,hb,ne⟩
      simp [sb]
    · simp [hb]

private def flipRows (s : State D n w) (i j : Fin n) (S : Finset (Fin e)) (k : Fin n) (a : Fin e) : ℤ :=
  if a∈S then s.val (Equiv.swap i j k) a else s.val k a

private theorem flip_boundary {s : State D n w} {i j : Fin n} {S : Finset (Fin e)}
    (h : closedMask s i j S) (k : Fin n) (x : Fin v) (hx : D.interior x = true) :
    D.boundary (flipRows s i j S k) x = D.boundary (s.val k) x := by
  have c := circ_mask h x hx
  let d := fun a => if a∈S then s.val i a-s.val j a else 0
  change D.boundary d x = 0 at c
  by_cases ki : k=i
  · subst k
    have eq : flipRows s i j S i = fun a => s.val i a-d a := by
      funext a
      by_cases mem : a∈S <;> simp [flipRows,d,mem]
    rw [eq,boundary_sub,c,sub_zero]
  by_cases kj : k=j
  · subst k
    have eq : s.val j = fun a => flipRows s i j S j a-d a := by
      funext a
      by_cases mem : a∈S <;> simp [flipRows,d,mem]
    have tmp := congrArg (fun z => D.boundary z x) eq
    change D.boundary (s.val j) x = D.boundary (fun a => flipRows s i j S j a - d a) x at tmp
    rw [boundary_sub,c,sub_zero] at tmp
    exact tmp.symm
  have eq : flipRows s i j S k = s.val k := by
    funext a
    simp [flipRows,Equiv.swap_apply_of_ne_of_ne ki kj]
  rw [eq]

private def flip (s : State D n w) (i j : Fin n) (S : Finset (Fin e)) (h : closedMask s i j S) :
    State D n w := by
  classical
  refine ⟨flipRows s i j S,?_,?_,?_⟩
  · intro k a
    by_cases mem : a∈S <;> simp only [flipRows,mem,if_true,if_false] <;> exact s.property.1 _ _
  · intro a
    by_cases mem : a∈S
    · simp only [flipRows,if_pos mem]
      exact (Equiv.sum_comp (Equiv.swap i j) (fun k => s.val k a)).trans (s.property.2.1 a)
    · simpa only [flipRows,if_neg mem] using s.property.2.1 a
  · intro l k x hx
    rw [boundary_sub,flip_boundary h l x hx,flip_boundary h k x hx,← boundary_sub]
    exact s.property.2.2 l k x hx

private theorem marked_flip {s : State D n w} {i j : Fin n} {S : Finset (Fin e)}
    (h : closedMask s i j S) (a : Fin e) :
    marked (flip s i j S h) i j a ↔ marked s i j a := by
  change (flipRows s i j S i a ≠ flipRows s i j S j a) ↔ _
  by_cases m : a∈S <;> simp [flipRows,m,marked,ne_comm]

private theorem comp_flip {s : State D n w} {i j : Fin n} {S : Finset (Fin e)}
    (h : closedMask s i j S) (a b : Fin e) :
    D.StrandComponent (flip s i j S h).val i j a b ↔ D.StrandComponent s.val i j a b := by
  have eq : (fun r t => D.Adjacent r t ∧ marked (flip s i j S h) i j r ∧ marked (flip s i j S h) i j t) =
      (fun r t => D.Adjacent r t ∧ marked s i j r ∧ marked s i j t) := by
    funext r t
    simp [marked_flip]
  unfold Diagram.StrandComponent
  exact congrArg (fun R => Relation.ReflTransGen R a b) eq |>.to_iff

private theorem comp_extend {s : State D n w} {i j : Fin n} {a b z : Fin e}
    (ab : D.StrandComponent s.val i j a b) (adj : D.Adjacent b z)
    (mb : marked s i j b) (mz : marked s i j z) : D.StrandComponent s.val i j a z :=
  ab.tail ⟨adj,mb,mz⟩

private theorem comp_subset {s : State D n w} {i j : Fin n} {S : Finset (Fin e)}
    (h : closedMask s i j S) {a : Fin e} (ha : a∈S) {b : Fin e}
    (path : D.StrandComponent s.val i j a b) : b∈S := by
  induction path with
  | refl => exact ha
  | tail _ step ih => exact h.2 _ ih _ step.1 step.2.2

/-- Reverse a union of whole marked components one component at a time. -/
private theorem reach_flip {s : State D n w} {i j : Fin n} (ord : i<j) (S : Finset (Fin e))
    (h : closedMask s i j S) : Both s (flip s i j S h) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases empty : S=∅
  · subst S
    have eq : flip s i j ∅ h=s := Subtype.ext (by funext k a; simp [flip,flipRows])
    rw [eq];exact both_refl s
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let C := Finset.univ.filter (fun b => D.StrandComponent s.val i j a b)
  have memC (b) : b∈C ↔ D.StrandComponent s.val i j a b := by simp [C]
  have ac : a∈C := (memC a).mpr .refl
  have sub : C⊆S := fun b hb => comp_subset h ha ((memC b).mp hb)
  let R := S \ C
  have small : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,by
    intro eq
    have : a∈R := eq ▸ ha
    exact (Finset.mem_sdiff.mp this).2 ac⟩
  have hr : closedMask s i j R := by
    refine ⟨fun b hb => h.1 b (Finset.mem_sdiff.mp hb).1,?_⟩
    intro b hb z adj mz
    obtain ⟨bs,bc⟩ := Finset.mem_sdiff.mp hb
    refine Finset.mem_sdiff.mpr ⟨h.2 _ bs _ adj mz,?_⟩
    intro zc
    obtain ⟨x,hx,bx,zx⟩ := adj
    exact bc ((memC b).mpr (comp_extend ((memC z).mp zc) ⟨x,hx,zx,bx⟩ mz (h.1 _ bs)))
  let u := flip s i j R hr
  let t := flip s i j S h
  have forward : Reversal u t := by
    refine ⟨i,j,a,ord,(marked_flip hr a).mpr (h.1 _ ha),?_⟩
    intro k b
    rw [if_congr (comp_flip hr a b) rfl rfl]
    by_cases c : b∈C
    · rw [if_pos ((memC b).mp c)]
      change flipRows s i j S k b = flipRows s i j R _ b
      simp [flipRows,sub c,R,c]
    · rw [if_neg (fun z => c ((memC b).mpr z))]
      change flipRows s i j S k b = flipRows s i j R k b
      simp [flipRows,R,c]
  have backward : Reversal t u := by
    refine ⟨i,j,a,ord,(marked_flip h a).mpr (h.1 _ ha),?_⟩
    intro k b
    rw [if_congr (comp_flip h a b) rfl rfl]
    by_cases c : b∈C
    · rw [if_pos ((memC b).mp c)]
      change flipRows s i j R k b = flipRows s i j S _ b
      simp [flipRows,sub c,R,c]
    · rw [if_neg (fun z => c ((memC b).mpr z))]
      change flipRows s i j R k b = flipRows s i j S k b
      simp [flipRows,R,c]
  exact both_trans (ih R small hr) ⟨.single forward,.single backward⟩

private theorem reach_ne_flip {s : State D n w} {i j : Fin n} (ne : i≠j)
    (S : Finset (Fin e)) (h : closedMask s i j S) : Both s (flip s i j S h) := by
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact reach_flip ij S h
  · have h' : closedMask s j i S := by
      refine ⟨fun a ha => (h.1 a ha).symm,fun a ha b adj mb => h.2 a ha b adj mb.symm⟩
    have eq : flip s i j S h = flip s j i S h' := by
      apply Subtype.ext
      funext k a
      change flipRows s i j S k a = flipRows s j i S k a
      rw [flipRows,flipRows,Equiv.swap_comm i j]
    rw [eq]
    exact reach_flip ji S h'

private def Model (T : HalfPlaneDual D f) (base : Fin e → ℤ) (s : State D n w)
    (h : Fin n → Fin f → ℤ) :=
  (∀ i, h i T.exterior = 0) ∧ ∀ i a, s.val i a-base a = h i (T.right a)-h i (T.left a)

private theorem common_boundary (s : State D n w) (i : Fin n) {x : Fin v} (hx : D.interior x=true) :
    (n : ℤ) * D.boundary (s.val i) x = D.boundary (fun a => (w a : ℤ)) x := by
  have all (j : Fin n) : D.boundary (s.val i) x = D.boundary (s.val j) x := by
    have diff := s.property.2.2 i j x hx
    rw [boundary_sub] at diff
    omega
  calc
    _ = ∑ _j : Fin n,D.boundary (s.val i) x := by simp
    _ = ∑ j : Fin n,D.boundary (s.val j) x := Finset.sum_congr rfl (fun j _ => all j)
    _ = _ := by
      unfold Diagram.boundary
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum,s.property.2.1 a]

private theorem model_exists (T : HalfPlaneDual D f) (s t : State D n w) (j : Fin n) :
    ∃ h, Model T (s.val j) t h := by
  have one (i : Fin n) : ∃ z : {p : Fin f → ℤ // p T.exterior=0},
      ∀ a, t.val i a-s.val j a = z.val (T.right a)-z.val (T.left a) := by
    apply ((T.gradients _).mp ?_).exists
    intro x hx
    rw [boundary_sub]
    have eq := (common_boundary t i hx).trans (common_boundary s j hx).symm
    have hn : (n:ℤ) ≠ 0 := by exact_mod_cast (show n≠0 by have := j.isLt;omega)
    exact sub_eq_zero.mpr (mul_left_cancel₀ hn eq)
  choose z hz using one
  exact ⟨fun i a => (z i).val a,fun i => (z i).property,hz⟩

private theorem shared_total {T : HalfPlaneDual D f} {b : Fin e → ℤ} {s t : State D n w}
    {h g : Fin n → Fin f → ℤ} (H : Model T b s h) (G : Model T b t g) :
    ∀ u, (∑ i,h i u) = ∑ i,g i u := by
  have eq : (fun u => ∑ i,h i u) = fun u => ∑ i,g i u := by
    apply potential_inj T (by simp [H.1]) (by simp [G.1])
    intro a
    simp only [← Finset.sum_sub_distrib,← H.2,← G.2]
    simp only [Finset.sum_sub_distrib,s.property.2.1,t.property.2.1]
  exact congrFun eq

private def indicator (h : Fin n → Fin f → ℤ) (i j : Fin n) (L : ℤ) (u : Fin f) : ℤ :=
  if L ≤ h i u - h j u then 1 else 0
private def adjust (h : Fin n → Fin f → ℤ) (i j : Fin n) (L : ℤ) (k : Fin n) (u : Fin f) :=
  h k u + (if k=j then indicator h i j L u else 0) - (if k=i then indicator h i j L u else 0)

/-- Transfer one unit on a superlevel set of the difference of two color potentials. -/
private theorem transfer {T : HalfPlaneDual D f} {b : Fin e → ℤ} {s : State D n w}
    {h : Fin n → Fin f → ℤ} (H : Model T b s h) {i j : Fin n} (ne : i≠j)
    {L : ℤ} (pos : 0<L) :
    ∃ t : State D n w, Both s t ∧ Model T b t (adjust h i j L) := by
  classical
  let θ := indicator h i j L
  let c := fun a => θ (T.right a)-θ (T.left a)
  have ext : θ T.exterior=0 := by simp [θ,indicator,H.1,not_le.mpr pos]
  have hc : D.Circulation c := grad_circ T θ ext
  have choice (a : Fin e) : c a = 0 ∨ c a=s.val i a-s.val j a := by
    have bi := s.property.1 i a
    have bj := s.property.1 j a
    have ei := H.2 i a
    have ej := H.2 j a
    dsimp [c,θ,indicator]
    split_ifs <;> omega
  let S := Finset.univ.filter (fun a => c a ≠ 0)
  have closed := circ_closed hc choice
  refine ⟨flip s i j S closed,reach_ne_flip ne S closed,?_,?_⟩
  · intro k
    simp [adjust,H.1,show indicator h i j L T.exterior=0 from ext]
  · intro k a
    have ein := H.2 i a
    have ejn := H.2 j a
    have ekn := H.2 k a
    have eq := choice a
    change flipRows s i j S k a - b a = _
    by_cases m : c a=0
    · have out : a∉S := by simp [S,m]
      change θ _ - θ _=0 at m
      simp only [flipRows,if_neg out,adjust]
      change s.val k a - b a =
        (h k _ + (if k=j then θ _ else 0) - (if k=i then θ _ else 0)) -
        (h k _ + (if k=j then θ _ else 0) - (if k=i then θ _ else 0))
      split_ifs <;> omega
    · have mem : a∈S := by simp [S,m]
      have val := eq.resolve_left m
      change indicator h i j L (T.right a)-indicator h i j L (T.left a) = _ at val
      simp only [flipRows,if_pos mem,adjust]
      by_cases ki : k=i
      · subst k; simp only [Equiv.swap_apply_left,if_neg ne,if_true]; omega
      by_cases kj : k=j
      · subst k; simp only [Equiv.swap_apply_right,if_neg ne.symm,if_true]; omega
      simp only [Equiv.swap_apply_of_ne_of_ne ki kj,if_neg ki,if_neg kj,add_zero,sub_zero]
      exact ekn

private def cost (h : Fin n → Fin f → ℤ) (u : Fin f) (k : Fin n) :=
  ((n:ℤ)*h k u-(k.val:ℤ))^2

private def energy (h : Fin n → Fin f → ℤ) := ∑ u,∑ k,cost h u k

private theorem energy_nn (h : Fin n → Fin f → ℤ) : 0 ≤ energy h :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem pair_lt {i j : Fin n} (ne : i≠j) {F G : Fin n → ℤ}
    (away : ∀ k, k≠i → k≠j → F k = G k) (lt : F i+F j < G i+G j) :
    (∑ k,F k) < ∑ k,G k := by
  classical
  let U := (Finset.univ : Finset (Fin n)).erase i
  have mem : j∈U := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  have a := Finset.sum_erase_add _ F (Finset.mem_univ i)
  have b := Finset.sum_erase_add _ G (Finset.mem_univ i)
  have c := Finset.sum_erase_add _ F mem
  have d := Finset.sum_erase_add _ G mem
  have eq : ∑ k∈U.erase j,F k = ∑ k∈U.erase j,G k := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨kj,ku⟩ := Finset.mem_erase.mp hk
    exact away k (Finset.mem_erase.mp ku).1 kj
  dsimp [U] at c d eq
  omega

private def level (i j : Fin n) : ℤ := if i<j then 1 else 2

/-- The index-dependent offset breaks ties between balanced height vectors. -/
private theorem energy_drop {h : Fin n → Fin f → ℤ} {i j : Fin n} (ne : i≠j)
    (hit : ∃ u,level i j ≤ h i u-h j u) :
    energy (adjust h i j (level i j)) < energy h := by
  let L := level i j
  let g := adjust h i j L
  have strict (u : Fin f) (on : L ≤ h i u-h j u) :
      (∑ k,cost g u k) < ∑ k,cost h u k := by
    have θ : indicator h i j L u=1 := if_pos on
    apply pair_lt ne
    · intro k ki kj
      simp [cost,g,adjust,ki,kj]
    · have bracket : 0 < (n:ℤ)*(h i u-h j u-1)+((j.val:ℤ)-(i.val:ℤ)) := by
        have hn : 0 < (n:ℤ) := by exact_mod_cast (show 0<n by have := i.isLt;omega)
        by_cases ij : i<j
        · have ij' : (i.val:ℤ)<j.val := by exact_mod_cast ij
          have hbound : 0 ≤ h i u-h j u-1 := by simp [L,level,ij] at on;omega
          linarith [mul_nonneg hn.le hbound]
        · have nn : (i.val:ℤ) < n := by exact_mod_cast i.isLt
          have jj : 0 ≤ (j.val:ℤ) := by positivity
          have hbound : 0 ≤ h i u-h j u-2 := by simp [L,level,ij] at on;omega
          nlinarith [mul_nonneg hn.le hbound]
      have hn : 0 < (n:ℤ) := by exact_mod_cast (show 0<n by have := i.isLt;omega)
      have dec := mul_pos hn bracket
      simp [g,cost,adjust,ne,ne.symm,θ]
      nlinarith only [dec]
  have off (u : Fin f) (no : ¬ L ≤ h i u-h j u) :
      (∑ k,cost g u k) = ∑ k,cost h u k := by
    apply Finset.sum_congr rfl
    intro k _
    simp [cost,g,adjust,indicator,no]
  apply Finset.sum_lt_sum
  · intro u _
    by_cases hu : L ≤ h i u - h j u
    · exact (strict u hu).le
    · exact (off u hu).le
  · obtain ⟨u,on⟩ := hit
    exact ⟨u,Finset.mem_univ _,strict u on⟩

private def Sorted (h : Fin n → Fin f → ℤ) := ∀ (i j : Fin n) (u : Fin f),
  h i u-h j u < level i j

private theorem normalize {T : HalfPlaneDual D f} {b : Fin e → ℤ} {s : State D n w}
    {h : Fin n → Fin f → ℤ} (H : Model T b s h) :
    ∃ t : State D n w, ∃ g, Both s t ∧ Model T b t g ∧ Sorted g := by
  classical
  let P := fun m : ℕ => ∃ t : State D n w, ∃ g, Both s t ∧ Model T b t g ∧ (energy g).toNat=m
  have ex : ∃ m,P m := ⟨_,s,h,both_refl s,H,rfl⟩
  obtain ⟨t,g,reach,mod,gmin⟩ := Nat.find_spec ex
  refine ⟨t,g,reach,mod,?_⟩
  intro i j u
  by_contra! hit
  have ne : i≠j := by rintro rfl;simp [level] at hit
  have pos : 0<level i j := by unfold level;split <;> decide
  obtain ⟨z,step,zm⟩ := transfer mod ne pos
  have small := energy_drop ne ⟨u,hit⟩
  have lower := Nat.find_min' ex (show P (energy (adjust g i j (level i j))).toNat from
    ⟨z,_,both_trans reach step,zm,rfl⟩)
  have nn := energy_nn (adjust g i j (level i j))
  omega

/-- An ordered integer vector of spread at most one is determined by its sum. -/
private theorem sorted_unique {h g : Fin n → Fin f → ℤ} (H : Sorted h) (G : Sorted g)
    (total : ∀ u, (∑ k,h k u)=∑ k,g k u) : h=g := by
  have never {p q : Fin n → Fin f → ℤ} (P : Sorted p) (Q : Sorted q)
      (eq : ∀ u, (∑ k,p k u)=∑ k,q k u) (i : Fin n) (u : Fin f) : ¬ p i u<q i u := by
    intro lt
    have all (j : Fin n) : p j u ≤ q j u := by
      have a := P j i u
      have b := Q i j u
      rcases lt_trichotomy i j with ij|rfl|ji
      · simp [level,ij,not_lt.mpr ij.le] at a b
        omega
      · omega
      · simp [level,ji,not_lt.mpr ji.le] at a b
        omega
    have small : (∑ k,p k u)<∑ k,q k u := Finset.sum_lt_sum (fun j _ => all j)
      ⟨i,Finset.mem_univ _,lt⟩
    exact small.ne (eq u)
  funext i u
  have a := never H G total i u
  have b := never G H (fun z => (total z).symm) i u
  omega

private theorem connected : type_of% @OMA.S_arxiv_2608_27425.main := by
  intro n v e hn D w hp _ s t
  obtain ⟨f,⟨T⟩⟩ := hp
  let j : Fin n := ⟨0,by omega⟩
  obtain ⟨h,H⟩ := model_exists T s s j
  obtain ⟨g,G⟩ := model_exists T s t j
  obtain ⟨s',h',a,A,sa⟩ := normalize H
  obtain ⟨t',g',b,B,sb⟩ := normalize G
  have eq := sorted_unique sa sb (shared_total A B)
  subst g'
  have same : s'=t' := by
    apply Subtype.ext
    funext i k
    have srow := A.2 i k
    have trow := B.2 i k
    omega
  exact a.1.trans (same ▸ b.2)

end WebConnectivity

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27425.main := WebConnectivity.connected
