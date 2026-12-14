import OMAStatements.S_mo_375927

open OMA.S_mo_375927
namespace OMA_Helpers
open Complex
abbrev J := unitInterval
abbrev W := Fin 20
abbrev E := W × W
open scoped Classical

-- The increment is independent of the continuous logarithm chosen.
noncomputable def inc (f : J → ℂ) : ℂ :=
  if h : ∃ g : C(J, ℂ), ∀ t, exp (g t) = f t then h.choose 1 - h.choose 0 else 0

lemma changeLog {f g : J → ℂ} (cg : Continuous g) (h : ∀ t, exp (g t) = f t) :
    inc f = g 1 - g 0 := by
  let H : ∃ k : C(J, ℂ), ∀ t, exp (k t) = f t := ⟨⟨g,cg⟩, h⟩
  rw [inc, dif_pos H]
  let k := H.choose
  have hk : ∀ t, exp (k t) = f t := H.choose_spec
  have he : (fun t => k t - k 0) = fun t => g t - g 0 := by
    refine isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (by simp)
    funext t
    apply Subtype.ext
    change exp (k t - k 0) = exp (g t - g 0)
    rw [exp_sub, exp_sub, hk, hk, h, h]
  exact congrFun he 1

lemma squareLog (f : J × J → ℂ) (cf : Continuous f) (hf : ∀ u, f u ≠ 0) :
    ∃ g : C(J × J, ℂ), ∀ u, exp (g u) = f u := by
  let r : ℝ → J := Set.projIcc 0 1 zero_le_one
  have cr : Continuous r := continuous_projIcc
  let F : C(ℝ × ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨f (r p.1,r p.2), hf _⟩, by fun_prop⟩
  obtain ⟨g, ⟨_,hg⟩, _⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts F 0
    (log (F 0)) (Subtype.ext (exp_log (F 0).property))
  refine ⟨⟨fun p => g (p.1,p.2), by fun_prop⟩, fun ⟨s,t⟩ => ?_⟩
  have h : exp (g (s,t)) = f (r s,r t) :=
    congrArg Subtype.val (congrFun hg ((s : ℝ),(t : ℝ)))
  simpa [r,Set.projIcc_of_mem] using h

def Sep (a b : J → ℂ) := ∀ t u, a t ≠ b u
noncomputable def L (a : J → ℂ) (v : ℂ) := inc (fun t => a t - v)

lemma relation {a b : J → ℂ} (ca : Continuous a) (cb : Continuous b) (h : Sep a b) :
    L a (b 0) - L a (b 1) - L b (a 0) + L b (a 1) = 0 := by
  obtain ⟨g,hg⟩ := squareLog (fun p => a p.1 - b p.2) (by fun_prop)
    (fun p => sub_ne_zero.mpr (h _ _))
  have A (u : J) : L a (b u) = g (1,u) - g (0,u) :=
    changeLog (g := fun t => g (t,u)) (by fun_prop) (fun t => hg (t,u))
  have B (t : J) : L b (a t) = g (t,1) - g (t,0) := by
    have H := changeLog (f := fun u => b u - a t) (g := fun u => g (t,u) + Real.pi * I)
      (by fun_prop) (fun u => by rw [exp_add, exp_pi_mul_I, hg]; ring)
    unfold L
    rw [H]
    ring
  rw [A,A,B,B]
  ring

lemma jump {a : J → ℂ} (ca : Continuous a) {v : ℂ} (h : ∀ t, a t ≠ v) :
    exp (L a v) * (a 0 - v) = a 1 - v := by
  obtain ⟨g,hg⟩ := squareLog (fun p => a p.1 - v) (by fun_prop)
    (fun p => sub_ne_zero.mpr (h _))
  unfold L
  rw [changeLog (g := fun t => g (t,0)) (by fun_prop) (fun t => hg (t,0)),
    exp_sub, hg, hg, div_mul_cancel₀ _ (sub_ne_zero.mpr (h 0))]

abbrev P := E × E
def block (a b c d e f g h : W) : List P :=
  [((a,c),(b,d)), ((a,c),(d,g)), ((a,c),(b,f)), ((a,c),(f,h)), ((a,c),(g,h)),
   ((a,b),(c,d)), ((a,b),(d,g)), ((a,b),(c,f)), ((a,b),(f,h)), ((a,b),(g,h)),
   ((a,e),(c,d)), ((c,d),(e,g)), ((a,e),(b,d)), ((b,d),(e,g)), ((a,e),(c,f)),
   ((c,f),(e,g)), ((a,e),(b,f)), ((b,f),(e,g)), ((b,f),(c,d)), ((c,d),(f,h)),
   ((c,d),(g,h)), ((b,d),(c,f)), ((b,d),(f,h)), ((b,d),(g,h)), ((c,f),(d,g)),
   ((b,f),(d,g))]

-- The 26 independent segment pairs of a subdivision of K₃,₃.
set_option maxHeartbeats 1500000 in
lemma obstruction (z : W → ℂ) (p : ∀ i j, Path (z i) (z j))
    (a b c d e f g h : W)
    (H : ∀ q ∈ block a b c d e f g h, Sep (p q.1.1 q.1.2) (p q.2.1 q.2.2)) : False := by
  let l (x : E) (i : W) := L (p x.1 x.2) (z i)
  have R : ∀ q ∈ block a b c d e f g h,
      l q.1 q.2.1 - l q.1 q.2.2 - l q.2 q.1.1 + l q.2 q.1.2 = 0 := by
    rintro ⟨x,y⟩ hxy
    simpa only [Path.source, Path.target] using
      relation (p x.1 x.2).continuous (p y.1 y.2).continuous (H _ hxy)
  simp only [block,List.forall_mem_cons] at R
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19,r20,r21,r22,r23,r24,r25,_⟩ := R
  have eq : 2 * (-l (a,c) d + l (a,c) f - l (c,d) a + l (c,f) a + l (c,d) f - l (c,f) d) = 0 := by
    linear_combination r0 - r1 - r2 + r3 - r4 + r5 + r6 - r7 - r8 + r9 + r10 - r11 - r12 + r13 - r14 + r15 + r16 - r17 + r18 + r19 - r20 - r21 - r22 + r23 - r24 + r25
  have A (i j k : W) (ht : ∀ t, p i j t ≠ z k) :
      exp (l (i,j) k) * (z i - z k) = z j - z k ∧ z i ≠ z k ∧ z j ≠ z k := by
    simpa using And.intro (jump (p i j).continuous ht) (And.intro (ht 0) (ht 1))
  have B (i j k m : W) (hm : ((i,j),(k,m)) ∈ block a b c d e f g h) :=
    And.intro (A i j k (fun t => by simpa using H _ hm t 0))
      (A k m i (fun t => by simpa using (H _ hm 0 t).symm))
  obtain ⟨u,had,hcd⟩ := (B a c d g (by simp [block])).1
  obtain ⟨v,haf,hcf⟩ := (B a c f h (by simp [block])).1
  obtain ⟨w,hca,_⟩ := (B a b c d (by simp [block])).2
  obtain ⟨x,_,_⟩ := (B a b c f (by simp [block])).2
  obtain ⟨y,_,hdf⟩ := (B c d f h (by simp [block])).1
  obtain ⟨t,_,_⟩ := (B c f d g (by simp [block])).1
  have E1 : l (a,c) f + l (c,f) a + l (c,d) f = l (a,c) d + l (c,d) a + l (c,f) d := by
    linear_combination eq / 2
  apply_fun exp at E1
  simp only [exp_add] at E1
  rw [← eq_div_iff (sub_ne_zero.mpr had)] at u
  rw [← eq_div_iff (sub_ne_zero.mpr haf)] at v
  rw [← eq_div_iff (sub_ne_zero.mpr hca)] at w x
  rw [← eq_div_iff (sub_ne_zero.mpr hcf)] at y
  rw [← eq_div_iff (sub_ne_zero.mpr hcd)] at t
  rw [u,v,w,x,y,t,← neg_sub (z a) (z f), ← neg_sub (z a) (z d), ← neg_sub (z d) (z f)] at E1
  have ha := sub_ne_zero.mpr had
  have hb := sub_ne_zero.mpr haf
  have hc := sub_ne_zero.mpr hca
  have hd := sub_ne_zero.mpr hcf
  have he := sub_ne_zero.mpr hcd
  field_simp at E1
  norm_num at E1

def valid (e : E) := e.1 < e.2 ∧ Adj e.1 e.2
instance (e : E) : Decidable (valid e) := by
  unfold valid Adj
  infer_instance

def apart (e f : E) :=
  ¬ (e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2)
instance (e f : E) : Decidable (apart e f) := by unfold apart; infer_instance

def code (x : E) := 20*x.1.val + x.2.val
def bits : ℕ := 1231314455046224334410535936536113189276755088634699899001684989339486891635125633064325360105987318369206176597630

set_option maxHeartbeats 2000000 in
theorem bits_ok (x : E) : bits.testBit (code x) = true ↔ valid x := by
  have H : ∀ a b : W, bits.testBit (code (a,b)) = true ↔ valid (a,b) := by decide +kernel
  exact H x.1 x.2

def ord (x : E) : E := if x.1 < x.2 then x else x.swap
def index (q : P) := 400 * code q.1 + code q.2
def good (q : P) := bits.testBit (code q.1) && bits.testBit (code q.2) && decide (apart q.1 q.2)
def clean : List P → ℕ → Bool
  | [], _ => true
  | q :: qs, n => good q && !(n.testBit (index q)) && clean qs (n ||| (1 <<< index q))

def turn (s : ℕ) (q : P) : P :=
  if s % 2 = 1 then (ord q.2,ord q.1) else (ord q.1,ord q.2)
def turns : List P → ℕ → List P
  | [], _ => []
  | q :: qs, s => turn s q :: turns qs (s / 2)
def digit (n i : ℕ) : W := ⟨n / 20^i % 20, Nat.mod_lt _ (by decide)⟩
def batch (n : ℕ) := turns (block (digit n 0) (digit n 1) (digit n 2) (digit n 3) (digit n 4) (digit n 5) (digit n 6) (digit n 7)) (n / 20^8)
-- Eight base-20 digits give the vertices. The higher bits order each pair.
def data : List ℕ := [22628664820, 23000722420, 40265340906577280, 22747315680, 40265340669172100,
   40265340720557700, 23853945601, 24094642001, 40265342375233241, 24027290841,
   40265342067884121, 40265342000540521, 229985312022, 25426010422, 93952537002561662,
   25374659262, 40684773494452542, 40265343347908942, 53687418532640443, 20373378843,
   93952736749928083, 20306027683, 40684768441820963, 40684768374477363, 53687419681296404,
   21653394004, 93952737959208864, 21720747264, 40684769789189384, 40684769721805784,
   221196048405, 221321513605, 94371958003850605, 16228798205, 94371957945795885,
   40265334506687885, 53687416268040026, 222543416826, 94372164093122206, 17454054206,
   94371959350419026, 40684766375326626, 53739846095408447, 223874785247, 94424594224490627,
   18785422627, 94371960377787447, 40684767402695047, 53739841026776868, 52647622153668,
   94424588851859048, 13732791048, 94424384125155868, 40684762350063468, 53739842249480089,
   53739842374145289, 94424590198427469, 419445159359469, 94424590256482289, 40684763681431889,
   53739837918568110, 11343517710, 94005156440640530, 11401572530, 40684759225854710,
   40684759350519910, 53739839249936531, 217474844131, 94424587867208951, 12748140951,
   94371953977846331, 40684760573223131, 53739834197304952, 52641222212552, 94424582814577372,
   7375509372, 94424377725214752, 40684755504591552, 53739835224673373, 52642249580973,
   94424584145945793, 52437506877793, 94424379056583173, 40737185331959973, 54159267093312114,
   52643654204114, 94424585371201794, 52643596149394, 94424380278486394, 94424380403951594,
   53739831878194215, 53739831810810615, 94424579879252735, 471863640791135, 94424579946605995,
   40737181918703595, 53739833225522636, 53739833158179036, 94424581293972316, 471864850071916,
   94424581226621156, 40737183067359556, 54159258252091057, 53739828105547457, 94424576225340737,
   472064597438337, 94424576173989577, 94424371614687977, 54159259599459478, 54159259532115878,
   94424577572709158, 54159259224766758, 94424577505357998, 94424577746054398, 54159260879442299,
   54159260930827899, 94424578852684319, 54159260693422719, 94424578599277579, 94424578971335179]
set_option maxHeartbeats 10000000 in
theorem checked : clean (data.flatMap batch) 0 = true := by decide +kernel

lemma clean_spec {l : List P} {n} (h : clean l n = true) :
    l.Nodup ∧ ∀ q ∈ l, good q = true ∧ n.testBit (index q) = false := by
  induction l generalizing n with
  | nil => simp
  | cons q l ih =>
    simp only [clean, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hl,hh⟩ := ih h.2
    simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hh
    refine ⟨List.nodup_cons.mpr ⟨fun hm => ?_,hl⟩, ?_⟩
    · have hq := (hh q hm).2.2
      simp [Nat.testBit_shiftLeft] at hq
    · simp only [List.forall_mem_cons]
      exact ⟨h.1, fun p hp => ⟨(hh p hp).1,(hh p hp).2.1⟩⟩

noncomputable def toC (u : Plane) : ℂ := u 0 + u 1 * I
lemma toC_inj : Function.Injective toC := by
  intro u v h
  ext i
  fin_cases i
  · simpa [toC] using congrArg Complex.re h
  · simpa [toC] using congrArg Complex.im h

variable (D : Drawing)
noncomputable def z (i : W) := toC (D.pos i)
noncomputable def direct (i j : W) : Path (z D i) (z D j) :=
  if h : valid (i,j) then
    ⟨⟨toC ∘ D.arc ⟨(i,j),h⟩, (show Continuous toC by unfold toC; fun_prop).comp
      (D.arc_cont _)⟩, by simp [z,D.arc_zero], by simp [z,D.arc_one]⟩
  else Path.segment _ _
noncomputable def walk (i j : W) : Path (z D i) (z D j) :=
  if i < j then direct D i j else (direct D j i).symm

lemma walk_mem (x : E) (h : valid (ord x)) (t : J) :
    ∃ s, toC (D.arc ⟨ord x,h⟩ s) = walk D x.1 x.2 t := by
  unfold ord at *
  unfold walk
  split <;> rename_i hh <;> simp only [hh,if_true,if_false] at h
  · exact ⟨t,by rw [direct,dif_pos h]; rfl⟩
  · change valid (x.2,x.1) at h
    exact ⟨unitInterval.symm t,by rw [direct,dif_pos h]; rfl⟩

noncomputable def hits : Finset (Edge × Edge) :=
  Finset.univ.filter fun p =>
    ¬ EdgeAdj p.1 p.2 ∧ (Set.range (D.arc p.1) ∩ Set.range (D.arc p.2)).Nonempty
def forget (p : Edge × Edge) : P := (p.1.val,p.2.val)

lemma hitRow (n : ℕ) (H : ∀ q ∈ batch n, good q = true) :
    ∃ q ∈ batch n, q ∈ (hits D).image forget := by
  by_contra! h
  have aux (l : List P) (s : ℕ)
      (u : ∀ q ∈ turns l s, good q = true)
      (v : ∀ q ∈ turns l s, q ∉ (hits D).image forget) :
      ∀ q ∈ l, Sep (walk D q.1.1 q.1.2) (walk D q.2.1 q.2.2) := by
    induction l generalizing s with
    | nil => simp
    | cons q l ih =>
      simp only [turns,List.forall_mem_cons] at u v
      refine List.forall_mem_cons.mpr ⟨?_,ih _ u.2 v.2⟩
      intro t r ht
      have U := u.1
      have V := v.1
      simp only [good, Bool.and_eq_true,bits_ok,decide_eq_true_eq] at U
      unfold turn at U V
      split at U <;> rename_i hh <;> simp only [hh,if_true,if_false] at V
      · obtain ⟨a,ha⟩ := walk_mem D q.2 U.1.1 r
        obtain ⟨b,hb⟩ := walk_mem D q.1 U.1.2 t
        exact V (Finset.mem_image.mpr ⟨(⟨_,U.1.1⟩,⟨_,U.1.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,U.2,_,⟨a,rfl⟩,
          b,toC_inj (hb.trans (ht.trans ha.symm))⟩,rfl⟩)
      · obtain ⟨a,ha⟩ := walk_mem D q.1 U.1.1 t
        obtain ⟨b,hb⟩ := walk_mem D q.2 U.1.2 r
        exact V (Finset.mem_image.mpr ⟨(⟨_,U.1.1⟩,⟨_,U.1.2⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,U.2,_,⟨a,rfl⟩,
          b,toC_inj (hb.trans (ht.symm.trans ha.symm))⟩,rfl⟩)
  exact obstruction (z D) (walk D) _ _ _ _ _ _ _ _ (aux _ _ H h)

lemma lower : 60 ≤ D.crossings := by
  let S := (hits D).image forget
  have count (l : List ℕ) (u : (l.flatMap batch).Nodup)
      (v : ∀ q ∈ l.flatMap batch, good q = true) :
      l.length ≤ ((l.flatMap batch).filter (· ∈ S)).length := by
    induction l with
    | nil => simp
    | cons n l ih =>
      simp only [List.flatMap_cons, List.nodup_append,List.forall_mem_append] at u v
      obtain ⟨q,hq,hS⟩ := hitRow D n v.1
      have hpos : 0 < ((batch n).filter (· ∈ S)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hq,decide_eq_true hS⟩)
      have := ih u.2.1 v.2
      rw [List.flatMap_cons,List.filter_append,List.length_append,List.length_cons]
      omega
  obtain ⟨u,v⟩ := clean_spec checked
  have h : 120 ≤ (hits D).card := calc
    _ = data.length := by decide
    _ ≤ _ := count data u (fun q h => (v q h).1)
    _ = _ := (List.toFinset_card_of_nodup (u.filter (· ∈ S))).symm
    _ ≤ S.card := Finset.card_le_card (by simp [Finset.subset_iff])
    _ ≤ _ := Finset.card_image_le
  change 60 ≤ (hits D).card / 2
  omega

abbrev Pt := ℕ × ℕ
abbrev Stick := ℕ × Bool
-- Each entry packs the edge, two bend coordinates and two crossing partners.
def entries : List ℕ := [911200947201, 15847871808234002, 30278213868676803, 661875788804, 786525644005,
   20659673484826406, 64743029224577209, 72886423192136410, 75051003268884414, 988136594822,
   30241023256759623, 2065806752130424, 6883102701047225, 973432242026, 35126865963844427,
   72853832269844430, 87353667681114831, 786545622443, 2101653334198044, 21350341789498446,
   902073291247, 49593894132279248, 87321006530098851, 101820748592352052, 584775620464,
   35817398609668067, 670914712868, 64060950929620069, 101788044004985672, 116287786199807673,
   9636914410998885, 50284426596778888, 599457612889, 116255124971968893, 74920385485231694,
   20633871751780506, 64621084187235709, 812659950510, 760362223714, 150864107968803715,
   203090873771502919, 35101078046342927, 875023316530, 891223056531, 148797407454286935,
   161854119253358136, 49568145090701748, 867340618951, 824977680552, 163264572120985356,
   176321243130654157, 64035212084870569, 747907344572, 705650200973, 177731663833885777,
   190788334949067378, 681769999393, 697971260194, 192198787713185398, 205255499696821399,
   93691271694797811, 81974532335201014, 825792639815, 161723532036613416, 202920821561452219,
   108158413292799432, 148668555708640235, 850144677836, 176190692142257437, 122625496329063453,
   163135693112723856, 786521623457, 190657797984864258, 137092638060596274, 177602798955695877,
   722873765078, 205124935311993479, 150700870794962695, 192069958958392698, 747175654299,
   820811248716, 232855028457937917, 247286097339069918, 786470765119, 807755862337,
   247248309857807538, 219073332522889939, 765288535158, 219109388988063959, 752129520379]
def pts : List ℕ := [1966251073, 2589622595, 2351322519, 1581143447, 1342865731,
   1966246073, 2277800763, 2158912867, 1773561187, 1654684475,
   2097184753, 2178183445, 1966237675, 1754427671, 1835302897,
   2031647375, 2072277797, 1966239371, 1860072227, 1900837519]
def unpack (n : ℕ) : Pt := (n % 65536,n / 65536 % 65536)
def point (v : W) := unpack (pts[v.val]?.getD 0)
def ends (n : ℕ) : E := (digit n 1,digit n 0)
def src (s : Stick) : W := if s.2 then (ends s.1).2 else (ends s.1).1
def A (s : Stick) := point (src s)
def B (s : Stick) := unpack (s.1 / 400)
def mate (s : Stick) := s.1 / 1717986918400 / (if s.2 then 400 else 1) % 400
def sticks := entries.flatMap fun n => [(n,false),(n,true)]
def area (x : Stick) (p : Pt) : ℤ :=
  ((A x).1 * (B x).2 + (B x).1 * p.2 + p.1 * (A x).2 : ℕ) -
  (↑((A x).2 * (B x).1 + (B x).2 * p.1 + p.2 * (A x).1 : ℕ) : ℤ)

def off (x y : Stick) : Prop :=
  (0 < area y (A x) ∧ 0 < area y (B x)) ∨ (area y (A x) < 0 ∧ area y (B x) < 0)
instance (x y : Stick) : Decidable (off x y) := by unfold off; infer_instance

def permitted (x y : Stick) : Prop :=
  area y (A x) ≠ area y (B x) ∧
  ((src x = src y ∧ area y (A x) = 0) ∨
    (x.1 = y.1 ∧ area y (B x) = 0) ∨
    (apart (ends x.1) (ends y.1) ∧ mate x = code (ends y.1) ∧ area y (A x) ≠ 0 ∧
      mate x ≠ mate (x.1,!x.2) ∧ mate x ≠ 0))
instance (x y : Stick) : Decidable (permitted x y) := by unfold permitted; infer_instance
def ok (x y : Stick) := decide (off x y ∨ off y x ∨ (permitted x y ∧ permitted y x))
def scan : List Stick → Bool
  | [] => true
  | x :: l => l.all (ok x) && scan l
set_option maxHeartbeats 30000000 in
lemma verified : scan sticks = true := by decide +kernel

lemma pairOK {l : List Stick} (h : scan l = true) {x y : Stick} (hx : x ∈ l)
    (hy : y ∈ l) (ne : x ≠ y) : off x y ∨ off y x ∨ permitted x y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [scan, Bool.and_eq_true, List.all_eq_true,ok,decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl|hx' <;> rcases List.mem_cons.mp hy with rfl|hy'
    · exact (ne rfl).elim
    · exact (h.1 _ hy').imp_right (Or.imp_right And.left)
    · rcases h.1 _ hx' with u|u|u
      exacts [Or.inr (Or.inl u),Or.inl u,Or.inr (Or.inr u.2)]
    · exact ih h.2 hx' hy'

lemma cover (e : Edge) : ∃ n ∈ entries, ends n = e.val := by
  have H : ∀ i j : W, bits.testBit (code (i,j)) = true →
      ∃ n ∈ entries, ends n = (i,j) := by decide +kernel
  exact H _ _ ((bits_ok _).mpr e.property)

noncomputable def pick (e : Edge) := (cover e).choose
lemma picked (e : Edge) : pick e ∈ entries ∧ ends (pick e) = e.val := (cover e).choose_spec
noncomputable def st (e : Edge) (b : Bool) : Stick := (pick e,b)
lemma st_mem (e : Edge) (b : Bool) : st e b ∈ sticks :=
  List.mem_flatMap.mpr ⟨pick e,(picked e).1,by cases b <;> simp [st]⟩
lemma nondeg (x : Stick) (hx : x ∈ sticks) : (A x).1 ≠ (B x).1 := by
  have H : ∀ s ∈ sticks, (A s).1 ≠ (B s).1 := by decide +kernel
  exact H _ hx

noncomputable def seg (x : Stick) (t : ℝ) : Plane :=
  !₂[(1-t)*(A x).1 + t*(B x).1,(1-t)*(A x).2 + t*(B x).2]
noncomputable def pos (v : W) : Plane := !₂[(point v).1, (point v).2]
lemma seg_zero (x : Stick) : seg x 0 = pos (src x) := by simp [seg,pos,A]
lemma seg_inj {x : Stick} (hx : x ∈ sticks) : Function.Injective (seg x) := by
  intro t u he
  have h : ((A x).1 : ℝ) ≠ (B x).1 := by exact_mod_cast nondeg _ hx
  have he' := congrArg (fun p : Plane => p 0) he
  simp [seg] at he'
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (t-u)*((A x).1-(B x).1 : ℝ) = 0 by
    linear_combination -he')).resolve_right (sub_ne_zero.mpr h)

lemma lineEq {x y : Stick} {t u : ℝ} (h : seg x t = seg y u) :
    (1-t)*area y (A x) + t*area y (B x) = (0 : ℝ) := by
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp [seg] at h0 h1
  unfold area
  push_cast
  linear_combination ((A y).2 - (B y).2 : ℝ)*h0 + ((B y).1 - (A y).1 : ℝ)*h1

lemma noOff {x y : Stick} {t u : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h : seg x t = seg y u) :
    ¬off x y := by
  have g := lineEq h
  intro ho
  have H : (0 < (area y (A x) : ℝ) ∧ 0 < (area y (B x) : ℝ)) ∨
      ((area y (A x) : ℝ) < 0 ∧ (area y (B x) : ℝ) < 0) := by unfold off at ho; exact_mod_cast ho
  rcases ht.1.eq_or_lt with rfl|ht'
  · simp at g
    simp [g] at H
  rcases H with ⟨a,b⟩|⟨a,b⟩
  · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) a.le)
      (mul_pos ht' b)).ne' g
  · exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) a.le)
      (mul_neg_of_pos_of_neg ht' b)).ne g

lemma forced {x y : Stick} {t u : ℝ} (hx : x ∈ sticks) (hy : y ∈ sticks)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (ne : x ≠ y) (h : seg x t = seg y u) : permitted x y :=
  ((pairOK verified hx hy ne).resolve_left (noOff ht h)).resolve_left (noOff hu h.symm)

noncomputable def arc (e : Edge) (t : J) : Plane :=
  if 2*t.val ≤ 1 then seg (st e false) (2*t.val) else seg (st e true) (2-2*t.val)

lemma continuous_arc (e : Edge) : Continuous (arc e) := by
  have H (s : Stick) : Continuous (seg s) := by
    unfold seg
    fun_prop
  unfold arc
  apply Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  intro x hx
  rw [hx,show (2:ℝ)-1 = 1 by norm_num]
  simp [seg,st,B]

lemma startArc (e : Edge) : arc e 0 = pos e.val.1 := by
  simp [arc,seg_zero,src,st,(picked e).2]
lemma endArc (e : Edge) : arc e 1 = pos e.val.2 := by
  norm_num [arc,seg_zero,src,st,(picked e).2]

lemma piece (e : Edge) (t : J) :
    ∃ b u, u ∈ Set.Icc (0:ℝ) 1 ∧ arc e t = seg (st e b) u ∧
      2*t.val = if b then 2-u else u := by
  unfold arc
  split
  · exact ⟨false,_,⟨by linarith [t.property.1],by assumption⟩,rfl,rfl⟩
  · exact ⟨true,_,⟨by linarith [t.property.2],by linarith⟩,rfl,by simp⟩

lemma src_eq (e : Edge) (b : Bool) : src (st e b) = if b then e.val.2 else e.val.1 := by
  simp [src,st,(picked e).2]
lemma eqPick {e f : Edge} (h : pick e = pick f) : e = f :=
  Subtype.ext ((picked e).2.symm.trans ((congrArg ends h).trans (picked f).2))

lemma arc_inj (e : Edge) : Function.Injective (arc e) := by
  intro t u he
  obtain ⟨b,r,hr,ht,et⟩ := piece e t
  obtain ⟨c,s,hs,hu,eu⟩ := piece e u
  rw [ht,hu] at he
  apply Subtype.ext
  by_cases bc : b = c
  · subst c
    rw [seg_inj (st_mem _ _) he] at et
    linarith
  have H := forced (st_mem e b) (st_mem e c) hr hs
    (fun h => bc (congrArg Prod.snd h)) he
  rcases H.2 with ⟨h,_⟩|⟨_,h⟩|⟨h,_⟩
  · rw [src_eq,src_eq] at h
    have := e.property.1.ne
    cases b <;> cases c <;> simp_all
  · have R : r = 1 := by
      have g := lineEq he
      rw [h] at g
      have hn : (area (st e c) (A (st e b)) : ℝ) ≠ 0 := by
        exact_mod_cast (show area (st e c) (A (st e b)) ≠ 0 from h ▸ H.1)
      simp [hn] at g
      linarith
    have S : s = 1 := by
      apply seg_inj (st_mem e c)
      rw [← he,R]
      simp [seg,B,st]
    norm_num [R,S] at et eu
    linarith
  · exact (h (Or.inl rfl)).elim

lemma classify {e f : Edge} (ne : e ≠ f) {b c : Bool} {r s : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : seg (st e b) r = seg (st f c) s) :
    (src (st e b) = src (st f c) ∧ r = 0) ∨
    (¬ EdgeAdj e f ∧ mate (st e b) = code f.val ∧ r ≠ 0 ∧
      mate (st e b) ≠ mate (st e (!b)) ∧ mate (st e b) ≠ 0) := by
  have H := forced (st_mem _ _) (st_mem _ _) hr hs
    (fun h => ne (eqPick (congrArg Prod.fst h))) he
  have g := lineEq he
  rcases H.2 with ⟨h,k⟩|⟨h,_⟩|⟨h,k,l,m,n⟩
  · left
    refine ⟨h,?_⟩
    have hn := H.1
    rw [k] at g hn
    simp [Ne.symm hn] at g
    exact g
  · exact (ne (eqPick h)).elim
  · right
    change apart (ends (pick e)) (ends (pick f)) at h
    change mate (st e b) = code (ends (pick f)) at k
    rw [(picked e).2,(picked f).2] at h
    rw [(picked f).2] at k
    exact ⟨h,k,fun hr => by simp [hr,l] at g,m,n⟩

def incV (e : Edge) (v : W) := v = e.val.1 ∨ v = e.val.2

lemma common {e f : Edge} {v w : W} (ne : e ≠ f)
    (a : incV e v) (b : incV f v) (c : incV e w) (d : incV f w) : w = v := by
  have he := e.property.1
  have hf := f.property.1
  have hne : e.val.1 ≠ f.val.1 ∨ e.val.2 ≠ f.val.2 := by
    by_contra! h
    exact ne (Subtype.ext (Prod.ext h.1 h.2))
  unfold incV at *
  grind

lemma src_inc (e : Edge) (b : Bool) : incV e (src (st e b)) := by
  rw [src_eq]
  cases b <;> simp [incV]

lemma incident (v : W) : ∃ e : Edge, ∃ b, src (st e b) = v := by
  have H : ∀ i : W, ∃ j : W, bits.testBit (code (i,j)) = true ∨
      bits.testBit (code (j,i)) = true := by decide +kernel
  obtain ⟨j,h|h⟩ := H v
  · exact ⟨⟨(v,j),(bits_ok _).mp h⟩,false,src_eq _ _⟩
  · exact ⟨⟨(j,v),(bits_ok _).mp h⟩,true,src_eq _ _⟩

lemma rep {e : Edge} {p : Plane} (h : p ∈ Set.range (arc e)) :
    ∃ b t, t ∈ Set.Icc (0:ℝ) 1 ∧ seg (st e b) t = p := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨b,r,hr,ht,_⟩ := piece e t
  exact ⟨b,r,hr,ht.symm⟩

lemma codeInj {e f : Edge} (h : code e.val = code f.val) : e = f := by
  apply Subtype.ext
  unfold code at h
  apply Prod.ext <;> apply Fin.ext <;> omega

lemma adj {e f : Edge} {v} (he : incV e v) (hf : incV f v) : EdgeAdj e f := by
  unfold EdgeAdj
  rcases he with rfl|rfl <;> rcases hf with h|h <;> tauto

lemma uniqueParam {x y : Stick} {r s t u : ℝ} (h : area y (A x) ≠ area y (B x))
    (h₁ : seg x r = seg y t) (h₂ : seg x s = seg y u) : r = s := by
  have H : (area y (A x) : ℝ) ≠ area y (B x) := by exact_mod_cast h
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (r-s)*((area y (A x):ℝ)-area y (B x)) = 0 by
    linear_combination lineEq h₂ - lineEq h₁)).resolve_right (sub_ne_zero.mpr H)

lemma partner {e f : Edge} (h : ¬ EdgeAdj e f) {b c : Bool} {r s : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (he : seg (st e b) r = seg (st f c) s) :
    mate (st e b) = code f.val ∧ mate (st e b) ≠ mate (st e (!b)) ∧ mate (st e b) ≠ 0 := by
  have ne : e ≠ f := by rintro rfl; exact h (.inl rfl)
  rcases classify ne hr hs he with ⟨k,_⟩|⟨_,k,_,l,m⟩
  · exact (h (adj (src_inc _ _) (k.symm ▸ src_inc f c))).elim
  · exact ⟨k,l,m⟩

lemma sameHalf {e f : Edge} {b c : Bool}
    (h : mate (st e b) = code f.val) (k : mate (st e b) ≠ mate (st e (!b)))
    (g : mate (st e c) = code f.val) : b = c := by
  by_contra ne
  have : c = !b := by cases b <;> cases c <;> simp_all
  exact k (h.trans (this ▸ g.symm))

lemma posInj : Function.Injective pos := by
  have H : ∀ i j : W, point i = point j → i = j := by decide +kernel
  intro i j h
  apply H
  have a := congrArg (fun p : Plane => p 0) h
  have b := congrArg (fun p : Plane => p 1) h
  simp [pos] at a b
  exact Prod.ext a b

noncomputable def model : Drawing where
  pos := pos
  pos_inj := posInj
  arc := arc
  arc_cont := continuous_arc
  arc_inj := arc_inj
  arc_zero := startArc
  arc_one := endArc
  no_vertex := by
    intro e v h₁ h₂ h
    obtain ⟨f,b,rfl⟩ := incident v
    have H : ¬ incV e (src (st f b)) := not_or.mpr ⟨h₁,h₂⟩
    have ne : f ≠ e := by rintro rfl; exact H (src_inc _ _)
    obtain ⟨c,s,hs,k⟩ := rep h
    rcases classify ne (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
        hs ((seg_zero _).trans k.symm) with ⟨g,_⟩|⟨_,_,g,_⟩
    · exact H (g.symm ▸ src_inc _ _)
    · exact g rfl
  adjacent_meet := by
    intro e f ne v hv hw
    have vertex (i : Edge) (h : incV i v) : pos v ∈ Set.range (arc i) := by
      rcases h with rfl|rfl
      exacts [⟨0,startArc _⟩,⟨1,endArc _⟩]
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨vertex e hv,vertex f hw⟩,?_⟩
    rintro p ⟨hp,hq⟩
    obtain ⟨b,r,hr,hp⟩ := rep hp
    obtain ⟨c,s,hs,hq⟩ := rep hq
    rcases classify ne hr hs (hp.trans hq.symm) with ⟨k,rfl⟩|⟨k,_⟩
    · rw [← hp,seg_zero]
      have h := src_inc e b
      have g : incV f (src (st e b)) := k.symm ▸ src_inc f c
      exact congrArg pos (common ne hv hw h g)
    · exact (k (adj hv hw)).elim
  nonadjacent_meet := by
    rintro e f h p ⟨hp,hq⟩ p' ⟨hp',hq'⟩
    obtain ⟨b,r,hr,hp⟩ := rep hp
    obtain ⟨c,s,hs,hq⟩ := rep hq
    obtain ⟨b',r',hr',hp'⟩ := rep hp'
    obtain ⟨c',s',hs',hq'⟩ := rep hq'
    have g := hp.trans hq.symm
    have g' := hp'.trans hq'.symm
    have rev : ¬ EdgeAdj f e := by unfold EdgeAdj at *; tauto
    obtain ⟨u,v,_⟩ := partner h hr hs g
    obtain ⟨w,z,_⟩ := partner rev hs hr g.symm
    obtain rfl := sameHalf u v (partner h hr' hs' g').1
    obtain rfl := sameHalf w z (partner rev hs' hr' g'.symm).1
    have ne : st e b ≠ st f c := by
      intro he
      have := eqPick (e := e) (f := f) (congrArg Prod.fst he)
      subst f
      exact h (.inl rfl)
    rw [← hp,← hp',uniqueParam (forced (st_mem _ _) (st_mem _ _) hr hs ne g).1 g g']
  no_triple := by
    intro p h e f g he hf hg
    by_cases u : e = f
    · exact Or.inl u
    by_cases v : e = g
    · exact Or.inr (Or.inl v)
    obtain ⟨b,r,hr,k⟩ := rep he
    obtain ⟨c,s,hs,l⟩ := rep hf
    obtain ⟨d,t,ht,m⟩ := rep hg
    have nr : r ≠ 0 := by rintro rfl; exact h ⟨_,(seg_zero _).symm.trans k⟩
    rcases classify u hr hs (k.trans l.symm) with ⟨_,a⟩|⟨_,a,_⟩
    · exact (nr a).elim
    rcases classify v hr ht (k.trans m.symm) with ⟨_,a⟩|⟨_,w,_⟩
    · exact (nr a).elim
    exact .inr (.inr (codeInj (a.symm.trans w)))

lemma upper : model.crossings ≤ 60 := by
  let l := sticks.filter (fun x => mate x ≠ 0)
  let F (p : Edge × Edge) := (code p.1.val,code p.2.val)
  have h : (hits model).card ≤ (l.map (fun x => (code (ends x.1),mate x))).toFinset.card := by
    apply Finset.card_le_card_of_injOn F
    · rintro ⟨e,f⟩ h
      obtain ⟨_,h,p,he,hf⟩ := Finset.mem_filter.mp h
      obtain ⟨b,r,hr,k⟩ := rep he
      obtain ⟨c,s,hs,k'⟩ := rep hf
      obtain ⟨a,_,m⟩ := partner h hr hs (k.trans k'.symm)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨st e b,
        List.mem_filter.mpr ⟨st_mem _ _,decide_eq_true m⟩,
        Prod.ext (congrArg code (picked e).2) a⟩)
    · intro p _ q _ h
      exact Prod.ext (codeInj (congrArg Prod.fst h)) (codeInj (congrArg Prod.snd h))
  have hl : l.length = 120 := by decide +kernel
  have H := h.trans (List.toFinset_card_le _)
  rw [List.length_map,hl] at H
  change (hits model).card / 2 ≤ 60
  omega

end OMA_Helpers

open OMA_Helpers
theorem OMA.solution : type_of% @OMA.S_mo_375927.main := by
  unfold cr
  apply le_antisymm
  · exact (Nat.sInf_le (Set.mem_range_self model)).trans upper
  · apply le_csInf (show (Set.range Drawing.crossings).Nonempty from ⟨_,model,rfl⟩)
    rintro _ ⟨D,rfl⟩
    exact lower D
