import OMAStatements.S_oeis_a310279

namespace OMA.S_oeis_a310279






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 26

/-- Field k of the B-bit fields packed in the natural number T, as stored. The table accessors call
the kernel's natural number primitives directly: through the operators' type-class instances the
kernel decisions take more memory. -/
def tgetN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- Field k of the B-bit fields packed in T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := Int.subNatNat (tgetN T B k) off

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 647346830428119549521
  | 1 => 609337611792369074736
  | 2 => 651065929745914210733
  | 3 => 649875817260532477357
  | 4 => 687885035896282952142
  | 5 => 725968563925882877423
  | 6 => 498733925322585418091
  | 7 => 536817525988672251210
  | 8 => 685503649772521111056
  | 9 => 647421212458455907855
  | 10 => 610528886530260810222
  | 11 => 572445358500660884941
  | 12 => 614173603817719113100
  | 13 => 612983491332337379724
  | 14 => 649801435230196119023
  | 15 => 611793379946467274124
  | 16 => 573709779280380441005
  | 17 => 611718997916130915790
  | 18 => 686693761158391216656
  | 19 => 538081946768391807306
  | 20 => 576165547434478640425
  | 21 => 534436139864910410156
  | 22 => 535626251250780515724
  | 23 => 574901054018272176491
  | 24 => 576091165404142282091
  | 25 => 648611323844326013423
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 14) : ℤ := tget 422642268273258112297 5 16 i.val

def Bc (i : Fin 14) : ℤ := tget 689149456676002508206 5 16 i.val

def Cc (s : Fin 26) (i : Fin 14) : ℤ := tget (CcT s.val) 5 16 i.val

/-- The potential t at v. -/
def pot (v : V) (i : Fin 14) : ℤ := Ac i * v.1 + Bc i * v.2.1 + Cc v.2.2 i

/-- The largest potential at v. -/
def F (v : V) : ℤ := max (max (max (max (max (max (max (max (max (max (max (max (max (pot v 0) (pot v 1)) (pot v 2)) (pot v 3)) (pot v 4)) (pot v 5)) (pot v 6)) (pot v 7)) (pot v 8)) (pot v 9)) (pot v 10)) (pot v 11)) (pot v 12)) (pot v 13)

theorem le_F0 (v : V) : pot v 0 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_refl _)))))))))))))
theorem le_F1 (v : V) : pot v 1 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))))
theorem le_F2 (v : V) : pot v 2 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))))
theorem le_F3 (v : V) : pot v 3 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))))
theorem le_F4 (v : V) : pot v 4 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))))
theorem le_F5 (v : V) : pot v 5 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))))
theorem le_F6 (v : V) : pot v 6 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))))
theorem le_F7 (v : V) : pot v 7 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))))
theorem le_F8 (v : V) : pot v 8 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))))
theorem le_F9 (v : V) : pot v 9 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
theorem le_F10 (v : V) : pot v 10 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))
theorem le_F11 (v : V) : pot v 11 ≤ F v := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
theorem le_F12 (v : V) : pot v 12 ≤ F v := le_max_of_le_left (le_max_right _ _)
theorem le_F13 (v : V) : pot v 13 ≤ F v := le_max_right _ _

theorem le_F (v : V) (i : Fin 14) : pot v i ≤ F v := by
  fin_cases i
  exacts [le_F0 v, le_F1 v, le_F2 v, le_F3 v, le_F4 v, le_F5 v, le_F6 v, le_F7 v, le_F8 v, le_F9 v, le_F10 v, le_F11 v, le_F12 v, le_F13 v]

theorem F_le (v : V) (t : ℤ) (h0 : pot v 0 ≤ t) (h1 : pot v 1 ≤ t) (h2 : pot v 2 ≤ t) (h3 : pot v 3 ≤ t) (h4 : pot v 4 ≤ t) (h5 : pot v 5 ≤ t) (h6 : pot v 6 ≤ t) (h7 : pot v 7 ≤ t) (h8 : pot v 8 ≤ t) (h9 : pot v 9 ≤ t) (h10 : pot v 10 ≤ t) (h11 : pot v 11 ≤ t) (h12 : pot v 12 ≤ t) (h13 : pot v 13 ≤ t) : F v ≤ t :=
  max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (max_le (h0) h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13

theorem F_le_all (v : V) (t : ℤ) (h : ∀ i, pot v i ≤ t) : F v ≤ t :=
  F_le v t (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11) (h 12) (h 13)

theorem max_ex {v : V} {a b : ℤ} (ha : ∃ i, a = pot v i) (hb : ∃ i, b = pot v i) :
    ∃ i, max a b = pot v i := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem exists_F (v : V) : ∃ i, F v = pot v i :=
  max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (max_ex (⟨0, rfl⟩) ⟨1, rfl⟩) ⟨2, rfl⟩) ⟨3, rfl⟩) ⟨4, rfl⟩) ⟨5, rfl⟩) ⟨6, rfl⟩) ⟨7, rfl⟩) ⟨8, rfl⟩) ⟨9, rfl⟩) ⟨10, rfl⟩) ⟨11, rfl⟩) ⟨12, rfl⟩) ⟨13, rfl⟩

/-- The level of class s beyond which the far argument runs (the near box of class s covers the rest). -/
def R0N (s : Fin 26) : ℕ := tgetN 30515915470618546992498587276201688135782483676 6 s.val

def R0c (s : Fin 26) : ℤ := (R0N s : ℤ)

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
here all of them. -/
def repB (s : Fin 26) (t : Fin 14) : Bool := decide (tgetN 37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959615 1 (s.val * 14 + t.val) = 1)

def repC (s : Fin 26) : Bool := decide (tgetN 67108863 1 s.val = 1)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 26 × Fin 26 × ℤ × ℤ) (j : Fin 14) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 26 × Fin 26 × ℤ × ℤ) (j : Fin 14) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 26) (a1 b1 a2 b2 a3 b3 i0 : Fin 14) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0 ∧
      l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0 = 0 ∧
      l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0 = 0 ∧
      0 < l1 * (Cc s a1 - Cc s b1 - t1) + l2 * (Cc s a2 - Cc s b2 - t2) +
        l3 * (Cc s a3 - Cc s b3 - t3) + l0 * (r - Cc s i0))
    (h1 : pot (x, y, s) a1 ≤ pot (x, y, s) b1 + t1) (h2 : pot (x, y, s) a2 ≤ pot (x, y, s) b2 + t2)
    (h3 : pot (x, y, s) a3 ≤ pot (x, y, s) b3 + t3) (h0 : r ≤ pot (x, y, s) i0) : False := by
  obtain ⟨hl1, hl2, hl3, hl0, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e0 := mul_le_mul_of_nonneg_left h0 hl0
  have hx' : (l1 * (Ac a1 - Ac b1) + l2 * (Ac a2 - Ac b2) + l3 * (Ac a3 - Ac b3) - l0 * Ac i0) * x = 0 := by
    rw [hx, zero_mul]
  have hy' : (l1 * (Bc a1 - Bc b1) + l2 * (Bc a2 - Bc b2) + l3 * (Bc a3 - Bc b3) - l0 * Bc i0) * y = 0 := by
    rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3 e0
  nlinarith [e1, e2, e3, e0, hx', hy', hk]

/-- The neighbor slots of potential t: slots 0 and 1 on the side of the previous potentials and
slots 2 and 3 on the side of the next ones, nearest first; unused slots hold t itself. -/
def nb (t : Fin 14) (k : Fin 4) : Fin 14 :=
  ⟨(tget 21995790118890912616146639023241995742877693020462147909621931581709 4 0 (t.val * 4 + k.val)).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 14) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 14) : Bool := decide (tget 16125 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 14) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 14 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 14) (f : ℕ) : ℤ := tget 604366744233595572729060699059591042448645048849319200281648445732869354479296090035848292712584008213540004790188574016817101448155658381564316632938418332041894628334306319982474519561926846204705128130754950882258580133930617909558275686594213967686885953949150638259684929365027174282235466840517394347452434797878302941587148801646274130045557978031936463034025293407957036886723056420493964429275794298722794024474443425829530702945976645479155310125244422747001935945717157356114619227834977152090304381904640821588003982140574583906926104425612219735179581804094267801516976121774008757949393016669400073284106588163869715868594309334476106620336510225448679719475233359669473329850929923184944498632464692128626652849330442940786987998490695890513366187867775725068319784040184816626282604351065558367731912484857370833223317952201079863808853388265675584593823941147075071498628366977093772252907671851636434960256289105141964812741087422297086538400098254058702230968584063003695502377506150082687876179099967745965301614688176819928100705993422703806250002104277009416541188760790126371718347462652954393734579018981092373372819322198542676052747891480993276500536631405038621493834874735479024127297669364542461875788909238007561093467334687568335618081587753020814500505045370742187082893495305484068521840543498588437180117675791776831345076718142061771385710454127194222268261853740144125861717254135398386828066579522141211341254002099903251328018651668634508838748176176970650516138864876672731076225108444076882935996788354762596853989364073089189105540556181561482319044905008505700000271002795752837365529071893641282436647341960395634260368906076492118771672364081546573036748172807803793263457055569691175518694161825880238831611711198154023827448506650080459259853694283592520395450997652254130232303813210150264406059851954172943411170893466172177839428391983917162885888967078260700415180041939804764702185567155478860598979236760242857274837730374516402152803075938955635975353695358702763566343952151598936854433503676382792110754886367015303473066309893567765392925617096703673003672794363686947257964629394691108210599133655343074700918077929216435819617466917433398429584200732160979918887408565268761757051556158891188876394121800809587320913073516835145377148373657268885409560986519257303391388809773553120228784256742207767191240448147909437679861622080730171684003593413116455312935106161425382996070933666343242071924887645428284230145679424 7 64 ((t.val * 14 + j.val) * 6 + f)

def fk1 (t j : Fin 14) : Fin 14 := ⟨(fd t j 0).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

def fk2 (t j : Fin 14) : Fin 14 := ⟨(fd t j 1).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

/-- The x and y parts of the far certificate of (t, j) cancel. -/
def farXY (t j : Fin 14) : Bool :=
  decide (0 ≤ fd t j 2 ∧ 0 ≤ fd t j 3 ∧ 0 ≤ fd t j 5 ∧ 0 ≤ fd t j 4 ∧
    fd t j 2 * (Ac (fk1 t j) - Ac t) + fd t j 3 * (Ac (fk2 t j) - Ac t) + fd t j 5 * (Ac t - Ac j) -
      fd t j 4 * Ac t = 0 ∧
    fd t j 2 * (Bc (fk1 t j) - Bc t) + fd t j 3 * (Bc (fk2 t j) - Bc t) + fd t j 5 * (Bc t - Bc j) -
      fd t j 4 * Bc t = 0)

/-- The constants of the far certificate of (t, j) at class s add up to a positive number. -/
def farC (s : Fin 26) (t j : Fin 14) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- The far certificates of the maximal potential t are valid. -/
def farsOK (t : Fin 14) : Bool :=
  (List.finRange 14).all fun j => !nonadj t j || (farXY t j && (List.finRange 26).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 26) (t j : Fin 14) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
    (h : F (x, y, s) = pot (x, y, s) t) (hF : R0c s < F (x, y, s)) :
    pot (x, y, s) j ≤ pot (x, y, s) t + (-2) := by
  by_contra hc
  have q := of_decide_eq_true hxy
  exact farkas x y s (fk1 t j) t (fk2 t j) t t j t 0 0 1 (R0c s + 1) (fd t j 2) (fd t j 3) (fd t j 5) (fd t j 4)
    ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) (pair_of (le_F _ _) h) (not_pair2 hc) (bound_of hF h)

/-- Certificates of the side facts, the same for every class: for a facet t, entry i of t, for the
slots (0, 2), (0, 3), (1, 2), (1, 3), has fields k, mk, mL, mR, m0 for the facts pot k ≤ pot t,
pot t ≤ pot (left slot) + 1, pot t ≤ pot (right slot) + 1 and R0c s + 1 ≤ pot t. -/
def sd (t : Fin 14) (i f : ℕ) : ℤ := tget 27302482936694811924843156688068542922903313330669178048945372350188952697679084355161532879033352700966505884627746310859953747907762560065052168750106698037747808438078940856004366588101435989686158831031505529226017835426164546799466810098817134939877030865137792956991923330863982515310019772449723552242289811457740977579094642834806624277162782180794720470855506614610415445354251289282282225777130468415684286043282729940516845946782826279975238457918350541540608975656776728501965569809644865615904 6 32 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 14) (i : ℕ) : Fin 14 := ⟨(sd t i 0).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 26) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 26).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 14).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 26) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The edges of E by position p: source and target class, cell offset, and the potential changes dl
(entry p * 14 + j). -/
def srcv (p : ℕ) : ℕ := tgetN 2517539153386853164989844024427228078986907077213862292525367214912403931339805995991178902376513903370275958573448894305967176210564862608179200 5 p

def tgtv (p : ℕ) : ℕ := tgetN 1809173852129885134782354168248633121969459416358182550157466183008951811301732242714559281533023202128432039001959281959018986800026871469709473 5 p

def tgtF (p : ℕ) : Fin 26 := ⟨tgtv p % 26, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 21014403304743722246548821394702367558940979357717757042680306580074263359160079563882742708438917538790104539629448 4 8 p

def dyv (p : ℕ) : ℤ := tget 21014403304743722246548301942569295402090529157264360498141355024864719873025644742567445555580800857485161099921528 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 14) : ℕ := tgetN 13043559174126152760682256823097663782398814635013537885609784518676135832955307398295827196409452169347749444891957667435012299991004515828462553980269617147718229366595250524444170523095384879414095699801003895013267899835160145516989584659674708918891846852612037190682295824471826377294464100563942934641823875738832144690909823526942304429388303666176512470653228097120529402414341729222161263871570574127988679245775261727587503263812319654545552659774011352180197458586438104528690288852076475140328528032305050100159444005678777417025445330582826782850647509528171051082308747149002171361864433107607603609437749961783698208392062977268196167327381350727455312385877879971064930830563183000545908404351014606540862232164534141436305726445926607925504128767117615298325503545430729167569968931451685185759810752658866908077430727410920341888619491861185091506662004093868352474457644466921432714495588844532516251848404995476110204803896487602970679369147219269520234467618713963160718021748173290524438749931777487107130320096071912717296699653952184345149538865351053993634901357333758218124396196862651602944746657861506759148391527539704977870374516696142658692175296052458630935379859630540274536531898170113948618332834488215233190679674179619338429597407981681953548259820833348167143413535496483078323956434447369577125453785640611532128569718864475991356271769011259329252780348767389730008012545796037578043430084411620725356337802347873882164924351541195694942081415665734858633897615333763564295905796505134047413351341916893514725610595197095747864784793290188620235525344772762261251817517862057847 4 (p * 14 + j.val)

def dlv (p : ℕ) (j : Fin 14) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with the edges of a list l from position p on, every edge moves, and every
potential changes by at most one along every edge. -/
def dlOKl : List (Fin 26 × Fin 26 × ℤ × ℤ) → ℕ → Bool
  | [], _ => true
  | e :: l, p => decide (srcv p = e.1.val ∧ tgtv p = e.2.1.val ∧ dxv p = e.2.2.1 ∧ dyv p = e.2.2.2 ∧
        (e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1)) &&
      ((List.finRange 14).all fun j => decide (dlv p j = dl e j ∧ dl e j ≤ 1 ∧ -dl e j ≤ 1)) && dlOKl l (p + 1)

/-- The edge tables agree with E. -/
def dlOK : Bool := dlOKl E 0

/-- The slack class of a slack d ≥ 0: 2 when d ≥ 2, else d. -/
def scl (d : ℤ) : Fin 3 := if 2 ≤ d then 2 else if d = 1 then 1 else 0

theorem scl_le (d : ℤ) (hd : 0 ≤ d) : ((scl d).val : ℤ) ≤ d := by
  have e2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
  have e1 : ((1 : Fin 3).val : ℤ) = 1 := rfl
  have e0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
  unfold scl
  split_ifs <;> omega

theorem scl_eq (d : ℤ) (hd : 0 ≤ d) (h1 : (scl d).val ≤ 1) : d = (scl d).val := by
  have e2 : (2 : Fin 3).val = 2 := rfl
  have e1 : (1 : Fin 3).val = 1 := rfl
  have e0 : (0 : Fin 3).val = 0 := rfl
  unfold scl at *
  split_ifs at * <;> omega

/-- The pattern (c0, c1, c2, c3) of slack classes of the slots of t can occur beyond R0c: unused
slots have class 0, and a facet has no slot on each side of class at most 1. -/
def padOK (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  (real t 0 || decide (c0 = 0)) && (real t 1 || decide (c1 = 0)) && (real t 2 || decide (c2 = 0)) &&
    (real t 3 || decide (c3 = 0))

def closeL (t : Fin 14) (c0 c1 : ℕ) : Bool := (real t 0 && decide (c0 ≤ 1)) || (real t 1 && decide (c1 ≤ 1))

def closeR (t : Fin 14) (c2 c3 : ℕ) : Bool := (real t 2 && decide (c2 ≤ 1)) || (real t 3 && decide (c3 ≤ 1))

def adm (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  padOK t c0 c1 c2 c3 && (!facetB t || !closeL t c0 c1 || !closeR t c2 c3)

/-- Descent rules beyond F = R0c s, one word of 29 bits per class s, potential t and admissible
pattern (c0, c1, c2, c3), at position POFF t + (the rank of the pattern among the admissible patterns
of t): kind 0 names an edge by its position in E; kind 1 is a Farkas certificate: multipliers m1, m2,
m3 of the slot facts of slots k1, k2, k3 (slack ≥ c for a multiplier ≥ 0, slack ≤ c for a negative
multiplier, where c ≤ 1) and l0 ≥ 0 of the bound R0c s + 1 ≤ pot t, whose x and y parts cancel and
whose constants add up to a positive number; kind 2 is a line of slot k1 without lattice points
(modulus l0). Fields from bit 0: kind (2 bits), edge position (7), k1, k2, k3 (2 each), m1, m2, m3
(4 each, stored as value + 8), l0 (2). -/
def ruleT : ℕ := 158236627501643123152109289910950128129266362604336690445823861578836451123453380003683834388577973744775638609976349026462340542657375674563893321784686473797695811423717723254989591836499530443551164841394636260908954733407670997719020606019037202800411954131806979334110687414324924202591279803762833347028504612371806982635754828233147073704643807235421664814479027722309733127100693588543107690087077840924932886527301401056030807866896594713495162377042828047911804868703935029900177788362815867864358210728285048056142903709559192477807840983627030733146875660417463529038760640919599757279581363405382978996764761547026104974638673515879548993124273933260151189534800367932814038089374846202062444161550969802180428560030978292558885174956308067635958246263284866010372530721184970029730179063141349959032421051708136531969751538268966063578262036356171438426449040086296360983320014017632540716415834750383631474144949871135395246320160235228116328832133857931270840995277235836117220016115284201032917509151415188231332420496947272294537099490065645130882293566145001243801313882858291277962665137758423850936253272747409256816781015653119656210174250818080689209533528688461454149456012760801013719098135316572434856363760654967121493949332800982586599845290348903654475015390706851358984069670593778775701247217690586588920459287344011904953607605382938581060069335721800203877783458144131997091267567095890266133468286879169333755704577585818973765058675449290756283712739780216921211874688330685251377715276148489283168986921288996341661418149102406062896939916869676751142896036525453686739506074033837139051794830107439824067767645177817022016469667151008755421010714503813859278998448938473373610847364894780101979516323407075914709635558799802032118486446546379717186008647169136086237781950620134367517323472593229705740124604678780834941749251792644261410797400185702765032763508759305747558524059609488003195224790867056371686064232361912566597922748118888668404055376462159118949800118105942261148484802437821124802642025083649474652984244223294690484597070253720458181568941211400025310120660643106172454156601080693155695634574107120456052388902093952759677812396558090590314276135495478660259220435483000812478905481992786180302081517586509611656792775974409571431236943747500647086592014933526274488596032539500686998624374881511763079702710112946353800968708842777399690823728478366349959444221592327113284180109898785887643686149089533103061693444236273175206976997964020210459921820899515352454580541652070575916500364716351578321428712337444921856771012330054013398040000329544189657190838193887682716066996815322062209267354535797643839478739427842751684691884261598057356321643085727074772615650028258148636003741575592578477145443004617390246472964649875019604169233628714789106406455059240171579422799555102540543258960753323842301282578183823018988297118421025503375711502092833397590251613828832564856418233343138474772787777485985832622314621604253571825738490194284478279826238804028024292677083204266573319012292387169040118636001609506148745995444327190888212069028473762386296741446793105498738990750232427334194838313146117687614069840172600528337185616685842613107903770288085975213174126444295384796621700188538777327396580734261381813850936181820296402675267722985617116653205222101927260572417651179312482084960094812574872185004215254717382065970287703420207865648311766374995762210147761745531219516587302892397142685477703565467906639555065543559998359616613639894094990960088910958713777530747095740727342341754438696078686196929827467432270780461352188254221456121313764704068011832668173176035152681284308087742297196993545326407361280349122214648252007195675154386094298048417945151752728258742446819690092639211860668357823692137646354502582854929629852945108634092183685460800694944548968725562741484446555853810867906157392588421739543441353298927864825573667359246112887123816817949609397787494473742707041967400098904060466725889484163937484263544121799559865854156204010206803934480734653628028895350162904158172652385272586881977841028657063576449363249881761667712584078542678204414900219641136746228907024139776721463666063011418019735964065898007270418369928550804126484939444382874115357060711925715739842183369071697087418412102323340483502913419111312201923106145328399235342668986672244414229956899094437173815556299350297173759183140331380613100747841636340681369876285892753686268345925132808922070927345314488763954972503830745849302479988221864022344640985010448367244699765248702670143117111158972524222185382608024046881746421839193619823543683126539048827497819167159444082678072083685515610373809896459774958260280123208662993546564482309963408429543614877013573714771916988721050154894122084130291855268609251650635994994745000042028053845707791093338550262386586375402127987293816712432921391264804884288291719484520752540507329001424127297799967238786844647855556175848117429625562756809572527457339430880713503218375311748271515746517792923380880907322364023752912670157011192229382963508442588705025262960407529093480029960262656277508799221724938505860301287213110164863852553169453351406062368997630487066796281627901440797298234529768954183830484555945634751368092270815560443782993409711635742597667230699555309011927747649011002929626902408090705892274162009735244363656284892740720041513668629236984895704738610373568728033084877517022872830730041916106926600597632953212282958598123958860308968650182676919565675045565772688253729677957052161812058170872940044301581550330520212618068376662968000119300
def ruleV : ℕ := 247079508665551832715988882263364390526968893601450334213844843708095422246726929273258162570188840584865986377347212295474802168724938668067902432900828055531205485907835912856958141241890307634550804476866407078608303136304623947550790302871236533461028556330945691617090993327400552220395122355724720808778304501214584262647071877041095601073839666086119874568243513944526008268712330102762166068254041236720291421808496553599436100631244707106666680620072494149892655624683454109387631204873665507218798615596787923246281195740018675580013970933081986905424417231136806951403477612425264719381540239047996515030415572153941189291347253434540468701834401351629730084593016122478297979608567810007061187887546407818108390682080865081079054267935171964587366568518183050202434931688749654352196193179324214180832464687504184165615913937910517867911398414580001274476467926207557806157987840

def rword (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN ruleV 29 (tgetN ruleT 7 (Nat.add (Nat.mul s.val 102) (Nat.add (tgetN 241953150963993615018882303360 7 t.val) (tgetN 440053729324801121915659636619497276498480864851867196006500585773734154092561082369939472277433178217048682242933625005426529798146174968885227270250656806843212587423879589718566734508096112119579214217676293807856881485514893512001174784136438013388240204156929572426964780076477293580707936766047228986158522644150136997855198865509106308971433375129588720566692584759559523556418634133168022857780850837676320827420310792783508508311194843875786706768775864491012029126068232244064843099169212902550467400445475917846081137674667066160186008709122739420147131694789914300674685090411984806656829020738185696823468540663657313253545660294863201483481608970082228670689927578707109634634568407980555165557533001789259771500930787461136636519224223994233252508823738280218609401821084846668778315471553072222300052571912314911362459562824208262042537858557958880341378521694514383958476897899918725026020704258056650585031422429980775337106530607126872495954078436748687585231238886787370039246101040655265937992197003594680592506786609207202636751918586742499996946945501926099038778495966730638176776050109544858634748741516311341564047879389651067038769685960009480250874816728709152256653331272731396316651298678965156772058062497558833476316568019127333568354491929402134314870082895872 4
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.val 81) c0) (Nat.mul 3 c1)) (Nat.mul 9 c2)) (Nat.mul 27 c3))))))

/-- The field of B bits from bit o of the word w. -/
def fld (w o B : ℕ) : ℕ := Nat.mod (Nat.shiftRight w o) (Nat.pow 2 B)

def rk (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 0 2

def re (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 2 7

def rsl (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 :=
  ⟨fld (rword s t c0 c1 c2 c3) (Nat.add 9 (Nat.mul 2 i)) 2 % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := Int.subNatNat (fld (rword s t c0 c1 c2 c3) (Nat.add 15 (Nat.mul 4 i)) 4) 8

def rl0 (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℤ := Int.ofNat (fld (rword s t c0 c1 c2 c3) 27 2)

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 14) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 14) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 26) (t : Fin 14) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 96 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 0)) 1) (Nat.add c0 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 1)) 1) (Nat.add c1 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 2)) 1) (Nat.add c2 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 3)) 1) (Nat.add c3 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
    decide (0 ≤ rl0 s t c0 c1 c2 c3 ∧
      (rm s t c0 c1 c2 c3 0 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1) ∧ (rm s t c0 c1 c2 c3 1 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 1) ≤ 1) ∧
      (rm s t c0 c1 c2 c3 2 < 0 → cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 2) ≤ 1) ∧
      rm s t c0 c1 c2 c3 0 * dA t (rsl s t c0 c1 c2 c3 0) + rm s t c0 c1 c2 c3 1 * dA t (rsl s t c0 c1 c2 c3 1) + rm s t c0 c1 c2 c3 2 * dA t (rsl s t c0 c1 c2 c3 2) +
        rl0 s t c0 c1 c2 c3 * Ac t = 0 ∧
      rm s t c0 c1 c2 c3 0 * dB t (rsl s t c0 c1 c2 c3 0) + rm s t c0 c1 c2 c3 1 * dB t (rsl s t c0 c1 c2 c3 1) + rm s t c0 c1 c2 c3 2 * dB t (rsl s t c0 c1 c2 c3 2) +
        rl0 s t c0 c1 c2 c3 * Bc t = 0 ∧
      0 < rm s t c0 c1 c2 c3 0 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0)) +
        rm s t c0 c1 c2 c3 1 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 1) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 1)) +
        rm s t c0 c1 c2 c3 2 * ((cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 2) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 2)) + rl0 s t c0 c1 c2 c3 * (R0c s + 1 - Cc s t))

/-- Kind 2: the line of slot k1 has no lattice points. -/
def ok2 (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern of slack classes that can occur at the maximal potential t has a valid rule. -/
def rulesOK (t : Fin 14) : Bool :=
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
    !adm t c0 c1 c2 c3 || (List.finRange 26).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

/-- The side certificates and the edge tables. The kernel decisions are definitions, which the
elaborator checks one after another, and the large ones come in pieces (one per potential or class):
as theorems they run in parallel and their memory adds up. -/
def tables_ok_dec : PLift (sidesOK = true ∧ dlOK = true) := ⟨by
  decide +kernel⟩

theorem tables_ok : sidesOK = true ∧ dlOK = true := tables_ok_dec.down

def farsOK0_dec : PLift (farsOK 0 = true) := ⟨by
  decide +kernel⟩

def farsOK1_dec : PLift (farsOK 1 = true) := ⟨by
  decide +kernel⟩

def farsOK2_dec : PLift (farsOK 2 = true) := ⟨by
  decide +kernel⟩

def farsOK3_dec : PLift (farsOK 3 = true) := ⟨by
  decide +kernel⟩

def farsOK4_dec : PLift (farsOK 4 = true) := ⟨by
  decide +kernel⟩

def farsOK5_dec : PLift (farsOK 5 = true) := ⟨by
  decide +kernel⟩

def farsOK6_dec : PLift (farsOK 6 = true) := ⟨by
  decide +kernel⟩

def farsOK7_dec : PLift (farsOK 7 = true) := ⟨by
  decide +kernel⟩

def farsOK8_dec : PLift (farsOK 8 = true) := ⟨by
  decide +kernel⟩

def farsOK9_dec : PLift (farsOK 9 = true) := ⟨by
  decide +kernel⟩

def farsOK10_dec : PLift (farsOK 10 = true) := ⟨by
  decide +kernel⟩

def farsOK11_dec : PLift (farsOK 11 = true) := ⟨by
  decide +kernel⟩

def farsOK12_dec : PLift (farsOK 12 = true) := ⟨by
  decide +kernel⟩

def farsOK13_dec : PLift (farsOK 13 = true) := ⟨by
  decide +kernel⟩

theorem farsOK_all (k : Fin 14) : farsOK k = true := by
  fin_cases k
  exacts [farsOK0_dec.down, farsOK1_dec.down, farsOK2_dec.down, farsOK3_dec.down, farsOK4_dec.down, farsOK5_dec.down, farsOK6_dec.down, farsOK7_dec.down, farsOK8_dec.down, farsOK9_dec.down, farsOK10_dec.down, farsOK11_dec.down, farsOK12_dec.down, farsOK13_dec.down]

def rulesOK0_dec : PLift (rulesOK 0 = true) := ⟨by
  decide +kernel⟩

def rulesOK1_dec : PLift (rulesOK 1 = true) := ⟨by
  decide +kernel⟩

def rulesOK2_dec : PLift (rulesOK 2 = true) := ⟨by
  decide +kernel⟩

def rulesOK3_dec : PLift (rulesOK 3 = true) := ⟨by
  decide +kernel⟩

def rulesOK4_dec : PLift (rulesOK 4 = true) := ⟨by
  decide +kernel⟩

def rulesOK5_dec : PLift (rulesOK 5 = true) := ⟨by
  decide +kernel⟩

def rulesOK6_dec : PLift (rulesOK 6 = true) := ⟨by
  decide +kernel⟩

def rulesOK7_dec : PLift (rulesOK 7 = true) := ⟨by
  decide +kernel⟩

def rulesOK8_dec : PLift (rulesOK 8 = true) := ⟨by
  decide +kernel⟩

def rulesOK9_dec : PLift (rulesOK 9 = true) := ⟨by
  decide +kernel⟩

def rulesOK10_dec : PLift (rulesOK 10 = true) := ⟨by
  decide +kernel⟩

def rulesOK11_dec : PLift (rulesOK 11 = true) := ⟨by
  decide +kernel⟩

def rulesOK12_dec : PLift (rulesOK 12 = true) := ⟨by
  decide +kernel⟩

def rulesOK13_dec : PLift (rulesOK 13 = true) := ⟨by
  decide +kernel⟩

theorem rulesOK_all (k : Fin 14) : rulesOK k = true := by
  fin_cases k
  exacts [rulesOK0_dec.down, rulesOK1_dec.down, rulesOK2_dec.down, rulesOK3_dec.down, rulesOK4_dec.down, rulesOK5_dec.down, rulesOK6_dec.down, rulesOK7_dec.down, rulesOK8_dec.down, rulesOK9_dec.down, rulesOK10_dec.down, rulesOK11_dec.down, rulesOK12_dec.down, rulesOK13_dec.down]

theorem far_ok (s : Fin 26) (t j : Fin 14) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
    farXY t j = true ∧ farC s t j = true := by
  have h := farsOK_all t
  unfold farsOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have hn : nonadj t j = true := by simp [nonadj, hjt, hjn]
  have h' := h j
  rw [hn] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at h'
  have h2 := h'.2 s
  rw [hrep] at h2
  exact ⟨h'.1, by simpa using h2⟩

theorem side_ok (s : Fin 26) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
    (hi : (kl = 0 ∧ kr = 2 ∧ i = 0) ∨ (kl = 0 ∧ kr = 3 ∧ i = 1) ∨ (kl = 1 ∧ kr = 2 ∧ i = 2) ∨
      (kl = 1 ∧ kr = 3 ∧ i = 3))
    (hl : real t kl = true) (hr : real t kr = true) : sideXY t kl kr i = true ∧ sideC s t kl kr i = true := by
  have h := tables_ok.1
  unfold sidesOK at h
  simp only [List.all_eq_true, List.mem_finRange, forall_const] at h
  have h' := h t
  rw [hsp] at h'
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h'
  have key : sideOK t kl kr i = true := by
    rcases hi with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact h'.1.1.1
    · exact h'.1.1.2
    · exact h'.1.2
    · exact h'.2
  unfold sideOK at key
  rw [hl, hr] at key
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const] at key
  have h2 := key.2 s
  rw [hrep] at h2
  exact ⟨key.1, by simpa using h2⟩

theorem rule_ok (s : Fin 26) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
    (ha : adm t c0 c1 c2 c3 = true) : ruleOK s t c0 c1 c2 c3 = true := by
  have h := rulesOK_all t
  unfold rulesOK at h
  simp only [List.all_eq_true, List.mem_range] at h
  have h' := h c0 h0 c1 h1 c2 h2 c3 h3
  rw [ha] at h'
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_finRange, forall_const] at h'
  have h4 := h' s
  rw [hrep] at h4
  simpa using h4

theorem dlOKl_spec : ∀ (l : List (Fin 26 × Fin 26 × ℤ × ℤ)) (p : ℕ), dlOKl l p = true →
    ∀ i (hi : i < l.length), (srcv (p + i) = l[i].1.val ∧ tgtv (p + i) = l[i].2.1.val ∧ dxv (p + i) = l[i].2.2.1 ∧
      dyv (p + i) = l[i].2.2.2 ∧ (l[i].2.2.1 ≠ 0 ∨ l[i].2.2.2 ≠ 0 ∨ l[i].1 ≠ l[i].2.1)) ∧
      ∀ j, dlv (p + i) j = dl l[i] j ∧ dl l[i] j ≤ 1 ∧ -dl l[i] j ≤ 1
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | e :: l, p, h, i, hi => by
    simp only [dlOKl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    cases i with
    | zero => exact ⟨h1, h2⟩
    | succ i =>
      have h4 := dlOKl_spec l (p + 1) h3 i (by simpa using hi)
      rw [show p + (i + 1) = p + 1 + i by omega]
      exact h4

theorem E_len : E.length = 96 := by
  decide +kernel

/-- The edge at position p of E, read from the tables. -/
theorem edge_of (p : ℕ) (hp : p < 96) : ∃ e ∈ E, e.1.val = srcv p ∧ e.2.1.val = tgtv p ∧
    e.2.2.1 = dxv p ∧ e.2.2.2 = dyv p ∧ ∀ j, dlv p j = dl e j := by
  have hp' : p < E.length := E_len ▸ hp
  obtain ⟨⟨h1, h2, h3, h4, -⟩, h5⟩ := dlOKl_spec E 0 tables_ok.2 p hp'
  simp only [Nat.zero_add] at h1 h2 h3 h4 h5
  exact ⟨E[p], List.getElem_mem hp', h1.symm, h2.symm, h3.symm, h4.symm, fun j => (h5 j).1⟩

theorem E_step : ∀ e ∈ E, ∀ j : Fin 14, dl e j ≤ 1 ∧ -dl e j ≤ 1 := by
  intro e he j
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact ((dlOKl_spec E 0 tables_ok.2 i hi).2 j).2

theorem E_move : ∀ e ∈ E, e.2.2.1 ≠ 0 ∨ e.2.2.2 ≠ 0 ∨ e.1 ≠ e.2.1 := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact (dlOKl_spec E 0 tables_ok.2 i hi).1.2.2.2.2

theorem adj_of_mem (e : Fin 26 × Fin 26 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
    G.Adj (x, y, e.1) (x + e.2.2.1, y + e.2.2.2, e.2.1) := by
  rw [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ⟨e, he, rfl, rfl, rfl, rfl⟩⟩
  intro h
  simp only [Prod.mk.injEq] at h
  rcases E_move e he with h' | h' | h' <;> omega

theorem lip (u w : V) (h : G.Adj u w) : F w ≤ F u + 1 := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := u
    obtain ⟨x', y', s'⟩ := w
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).1
    have hu := le_F (x, y, e.1) j
    rw [shift x y e j]
    omega
  · obtain ⟨e, he, h1, h2, h3, h4⟩ := h
    obtain ⟨x, y, s⟩ := w
    obtain ⟨x', y', s'⟩ := u
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    apply F_le_all
    intro j
    have hs := (E_step e he j).2
    have hu := le_F (x + e.2.2.1, y + e.2.2.2, e.2.1) j
    rw [shift x y e j] at hu
    omega

theorem step_down (v w : V) (hadj : G.Adj v w) (h : ∀ j, pot w j ≤ F v - 1) : F w + 1 = F v := by
  have hw := F_le_all w (F v - 1) h
  have hl := lip w v hadj.symm
  omega

/-- Slot facts m * c ≤ m * slack for three slots and the bound R0c s + 1 ≤ pot t, with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas_slot (x y : ℤ) (s : Fin 26) (t : Fin 14) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
    (hl0 : 0 ≤ l0)
    (ha : m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t = 0)
    (hb : m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t = 0)
    (hc : 0 < m1 * (c1 - dC s t k1) + m2 * (c2 - dC s t k2) + m3 * (c3 - dC s t k3) + l0 * (R0c s + 1 - Cc s t))
    (h1 : m1 * c1 ≤ m1 * (pot (x, y, s) t - pot (x, y, s) (nb t k1)))
    (h2 : m2 * c2 ≤ m2 * (pot (x, y, s) t - pot (x, y, s) (nb t k2)))
    (h3 : m3 * c3 ≤ m3 * (pot (x, y, s) t - pot (x, y, s) (nb t k3)))
    (hF : R0c s < pot (x, y, s) t) : False := by
  have e0 := mul_le_mul_of_nonneg_left (show R0c s + 1 ≤ pot (x, y, s) t by omega) hl0
  have ha' : (m1 * dA t k1 + m2 * dA t k2 + m3 * dA t k3 + l0 * Ac t) * x = 0 := by rw [ha, zero_mul]
  have hb' : (m1 * dB t k1 + m2 * dB t k2 + m3 * dB t k3 + l0 * Bc t) * y = 0 := by rw [hb, zero_mul]
  simp only [pot, dA, dB, dC] at h1 h2 h3 e0 ha' hb' hc
  linarith

theorem dvd_contra (x y : ℤ) (a b c g : ℤ) (ha : g ∣ a) (hb : g ∣ b) (hc : ¬ g ∣ c) (e : a * x + b * y = c) :
    False :=
  hc (e ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))

/-- Beyond F = R0c s every vertex of class s has a neighbor where F is one less. -/
theorem far_step (s : Fin 26) (t : Fin 14) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) (hrep : repB s t = true) : ∃ w, G.Adj (x, y, s) w ∧ F w + 1 = F (x, y, s) := by
  have p : ∀ k, 0 ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    have := le_F (x, y, s) (nb t k)
    omega
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → ℕ, ∀ k, c k = (scl (pot (x, y, s) t - pot (x, y, s) (nb t k))).val :=
    ⟨_, fun _ => rfl⟩
  have c3 : ∀ k, c k < 3 := fun k => by
    rw [hc k]
    exact (scl _).isLt
  have q : ∀ k, (c k : ℤ) ≤ pot (x, y, s) t - pot (x, y, s) (nb t k) := fun k => by
    rw [hc k]
    exact scl_le _ (p k)
  have e : ∀ k, c k ≤ 1 → pot (x, y, s) t - pot (x, y, s) (nb t k) = c k := fun k hk => by
    rw [hc k] at hk ⊢
    exact scl_eq _ (p k) hk
  have hs : ∀ (m : ℤ) k, (m < 0 → c k ≤ 1) →
      m * (c k : ℤ) ≤ m * (pot (x, y, s) t - pot (x, y, s) (nb t k)) := fun m k hk => by
    by_cases hm : m < 0
    · exact le_of_eq (by rw [e k (hk hm)])
    · exact mul_le_mul_of_nonneg_left (q k) (by omega)
  have hcv : ∀ k, cv (c 0) (c 1) (c 2) (c 3) k = c k := by
    intro k
    fin_cases k <;> rfl
  have hpad : padOK t (c 0) (c 1) (c 2) (c 3) = true := by
    have hk : ∀ k, real t k = true ∨ c k = 0 := fun k => by
      by_cases hr : real t k = true
      · exact Or.inl hr
      right
      simp only [real, decide_eq_true_eq, not_not] at hr
      rw [hc k, hr, sub_self]
      rfl
    simp only [padOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hk 0, hk 1⟩, hk 2⟩, hk 3⟩
  have hadm : adm t (c 0) (c 1) (c 2) (c 3) = true := by
    unfold adm
    rw [hpad, Bool.true_and]
    cases hsp : facetB t
    · rfl
    cases hl : closeL t (c 0) (c 1)
    · rfl
    cases hr : closeR t (c 2) (c 3)
    · rfl
    exfalso
    simp only [closeL, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    simp only [closeR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hl with ⟨hl, hl1⟩ | ⟨hl, hl1⟩ <;> rcases hr with ⟨hr, hr1⟩ | ⟨hr, hr1⟩
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 2 0 hrep hsp (Or.inl ⟨rfl, rfl, rfl⟩) hl hr
      exact side s t 0 2 0 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 0 3 1 hrep hsp (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) hl hr
      exact side s t 0 3 1 hxy hc0 x y (by have := e 0 hl1; omega) (by have := e 3 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 2 2 hrep hsp (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 2 2 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 2 hr1; omega) h hF
    · obtain ⟨hxy, hc0⟩ := side_ok s t 1 3 3 hrep hsp (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))) hl hr
      exact side s t 1 3 3 hxy hc0 x y (by have := e 1 hl1; omega) (by have := e 3 hr1; omega) h hF
  have hv := rule_ok s t (c 0) (c 1) (c 2) (c 3) hrep (c3 0) (c3 1) (c3 2) (c3 3) hadm
  unfold ruleOK at hv
  split_ifs at hv with k0 k1 k2
  · -- an edge that descends
    simp only [ok0, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq, Nat.add_eq, and_assoc] at hv
    obtain ⟨hlen, hsrc, hdiN, hd0, hd1, hd2, hd3⟩ := hv
    have hdi : dlv (re s t (c 0) (c 1) (c 2) (c 3)) t ≤ -1 := by
      unfold dlv
      omega
    have hd' : ∀ k, dlvN (re s t (c 0) (c 1) (c 2) (c 3)) (nb t k) + 1 ≤ c k + 8 := by
      intro k
      fin_cases k
      exacts [hd0, hd1, hd2, hd3]
    have hdk : ∀ k, dlv (re s t (c 0) (c 1) (c 2) (c 3)) (nb t k) ≤ (c k : ℤ) - 1 := fun k => by
      have := hd' k
      unfold dlv
      omega
    obtain ⟨e, hmem, hs1, -, -, -, hdl⟩ := edge_of _ hlen
    rw [hdl] at hdi
    simp only [hdl] at hdk
    have hs' : e.1 = s := Fin.ext (hs1.trans hsrc)
    have ha := adj_of_mem e hmem x y
    rw [hs'] at ha
    refine ⟨_, ha, step_down _ _ ha (fun j => ?_)⟩
    have hsh := shift x y e j
    rw [hs'] at hsh
    rw [hsh]
    have hst := (E_step e hmem j).1
    have hj := le_F (x, y, s) j
    by_cases hjt : j = t
    · subst hjt
      omega
    by_cases hjn : ∃ k, j = nb t k
    · obtain ⟨k, rfl⟩ := hjn
      have := hdk k
      have := q k
      omega
    push Not at hjn
    have hf := far_ok s t j hrep hjt hjn
    have := far s t j hf.1 hf.2 x y h hF
    omega
  · -- a Farkas certificate over the slot facts and the bound
    simp only [ok1, decide_eq_true_eq, hcv] at hv
    obtain ⟨hl0, hn1, hn2, hn3, ha, hb, hcc⟩ := hv
    exact (farkas_slot x y s t _ _ _ _ _ _ _ _ _ _ hl0 ha hb hcc (hs _ _ hn1) (hs _ _ hn2) (hs _ _ hn3)
      (h ▸ hF)).elim
  · -- a line without lattice points
    simp only [ok2, decide_eq_true_eq, hcv] at hv
    obtain ⟨hc1, ha, hb, hcc⟩ := hv
    have e1 := e _ hc1
    simp only [pot] at e1
    exact (dvd_contra x y _ _ _ _ ha hb hcc (by simp only [dA, dB, dC]; linear_combination e1)).elim

def rep_all_dec : PLift ((∀ s t, repB s t = true) ∧ ∀ s, repC s = true) := ⟨by
  decide +kernel⟩

theorem rep_all : (∀ s t, repB s t = true) ∧ ∀ s, repC s = true := rep_all_dec.down

theorem far_desc (v : V) (hF : R0c v.2.2 < F v) : ∃ w, G.Adj v w ∧ F w + 1 = F v := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨t, ht⟩ := exists_F (x, y, s)
  exact far_step s t x y ht hF (rep_all.1 s t)

/-- Three bounds pot a_k ≤ t and one linear fact px x + py y + q ≤ 0 at (x, y, s), with
multipliers whose x and y parts cancel and whose constants add up to a positive number, cannot
hold together. -/
theorem farkas_ub (x y : ℤ) (s : Fin 26) (a1 a2 a3 : Fin 14) (t l1 l2 l3 px py q lq : ℤ)
    (hc : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ lq ∧
      l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px = 0 ∧
      l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py = 0 ∧
      0 < l1 * (Cc s a1 - t) + l2 * (Cc s a2 - t) + l3 * (Cc s a3 - t) + lq * q)
    (h1 : pot (x, y, s) a1 ≤ t) (h2 : pot (x, y, s) a2 ≤ t) (h3 : pot (x, y, s) a3 ≤ t)
    (h4 : px * x + py * y + q ≤ 0) : False := by
  obtain ⟨hl1, hl2, hl3, hlq, hx, hy, hk⟩ := hc
  have e1 := mul_le_mul_of_nonneg_left h1 hl1
  have e2 := mul_le_mul_of_nonneg_left h2 hl2
  have e3 := mul_le_mul_of_nonneg_left h3 hl3
  have e4 := mul_le_mul_of_nonneg_left h4 hlq
  have hx' : (l1 * Ac a1 + l2 * Ac a2 + l3 * Ac a3 + lq * px) * x = 0 := by rw [hx, zero_mul]
  have hy' : (l1 * Bc a1 + l2 * Bc a2 + l3 * Bc a3 + lq * py) * y = 0 := by rw [hy, zero_mul]
  simp only [pot] at e1 e2 e3
  nlinarith [e1, e2, e3, e4, hx', hy', hk]

/-- The near box of class s: the cells |x| ≤ BXn s, |y| ≤ BYn s hold its vertices with F ≤ R0c s. -/
def BXn (s : Fin 26) : ℕ := tgetN 134935112676442027215140 3 s.val

def BYn (s : Fin 26) : ℕ := tgetN 134935132947038413708132 3 s.val

theorem nb_c0 : ∀ s : Fin 26, 0 < 2 * (Cc s 1 - (R0c s)) + 3 * (Cc s 13 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 29 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 26, 0 < 2 * (Cc s 3 - (6)) + 7 * (Cc s 13 - (6)) + 0 * (Cc s 0 - (6)) + 45 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 26, 0 < 2 * (Cc s 6 - (R0c s)) + 2 * (Cc s 7 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 24 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 26, 0 < 7 * (Cc s 6 - (6)) + 2 * (Cc s 11 - (6)) + 0 * (Cc s 0 - (6)) + 39 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 26, 0 < 2 * (Cc s 4 - (R0c s)) + 2 * (Cc s 5 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 24 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 26, 0 < 5 * (Cc s 4 - (6)) + 2 * (Cc s 6 - (6)) + 0 * (Cc s 0 - (6)) + 39 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 26, 0 < 2 * (Cc s 11 - (R0c s)) + 2 * (Cc s 12 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 24 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 26, 0 < 5 * (Cc s 11 - (6)) + 2 * (Cc s 13 - (6)) + 0 * (Cc s 0 - (6)) + 39 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 26, 0 < 5 * (Cc s 6 - (-1)) + 5 * (Cc s 13 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 26) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 1 13 0 (R0c s) 2 3 0 (1) (0) ((BXn s : ℤ) + 1) 29 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 7 0 (R0c s) 2 2 0 (-1) (0) ((BXn s : ℤ) + 1) 24 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 5 0 (R0c s) 2 2 0 (0) (1) ((BYn s : ℤ) + 1) 24 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 11 12 0 (R0c s) 2 2 0 (0) (-1) ((BYn s : ℤ) + 1) 24 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 6 lies in the cells |x| ≤ 1, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 26) (hF : F (x, y, s) ≤ 6) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 3 13 0 (6) 2 7 0 (1) (0) (2) 45 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 11 0 (6) 7 2 0 (-1) (0) (2) 39 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 6 0 (6) 5 2 0 (0) (1) (2) 39 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 11 13 0 (6) 5 2 0 (0) (-1) (2) 39 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 6 13 0 (-1) 5 5 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 1), 0),
    ((0, (-1), 2), 1),
    ((0, 0, 0), 1),
    ((0, 0, 9), 1),
    ((0, (-1), 12), 2),
    ((0, 0, 10), 2),
    ((0, 0, 11), 3),
    ((0, 0, 21), 4)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide (0 ≤ x ∧ x ≤ 0 ∧ (-1) ≤ y ∧ y ≤ 0)

/-- The distance formula: the value listed in O, and the largest potential off O. -/
def fv (v : V) : ℤ :=
  if obox v.1 v.2.1 then ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v) else F v

theorem fv_out (x y : ℤ) (s : Fin 26) (h : ¬ obox x y = true) : fv (x, y, s) = F (x, y, s) := by
  unfold fv
  rw [if_neg h]

theorem fv_of (v : V) (h : ∀ o ∈ O, o.1 ≠ v) : fv v = F v := by
  have hn : O.find? (fun o => decide (o.1 = v)) = none := by
    rw [List.find?_eq_none]
    intro o ho
    simpa using h o ho
  unfold fv
  split_ifs
  · simp [hn]
  · rfl

/-- The vertex o of O has F and fv below 6 and fv nonnegative, and fv changes by at most one
along the edges at o. -/
def OokB (o : V × ℤ) : Bool :=
  decide (F o.1 < 6 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 6) && E.all fun e =>
    (!decide (e.1 = o.1.2.2) || decide (fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1)) &&
    (!decide (e.2.1 = o.1.2.2) || decide (fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1))

/-- The check of entry k of O, one definition per entry. -/
def Ook (k : ℕ) : Bool := OokB (O.getD k ((0, 0, 0), 0))

def Ook0_dec : PLift (Ook 0 = true) := ⟨by
  decide +kernel⟩

def Ook1_dec : PLift (Ook 1 = true) := ⟨by
  decide +kernel⟩

def Ook2_dec : PLift (Ook 2 = true) := ⟨by
  decide +kernel⟩

def Ook3_dec : PLift (Ook 3 = true) := ⟨by
  decide +kernel⟩

def Ook4_dec : PLift (Ook 4 = true) := ⟨by
  decide +kernel⟩

def Ook5_dec : PLift (Ook 5 = true) := ⟨by
  decide +kernel⟩

def Ook6_dec : PLift (Ook 6 = true) := ⟨by
  decide +kernel⟩

def Ook7_dec : PLift (Ook 7 = true) := ⟨by
  decide +kernel⟩

theorem Ook_all (k : Fin 8) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down, Ook1_dec.down, Ook2_dec.down, Ook3_dec.down, Ook4_dec.down, Ook5_dec.down, Ook6_dec.down, Ook7_dec.down]

theorem O_len : O.length = 8 := by
  decide +kernel

/-- The vertices of O have F and fv below 6 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
theorem O_ok : ∀ o ∈ O, F o.1 < 6 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 6 ∧ ∀ e ∈ E,
    (e.1 = o.1.2.2 → fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 + e.2.2.1, o.1.2.1 + e.2.2.2, e.2.1) + 1) ∧
    (e.2.1 = o.1.2.2 → fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) ≤ fv o.1 + 1 ∧
      fv o.1 ≤ fv (o.1.1 - e.2.2.1, o.1.2.1 - e.2.2.2, e.1) + 1) := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  have h := Ook_all ⟨i, O_len ▸ hi⟩
  change Ook i = true at h
  unfold Ook OokB at h
  rw [List.getD_eq_getElem _ _ hi] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    List.all_eq_true] at h
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun e he => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · exact (h4 e he).1.resolve_left (not_not.2 hc)
  · exact (h4 e he).2.resolve_left (not_not.2 hc)

theorem adj_cases (u w : V) (h : G.Adj u w) : ∃ e ∈ E,
    (e.1 = u.2.2 ∧ w = (u.1 + e.2.2.1, u.2.1 + e.2.2.2, e.2.1)) ∨
    (e.2.1 = u.2.2 ∧ w = (u.1 - e.2.2.1, u.2.1 - e.2.2.2, e.1)) := by
  rw [G, SimpleGraph.fromRel_adj] at h
  obtain ⟨x, y, s⟩ := u
  obtain ⟨x', y', s'⟩ := w
  obtain ⟨-, ⟨e, he, h1, h2, h3, h4⟩ | ⟨e, he, h1, h2, h3, h4⟩⟩ := h
  · simp only at h1 h2 h3 h4
    exact ⟨e, he, Or.inl ⟨h1.symm, by rw [h2, h3, h4]⟩⟩
  · simp only at h1 h2 h3 h4
    refine ⟨e, he, Or.inr ⟨h2.symm, ?_⟩⟩
    rw [h1, h3, h4]
    simp

theorem lip_fv (u w : V) (h : G.Adj u w) : fv w ≤ fv u + 1 := by
  by_cases hu : ∃ o ∈ O, o.1 = u
  · obtain ⟨o, ho, rfl⟩ := hu
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := adj_cases o.1 w h
    · exact ((hO e he).1 h1).1
    · exact ((hO e he).2 h1).1
  by_cases hw : ∃ o ∈ O, o.1 = w
  · obtain ⟨o, ho, rfl⟩ := hw
    obtain ⟨-, -, -, hO⟩ := O_ok o ho
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := adj_cases o.1 u h.symm
    · rw [h2]
      exact ((hO e he).1 h1).2
    · rw [h2]
      exact ((hO e he).2 h1).2
  push Not at hu hw
  rw [fv_of u hu, fv_of w hw]
  exact lip u w h

theorem fv_nonneg (v : V) : 0 ≤ fv v := by
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    exact (O_ok o ho).2.1
  push Not at hv
  rw [fv_of v hv]
  exact F_nonneg v

def R0c_ge_dec : PLift (∀ s, 6 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 6 ≤ R0c s := R0c_ge_dec.down

/-- The near check computes the potentials as differences of natural numbers: at the cell (a, b) of
the near box of class s, pot = potP - potQ. -/
def apN (i : Fin 14) : ℕ := tgetN 23621599232 3 i.val

def amN (i : Fin 14) : ℕ := tgetN 2886218034175 3 i.val

def bpN (i : Fin 14) : ℕ := tgetN 1511480360960 3 i.val

def bmN (i : Fin 14) : ℕ := tgetN 720730 3 i.val

def kpN (s : Fin 26) (i : Fin 14) : ℕ := tgetN 439876292709763084338224710376506440594982114639240978479120612406830535762625534410450467300997345387100669161963450413951564291841482133748863910396738550905553864575135357929731592272448769109163703599712032189564690756464979655022530956826944071002923096415715189215863709457406794406266631672690436957432722131961012753083620902586767561524896421361572039648167313347815051709763581361387100691679937729018626653599110666703423524466179771232879311499424953240710350243487328686066720855141140753758144370028927492829546626109612584786400190745066521157139584760861687367459056494114891697542270383127826670024436898837729214811981486972293853712161445 6 (Nat.add (Nat.mul s.val 14) i.val)

def kmN (s : Fin 26) (i : Fin 14) : ℕ := tgetN 5085421623992708441209779694700095420444823813203091510552086618234859891402035875358322460873710398721298335533706163719606827137641177523696353249714502650036645692370014034104362078495345587958788231679628153798575929155470462702543881226301590638934706868428062895927477103477119942372157990401445221932839986832997540188134237795673658002748542914269120058103726038526025954918691588391920484376118661723729998361523643379877860440769982055623518377851648543092258335573471265643982243959132019571150506707755806931264261866012164503185695164487657949135164353664458414057559516776027541682870464815095309090986624547592271981348570031429183881609216 6 (Nat.add (Nat.mul s.val 14) i.val)

def pqOK : Bool :=
  (List.finRange 14).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 26).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 26) (a b : ℕ) (i : Fin 14) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 26) (a b : ℕ) (i : Fin 14) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 26) (a b : ℕ) (i : Fin 14) :
    (potP s a b i : ℤ) - potQ s a b i = pot ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) i := by
  have h := pq_ok
  unfold pqOK at h
  simp only [List.all_eq_true, List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, forall_const] at h
  obtain ⟨⟨hA, hB⟩, hK⟩ := h i
  have hK' := hK s
  simp only [potP, potQ, pot, Nat.add_eq, Nat.mul_eq]
  push_cast
  linear_combination (a : ℤ) * hA + (b : ℤ) * hB + hK'

/-- The larger of the differences p.1 - p.2 and q.1 - q.2, as a pair. -/
def pmax (p q : ℕ × ℕ) : ℕ × ℕ := cond (Nat.ble (Nat.add p.1 q.2) (Nat.add q.1 p.2)) q p

theorem pmax_val (p q : ℕ × ℕ) :
    ((pmax p q).1 : ℤ) - (pmax p q).2 = max ((p.1 : ℤ) - p.2) ((q.1 : ℤ) - q.2) := by
  unfold pmax
  cases h : Nat.ble (Nat.add p.1 q.2) (Nat.add q.1 p.2)
  · have h' : ¬ Nat.add p.1 q.2 ≤ Nat.add q.1 p.2 := fun hc =>
      absurd (Nat.ble_eq_true_of_le hc) (by rw [h]; decide)
    simp only [cond_false, Nat.add_eq] at h' ⊢
    omega
  · have h' := Nat.le_of_ble_eq_true h
    simp only [cond_true, Nat.add_eq] at h' ⊢
    omega

/-- F at the cell (a, b) of the near box of class s, and at the end of the edge at position p from
there, as pairs. -/
def FP (s : Fin 26) (a b : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)) (potP s a b 10, potQ s a b 10)) (potP s a b 11, potQ s a b 11)) (potP s a b 12, potQ s a b 12)) (potP s a b 13, potQ s a b 13)

def FPn (s : Fin 26) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)) (Nat.add (potP s a b 10) (dlvN p 10), Nat.add (potQ s a b 10) 8)) (Nat.add (potP s a b 11) (dlvN p 11), Nat.add (potQ s a b 11) 8)) (Nat.add (potP s a b 12) (dlvN p 12), Nat.add (potQ s a b 12) 8)) (Nat.add (potP s a b 13) (dlvN p 13), Nat.add (potQ s a b 13) 8)

theorem FP_val (s : Fin 26) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 26) (a b p : ℕ) (hp : p < 96) (hs : srcv p = s.val) :
    ((FPn s a b p).1 : ℤ) - (FPn s a b p).2 = F ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5⟩ := edge_of p hp
  have hs' : e.1 = s := Fin.ext (h1.trans hs)
  have ht' : e.2.1 = tgtF p := Fin.ext (by
    show e.2.1.val = tgtv p % 26
    rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
  have key : ∀ i, ((Nat.add (potP s a b i) (dlvN p i) : ℕ) : ℤ) - (Nat.add (potQ s a b i) 8 : ℕ) =
      pot ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) i := by
    intro i
    have hsh := shift ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) e i
    rw [hs', ht', h3, h4] at hsh
    rw [hsh, ← potPQ_val, ← h5 i]
    simp only [dlv, Nat.add_eq]
    push_cast
    ring
  simp only [FPn, F, pmax_val, key]

/-- fv at the cell (a, b) of the near box of class s, and at the end of the edge at position p from
there: by the pairs off the cells of O. -/
def fvN (s : Fin 26) (a b : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) then fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)
  else Int.subNatNat (FP s a b).1 (FP s a b).2

def fvNn (s : Fin 26) (a b p : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s + dxv p) ((b : ℤ) - BYn s + dyv p) then
    fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p)
  else Int.subNatNat (FPn s a b p).1 (FPn s a b p).2

theorem fvN_eq (s : Fin 26) (a b : ℕ) : fvN s a b = fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  unfold fvN
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FP_val, Int.subNatNat_eq_coe]

theorem fvNn_eq (s : Fin 26) (a b p : ℕ) (hp : p < 96) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 14280508845043130451522318817885076296926210890423910218128253021785358042200396420883812064332302500792991606761404984349703161784067752256958686099367354433536
  | 1 => 332104698520713748794632730041715692337990104440077269040490778027136643183504515788704043988806273816152506231210564122038679551653405301974665511921896128512
  | 2 => 3448772365667509902355499471692417422053511625596989890529072043048511688241110077045205871049331327359354537124627344780374374963294970414604257363931229792676712274933125233013297465119473664
  | 3 => 49010592572113425885761143968307579969746336216385361840056831321513089399328505771632095259838387751932015501881797718400631191822800270228728792044618612326125961794038514115181837478264832
  | 4 => 8621930914168774755888748679231043555133779063992474714414154381698107697993050595250623350942970531671660515687111449046122829203544278443465133121794449067392475149151253207439739079358414848
  | 5 => 1397903064871452883968182743453626013199800994094691409380540843440162419176600775818386861494665446209086932822413180211736807237661066216191024272763638905671319101510366004504305486538360225792
  | 6 => 264049605955730018281039197887292535959469431652791881349098088637953455463450287515557854901033126597466326803100846434909925307260742926336
  | 7 => 2157984172433660689062794858923846240393084205490458165692841314439158044958417316424442248946991864857609113090496127641835609252817797120
  | 8 => 4330697354209311179120031584841987591554204740047920562910375653235367140596809095790460216678995021263979896799872470220800
  | 9 => 393882732840322555350770384592411931692245897688858895514019180769705006955610492821344262021651879075619987584879618228832017053313734715329029315748581627358937064626301186894354757824951437717015496379624507701793462314749903974933987328
  | 10 => 3459358073698654914699654586330754222403240621048109855642196340316463069980309699639457670934277273690085610211089550383099166565021704786767441417700000489364678696009470183166959283865794563184934720778344455562333791062517601571700736
  | 11 => 422490275713157229834742509119180296569216903091723476901699904415578532685318678184615454560117814375613007873403444708931936172846528581957325062056777077633193117067967760893644483309928411338233166219600478668324864
  | 12 => 3561285589832999961114004644824229785054689400108907068967525287466179249510402265639681476480629710524462488854016913036737413591523159055216548399841368710981765216250628555533842988979134744595727316652627664568320
  | 13 => 552011734631300260469280794325830926251090339585297586522535179292631527880322177264678984584787320840881394635206147370595358811370572218368
  | 14 => 68968247194007791113840851717168386045796146124228233542223507469612366509825520476311996982190085666784326045506918678528
  | 15 => 660126144299650173126545553744497527429728047543121435792002931675603529782806668421529248017282972058463032796870003968081076966318760001536
  | 16 => 720136544418878378632935412191179206014724201750179456084828466605756256659073628901742853434667338769517479309020917208224056390273042743296
  | 17 => 81981311368453959809747730546889804617118710657086222200189643452938740424685579874994607767360750096376621887569044439040
  | 18 => 88487764651664589354689221748566342130362773306577647855184546214687817602271924808048491758141410821755449200851642482688
  | 19 => 6750151232533313185231900614152010086795581991206105967008378926282281456050723858442723356131081743858936256812678814914372619158824157184
  | 20 => 50218517452082321879074199473010607533006827536574406036821939306482929199209179734109233750175936153820548371628251637420583793505008647630086047185821411397872054927000967081624285364520601669507303614852299227136
  | 21 => 844980551426314459669485018238339925496857320142102744550705568477957750387287034214027976336344412819844882786178313731106354998422372966492594111249258038638499674494529031054217266782089900060107426538124534750380032
  | 22 => 960183028343470232319781503797656441052569731145225000866777103014022189950483821025815189798706257195089445328766903488471729266198948347904
  | 23 => 996190363215833895864977286064483900026406124896717144636045199639129109743621296288408945991177969033640891720831653016313408591254515613696
  | 24 => 1044105769472855790089933832050286893430670299328185261221770036104551683072339480464485074424449888840972361495500882963184231428347744223232
  | 25 => 47302839953705181784895653416606663968625402338348158855623346821502749987549495376014297006080
  | _ => 0

def nearE (s : Fin 26) (a b : ℕ) : ℕ := tgetN (nearT s.val) 7 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 26) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 1) ||
      (Nat.blt (nearE s a b) 96 && Nat.beq (srcv (nearE s a b)) s.val &&
        decide (fvNn s a b (nearE s a b) + 1 = fvN s a b))

def nearOK0_dec : PLift (nearOK 0 = true) := ⟨by
  decide +kernel⟩

def nearOK1_dec : PLift (nearOK 1 = true) := ⟨by
  decide +kernel⟩

def nearOK2_dec : PLift (nearOK 2 = true) := ⟨by
  decide +kernel⟩

def nearOK3_dec : PLift (nearOK 3 = true) := ⟨by
  decide +kernel⟩

def nearOK4_dec : PLift (nearOK 4 = true) := ⟨by
  decide +kernel⟩

def nearOK5_dec : PLift (nearOK 5 = true) := ⟨by
  decide +kernel⟩

def nearOK6_dec : PLift (nearOK 6 = true) := ⟨by
  decide +kernel⟩

def nearOK7_dec : PLift (nearOK 7 = true) := ⟨by
  decide +kernel⟩

def nearOK8_dec : PLift (nearOK 8 = true) := ⟨by
  decide +kernel⟩

def nearOK9_dec : PLift (nearOK 9 = true) := ⟨by
  decide +kernel⟩

def nearOK10_dec : PLift (nearOK 10 = true) := ⟨by
  decide +kernel⟩

def nearOK11_dec : PLift (nearOK 11 = true) := ⟨by
  decide +kernel⟩

def nearOK12_dec : PLift (nearOK 12 = true) := ⟨by
  decide +kernel⟩

def nearOK13_dec : PLift (nearOK 13 = true) := ⟨by
  decide +kernel⟩

def nearOK14_dec : PLift (nearOK 14 = true) := ⟨by
  decide +kernel⟩

def nearOK15_dec : PLift (nearOK 15 = true) := ⟨by
  decide +kernel⟩

def nearOK16_dec : PLift (nearOK 16 = true) := ⟨by
  decide +kernel⟩

def nearOK17_dec : PLift (nearOK 17 = true) := ⟨by
  decide +kernel⟩

def nearOK18_dec : PLift (nearOK 18 = true) := ⟨by
  decide +kernel⟩

def nearOK19_dec : PLift (nearOK 19 = true) := ⟨by
  decide +kernel⟩

def nearOK20_dec : PLift (nearOK 20 = true) := ⟨by
  decide +kernel⟩

def nearOK21_dec : PLift (nearOK 21 = true) := ⟨by
  decide +kernel⟩

def nearOK22_dec : PLift (nearOK 22 = true) := ⟨by
  decide +kernel⟩

def nearOK23_dec : PLift (nearOK 23 = true) := ⟨by
  decide +kernel⟩

def nearOK24_dec : PLift (nearOK 24 = true) := ⟨by
  decide +kernel⟩

def nearOK25_dec : PLift (nearOK 25 = true) := ⟨by
  decide +kernel⟩

theorem nearOK_all (k : Fin 26) : nearOK k = true := by
  fin_cases k
  exacts [nearOK0_dec.down, nearOK1_dec.down, nearOK2_dec.down, nearOK3_dec.down, nearOK4_dec.down, nearOK5_dec.down, nearOK6_dec.down, nearOK7_dec.down, nearOK8_dec.down, nearOK9_dec.down, nearOK10_dec.down, nearOK11_dec.down, nearOK12_dec.down, nearOK13_dec.down, nearOK14_dec.down, nearOK15_dec.down, nearOK16_dec.down, nearOK17_dec.down, nearOK18_dec.down, nearOK19_dec.down, nearOK20_dec.down, nearOK21_dec.down, nearOK22_dec.down, nearOK23_dec.down, nearOK24_dec.down, nearOK25_dec.down]

/-- Every vertex of a checked class s with F at most R0c s, other than v0, has a neighbor where fv is
one less. -/
theorem near_desc_rep (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) (hrep : repC v.2.2 = true) :
    ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  obtain ⟨x, y, s⟩ := v
  change F (x, y, s) ≤ R0c s at hF
  change repC s = true at hrep
  obtain ⟨hx1, hx2, hy1, hy2⟩ := near_box x y s hF
  have h1 := nearOK_all s
  unfold nearOK at h1
  rw [hrep] at h1
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range] at h1
  have h' := h1 (x + BXn s).toNat (by omega) (y + BYn s).toNat (by omega)
  have ex : (((x + BXn s).toNat : ℕ) : ℤ) - BXn s = x := by omega
  have ey : (((y + BYn s).toNat : ℕ) : ℤ) - BYn s = y := by omega
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.beq_eq, Nat.add_eq] at h'
  rcases h' with (h2 | ⟨⟨h2, h3⟩, h4⟩) | ⟨⟨hlt, hs⟩, hfe⟩
  · have hv' := FP_val s (x + BXn s).toNat (y + BYn s).toNat
    rw [ex, ey] at hv'
    have hr : R0c s = (R0N s : ℤ) := rfl
    omega
  · exfalso
    apply hv
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    have hs0 : s = 1 := Fin.ext h4
    rw [hx0, hy0, hs0]
    rfl
  · rw [fvNn_eq _ _ _ _ hlt hs, fvN_eq, ex, ey] at hfe
    obtain ⟨e, hmem, h1, h2, h3, h4, -⟩ := edge_of _ hlt
    have ha := adj_of_mem e hmem x y
    have hs' : e.1 = s := Fin.ext (h1.trans hs)
    have ht' : e.2.1 = tgtF (nearE s (x + BXn s).toNat (y + BYn s).toNat) := Fin.ext (by
      show e.2.1.val = tgtv (nearE s (x + BXn s).toNat (y + BYn s).toNat) % 26
      rw [← h2, Nat.mod_eq_of_lt e.2.1.isLt])
    rw [hs', ht', h3, h4] at ha
    exact ⟨_, ha, hfe⟩

theorem near_desc (v : V) (hF : F v ≤ R0c v.2.2) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v :=
  near_desc_rep v hF hv (rep_all.2 v.2.2)

theorem desc (v : V) (hv : v ≠ v0) : ∃ w, G.Adj v w ∧ fv w + 1 = fv v := by
  by_cases hF : F v ≤ R0c v.2.2
  · exact near_desc v hF hv
  have hge := R0c_ge v.2.2
  have hvO : ∀ o ∈ O, o.1 ≠ v := fun o ho he => by
    have := (O_ok o ho).1
    rw [he] at this
    omega
  obtain ⟨w, hw, he⟩ := far_desc v (by omega)
  have hwO : ∀ o ∈ O, o.1 ≠ w := fun o ho hw' => by
    have := (O_ok o ho).1
    rw [hw'] at this
    omega
  exact ⟨w, hw, by rw [fv_of v hvO, fv_of w hwO]; exact he⟩

theorem dist_eq_of_potential {W : Type*} (H : SimpleGraph W) (w0 : W) (f : W → ℕ)
    (h0 : f w0 = 0) (hlip : ∀ u w, H.Adj u w → f w ≤ f u + 1)
    (hdesc : ∀ v, v ≠ w0 → ∃ w, H.Adj v w ∧ f w + 1 = f v) (v : W) :
    H.dist w0 v = f v := by
  have up : ∀ n, ∀ v, f v = n → ∃ p : H.Walk w0 v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hv0 : v = w0
      · subst hv0
        exact ⟨SimpleGraph.Walk.nil, rfl⟩
      · obtain ⟨w, -, hw⟩ := hdesc v hv0
        omega
    | succ n ih =>
      intro v hv
      have hv0 : v ≠ w0 := by
        rintro rfl
        omega
      obtain ⟨w, hvw, hw⟩ := hdesc v hv0
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.concat hvw.symm, by rw [SimpleGraph.Walk.length_concat, hp]⟩
  have low : ∀ (u : W) (p : H.Walk u v), f v ≤ f u + p.length := by
    intro u p
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      have := hlip _ _ h
      omega
  obtain ⟨p, hp⟩ := up (f v) v rfl
  apply le_antisymm
  · exact (H.dist_le p).trans hp.le
  · obtain ⟨q, hq⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (G := H) ⟨p⟩
    have := low w0 q
    omega

/-- The graph distance from v0 is fv: the value listed in O, and the largest potential off O. -/
theorem dist_eq (v : V) : G.dist v0 v = (fv v).toNat := by
  apply dist_eq_of_potential G v0 (fun v => (fv v).toNat)
  · show (fv v0).toNat = 0
    decide +kernel
  · intro u w h
    have := lip_fv u w h
    have := fv_nonneg w
    have := fv_nonneg u
    show (fv w).toNat ≤ (fv u).toNat + 1
    omega
  · intro v hv
    obtain ⟨w, hw, he⟩ := desc v hv
    refine ⟨w, hw, ?_⟩
    have := fv_nonneg w
    show (fv w).toNat + 1 = (fv v).toNat
    omega

/-- From n = 6 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 6 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
  unfold a
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [dist_eq v]
  by_cases hv : ∃ o ∈ O, o.1 = v
  · obtain ⟨o, ho, rfl⟩ := hv
    obtain ⟨h1, h2, h3, -⟩ := O_ok o ho
    omega
  push Not at hv
  rw [fv_of v hv]

/-- The cells |x| ≤ 1, |y| ≤ 1 of class s. -/
def boxS (s : Fin 26) : Finset V :=
  (Finset.range 3 ×ˢ Finset.range 3).map
    ⟨fun p => ((p.1 : ℤ) - 1, (p.2 : ℤ) - 1, s), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)⟩

theorem boxS_cls (s : Fin 26) (v : V) (h : v ∈ boxS s) : v.2.2 = s := by
  rw [boxS, Finset.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  rfl

theorem mem_boxS (v : V) (h : (fv v).toNat ≤ 6) : v ∈ boxS v.2.2 := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 6 := by
    by_cases hv : ∃ o ∈ O, o.1 = (x, y, s)
    · obtain ⟨o, ho, he⟩ := hv
      have := (O_ok o ho).1
      rw [he] at this
      omega
    push Not at hv
    rw [fv_of _ hv] at h
    have := F_nonneg (x, y, s)
    omega
  obtain ⟨h1, h2, h3, h4⟩ := small_box x y s hb
  rw [boxS, Finset.mem_map]
  refine ⟨((x + 1).toNat, (y + 1).toNat), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · show ((((x + 1).toNat : ℕ) : ℤ) - 1, (((y + 1).toNat : ℕ) : ℤ) - 1, s) = (x, y, s)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, rfl⟩

/-- Up to n = 6, a n counts the cells of the boxes where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 6) : a n = ∑ s : Fin 26, ((boxS s).filter fun v => (fv v).toNat = n).card := by
  have hd : ((Finset.univ : Finset (Fin 26)) : Set (Fin 26)).PairwiseDisjoint
      fun s => (boxS s).filter fun v => (fv v).toNat = n := by
    intro s _ t _ hst
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hv hv'
    exact hst ((boxS_cls s v (Finset.mem_filter.1 hv).1).symm.trans (boxS_cls t v (Finset.mem_filter.1 hv').1))
  rw [← Finset.card_biUnion hd]
  unfold a
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, dist_eq v]
  constructor
  · intro h
    exact ⟨v.2.2, Finset.mem_univ _, Finset.mem_filter.2 ⟨mem_boxS v (by omega), h⟩⟩
  · rintro ⟨s, -, hs⟩
    exact (Finset.mem_filter.1 hs).2

/-- The number of vertices of class s at distance n, for n < 6. -/
def smallT (s : Fin 26) (n : ℕ) : ℕ := tgetN 2119567800979150093172883424883844165033317487915193831852714287432801424483802361757620506628 2 (Nat.add (Nat.mul s.val 6) n)

/-- The kernel's count of the cells of the box of class s by fv. -/
def smallOK (s : Fin 26) : Bool :=
  (List.range 6).all fun n => decide (((boxS s).filter fun v => (fv v).toNat = n).card = smallT s n)

def smallOK0_dec : PLift (smallOK 0 = true) := ⟨by
  decide +kernel⟩

def smallOK1_dec : PLift (smallOK 1 = true) := ⟨by
  decide +kernel⟩

def smallOK2_dec : PLift (smallOK 2 = true) := ⟨by
  decide +kernel⟩

def smallOK3_dec : PLift (smallOK 3 = true) := ⟨by
  decide +kernel⟩

def smallOK4_dec : PLift (smallOK 4 = true) := ⟨by
  decide +kernel⟩

def smallOK5_dec : PLift (smallOK 5 = true) := ⟨by
  decide +kernel⟩

def smallOK6_dec : PLift (smallOK 6 = true) := ⟨by
  decide +kernel⟩

def smallOK7_dec : PLift (smallOK 7 = true) := ⟨by
  decide +kernel⟩

def smallOK8_dec : PLift (smallOK 8 = true) := ⟨by
  decide +kernel⟩

def smallOK9_dec : PLift (smallOK 9 = true) := ⟨by
  decide +kernel⟩

def smallOK10_dec : PLift (smallOK 10 = true) := ⟨by
  decide +kernel⟩

def smallOK11_dec : PLift (smallOK 11 = true) := ⟨by
  decide +kernel⟩

def smallOK12_dec : PLift (smallOK 12 = true) := ⟨by
  decide +kernel⟩

def smallOK13_dec : PLift (smallOK 13 = true) := ⟨by
  decide +kernel⟩

def smallOK14_dec : PLift (smallOK 14 = true) := ⟨by
  decide +kernel⟩

def smallOK15_dec : PLift (smallOK 15 = true) := ⟨by
  decide +kernel⟩

def smallOK16_dec : PLift (smallOK 16 = true) := ⟨by
  decide +kernel⟩

def smallOK17_dec : PLift (smallOK 17 = true) := ⟨by
  decide +kernel⟩

def smallOK18_dec : PLift (smallOK 18 = true) := ⟨by
  decide +kernel⟩

def smallOK19_dec : PLift (smallOK 19 = true) := ⟨by
  decide +kernel⟩

def smallOK20_dec : PLift (smallOK 20 = true) := ⟨by
  decide +kernel⟩

def smallOK21_dec : PLift (smallOK 21 = true) := ⟨by
  decide +kernel⟩

def smallOK22_dec : PLift (smallOK 22 = true) := ⟨by
  decide +kernel⟩

def smallOK23_dec : PLift (smallOK 23 = true) := ⟨by
  decide +kernel⟩

def smallOK24_dec : PLift (smallOK 24 = true) := ⟨by
  decide +kernel⟩

def smallOK25_dec : PLift (smallOK 25 = true) := ⟨by
  decide +kernel⟩

theorem smallOK_all (k : Fin 26) : smallOK k = true := by
  fin_cases k
  exacts [smallOK0_dec.down, smallOK1_dec.down, smallOK2_dec.down, smallOK3_dec.down, smallOK4_dec.down, smallOK5_dec.down, smallOK6_dec.down, smallOK7_dec.down, smallOK8_dec.down, smallOK9_dec.down, smallOK10_dec.down, smallOK11_dec.down, smallOK12_dec.down, smallOK13_dec.down, smallOK14_dec.down, smallOK15_dec.down, smallOK16_dec.down, smallOK17_dec.down, smallOK18_dec.down, smallOK19_dec.down, smallOK20_dec.down, smallOK21_dec.down, smallOK22_dec.down, smallOK23_dec.down, smallOK24_dec.down, smallOK25_dec.down]

/-- The coordination sequence below n = 6. -/
theorem small_vals : (List.range 6).map a = [1, 3, 8, 11, 12, 19] := by
  have hc : ∀ n ∈ List.range 6, a n = ∑ s : Fin 26, smallT s n := by
    intro n hn
    rw [List.mem_range] at hn
    rw [a_small n (by omega)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have h := smallOK_all s
    unfold smallOK at h
    rw [List.all_eq_true] at h
    exact of_decide_eq_true (h n (List.mem_range.2 hn))
  rw [List.map_congr_left hc]
  decide +kernel


/-! ## Counting the spheres

The sphere F = n splits into pieces: class s and the first facet i attaining the maximum. The
gradient of facet i is gc i times the primitive vector (Ap i, Bp i), so the points of class s with
pot_i = n lie on the line Ap i x + Bp i y = c with c = lev s i n, and only when gc i divides
n - Cc s i. That line is par s i c u = (al i c + Bp i u, be i c - Ap i u), and potential j is
ka i j c + Dm i j u + Cc s j there (`pot_par`). The previous facet bounds u from above, the next one
from below, and for n ≥ 15 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 84 moves every quotient by an integer (`inner_shift`,
`S_shift`). The kernel checks run over natural numbers in loops by the recursor of ℕ (`allR`,
`sumR`, `maxR`), on tables packed into natural numbers (`ctabN`). The section lives in the namespace
`Count`; `gf`, `recur`, `controls`, `a_step` and `a_closed` are restated after it. -/

namespace Count

/-- Field k of the B-bit fields packed in T. -/
def ctabN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- f 0 && ... && f (n - 1), by the recursor of ℕ: the kernel's cheapest loop. -/
noncomputable def allR (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k acc => f k && acc) n

theorem allR_iff (n : ℕ) (f : ℕ → Bool) : allR n f = true ↔ ∀ k, k < n → f k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (f n && allR n f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · exact h2 k h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩

/-- f 0 + ... + f (n - 1), by the recursor of ℕ. -/
noncomputable def sumR (n : ℕ) (f : ℕ → ℕ) : ℕ := Nat.rec 0 (fun k acc => Nat.add (f k) acc) n

theorem sumR_eq (n : ℕ) (f : ℕ → ℕ) : sumR n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show Nat.add (f n) (sumR n f) = _
    rw [Finset.sum_range_succ, ← ih, Nat.add_eq, Nat.add_comm]

/-- The largest of f 0, ..., f (n - 1), and 0 for n = 0, by the recursor of ℕ. -/
noncomputable def maxR (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun k acc => cond (Nat.ble (f k) acc) acc (f k)) n

theorem maxR_succ (n : ℕ) (f : ℕ → ℕ) : maxR (n + 1) f = max (f n) (maxR n f) := by
  show cond (Nat.ble (f n) (maxR n f)) (maxR n f) (f n) = _
  cases hb : Nat.ble (f n) (maxR n f)
  · have h : ¬ f n ≤ maxR n f := fun h => by
      rw [Nat.ble_eq_true_of_le h] at hb
      exact Bool.noConfusion hb
    exact (max_eq_left (not_le.mp h).le).symm
  · exact (max_eq_right (Nat.le_of_ble_eq_true hb)).symm

theorem maxR_le (n : ℕ) (f : ℕ → ℕ) (c : ℕ) (h : ∀ k, k < n → f k ≤ c) : maxR n f ≤ c := by
  induction n with
  | zero => exact Nat.zero_le c
  | succ n ih =>
    rw [maxR_succ]
    exact max_le (h n (Nat.lt_succ_self n)) (ih (fun k hk => h k (Nat.lt_succ_of_lt hk)))

theorem le_maxR (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < n) : f k ≤ maxR n f := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rw [maxR_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact le_trans (ih h) (le_max_right _ _)
    · rw [h]
      exact le_max_left _ _

theorem nmod (x y : ℕ) : Nat.mod x y = x % y := rfl

theorem ndiv (x y : ℕ) : Nat.div x y = x / y := rfl

/-- f a && ... && f (a + w - 1): one piece of a kernel check. -/
noncomputable def allI (a w : ℕ) (f : ℕ → Bool) : Bool := allR w fun t => f (Nat.add a t)

theorem allI_get (a w : ℕ) (f : ℕ → Bool) (h : allI a w f = true) (k : ℕ) (h1 : a ≤ k)
    (h2 : k < a + w) : f k = true := by
  have := (allR_iff _ _).1 h (k - a) (by omega)
  rwa [Nat.add_eq, Nat.add_sub_cancel' h1] at this

/-- The potential tables of the distance part as natural numbers. -/
def AW (i : ℕ) : ℕ := tgetN 422642268273258112297 5 i

def BW (i : ℕ) : ℕ := tgetN 689149456676002508206 5 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 5 i

theorem A_W (i : Fin 14) : Ac i = (AW i.val : ℤ) - 16 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 14) : Bc i = (BW i.val : ℤ) - 16 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 26) (i : Fin 14) : Cc s i = (CW s.val i.val : ℤ) - 16 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 16383 1 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 14) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 10587124123639808 4 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 7

def Ap (i : Fin 14) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 44172650219569733 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 7

def Bp (i : Fin 14) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 2549273387346 3 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 3

def al (i : Fin 14) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 3609668430382 3 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 3

def be (i : Fin 14) : ℤ := beN i.val

def primK : PLift (∀ i : Fin 14, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1) :=
  ⟨by decide +kernel⟩

theorem prim : ∀ i : Fin 14, Ac i = gc i * Ap i ∧ Bc i = gc i * Bp i ∧ 0 < gc i ∧ al i * Ap i + be i * Bp i = 1 := primK.down

/-- Potential j changes by Dm i j along the line of facet i, per lattice step. -/
def Dm (i j : Fin 14) : ℤ := Ac j * Bp i - Bc j * Ap i

def ka (i j : Fin 14) : ℤ := Ac j * al i + Bc j * be i

def orientK : PLift (∀ i : Fin 14, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0) :=
  ⟨by decide +kernel⟩

theorem orient : ∀ i : Fin 14, 0 < Dm i (i - 1) ∧ Dm i (i + 1) < 0 := orientK.down

/-- The point with parameter u on the line Ap i x + Bp i y = c, in class s. -/
def par (s : Fin 26) (i : Fin 14) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 26) (i j : Fin 14) (c u : ℤ) :
    pot (par s i c u) j = ka i j * c + Dm i j * u + Cc s j := by
  simp only [pot, par, ka, Dm]
  ring

theorem par_inv (v : V) (i : Fin 14) :
    v = par v.2.2 i (Ap i * v.1 + Bp i * v.2.1) (be i * v.1 - al i * v.2.1) := by
  obtain ⟨x, y, s⟩ := v
  have hb := (prim i).2.2.2
  simp only [par, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-x) * hb
  · linear_combination (-y) * hb

theorem pot_lev (v : V) (i : Fin 14) : pot v i = gc i * (Ap i * v.1 + Bp i * v.2.1) + Cc v.2.2 i := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  simp only [pot]
  rw [h1, h2]
  ring

theorem par_inj (s : Fin 26) (i : Fin 14) (c : ℤ) : Function.Injective (par s i c) := by
  intro u u' h
  simp only [par, Prod.mk.injEq] at h
  have hb := (prim i).2.2.2
  have h1 : Bp i * (u - u') = 0 := by linarith [h.1]
  have h2 : Ap i * (u - u') = 0 := by linarith [h.2.1]
  have h3 : (u - u') = (u - u') * (al i * Ap i + be i * Bp i) := by rw [hb, mul_one]
  have : u - u' = 0 := by
    rw [h3]
    linear_combination (al i) * h2 + (be i) * h1
  linarith

/-- Some facet attains the maximum. -/
theorem F_attained (v : V) : ∃ k : Fin 14, pot v k = F v := by
  by_contra hne
  have h : ∀ k, pot v k ≤ F v - 1 := fun k => by
    have h1 := le_F v k
    have h2 : pot v k ≠ F v := fun e => hne ⟨k, e⟩
    omega
  have := F_le v (F v - 1) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) (h 7) (h 8) (h 9) (h 10) (h 11) (h 12) (h 13)
  omega

/-- The first facet attaining the maximum. -/
noncomputable def fi (v : V) : Fin 14 := Fin.find (fun k => pot v k = F v) (F_attained v)

theorem fi_spec (v : V) : pot v (fi v) = F v ∧ ∀ j, j < fi v → pot v j < F v :=
  ⟨Fin.find_spec (F_attained v), fun j hj =>
    lt_of_le_of_ne (le_F v j) (Fin.find_min (F_attained v) hj)⟩

theorem fi_iff (v : V) (i : Fin 14) : fi v = i ↔ pot v i = F v ∧ ∀ j, j < i → pot v j < F v := by
  constructor
  · rintro rfl
    exact fi_spec v
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := fi_spec v
    rcases lt_trichotomy (fi v) i with h | h | h
    · exact absurd g1 (ne_of_lt (h2 _ h))
    · exact h
    · exact absurd h1 (ne_of_lt (g2 _ h))

theorem ite01 (c : Prop) [Decidable c] : (0 : ℤ) ≤ (if c then 1 else 0) ∧ (if c then 1 else 0 : ℤ) ≤ 1 := by
  split_ifs <;> norm_num

/-- On the sphere F = n, the first maximal facet is i exactly when potential i is n and every
potential j is at most n - [j < i]. -/
theorem piece_iff (v : V) (i : Fin 14) (n : ℤ) :
    (F v = n ∧ fi v = i) ↔ (pot v i = n ∧ ∀ j, pot v j ≤ n - (if j < i then 1 else 0)) := by
  rw [fi_iff]
  constructor
  · rintro ⟨rfl, h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    split_ifs with hj
    · have := h2 j hj
      omega
    · have := le_F v j
      omega
  · rintro ⟨h1, h2⟩
    have h3 : ∀ j, pot v j ≤ n := fun j => le_trans (h2 j) (sub_le_self n (ite01 _).1)
    have hF : F v = n := le_antisymm (F_le_all v n h3) (h1 ▸ le_F v i)
    refine ⟨hF, hF ▸ h1, fun j hj => ?_⟩
    have := h2 j
    rw [if_pos hj] at this
    omega

/-- The previous and the next facet around the growth polygon, and [i - 1 < i], [i + 1 < i]. -/
def prevF (i : ℕ) : ℕ := Nat.mod (Nat.add i 13) 14

def nextF (i : ℕ) : ℕ := Nat.mod (Nat.add i 1) 14

def ehV (k : ℕ) : ℕ := ctabN 16382 1 k

def ekV (k : ℕ) : ℕ := ctabN 8192 1 k

def fin_prevK : PLift (∀ i : Fin 14, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_prev : ∀ i : Fin 14, (i - 1).val = prevF i.val ∧ (if i - 1 < i then (1 : ℤ) else 0) = (ehV i.val : ℤ) := fin_prevK.down

def fin_nextK : PLift (∀ i : Fin 14, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ)) :=
  ⟨by decide +kernel⟩

theorem fin_next : ∀ i : Fin 14, (i + 1).val = nextF i.val ∧ (if i + 1 < i then (1 : ℤ) else 0) = (ekV i.val : ℤ) := fin_nextK.down

/-! The Farkas multipliers (cf1, cf2, cf3, cf0) of the facet pair (i, j): cf1 times
(pot_(i-1) ≤ pot_i - [i-1 < i]) plus cf2 times (pot_(i+1) ≤ pot_i - [i+1 < i]) plus cf3 times
(pot_i ≤ pot_j) plus cf0 times (15 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 12359963261165259699990953413149827514346164832813136837569427296441028098552031735488544309028996592203481819324671015143018801717763257633717510107680854082045398781214466477745469432759733676435246990207476604156721320002063750438507135977906412158684672934119855500272004656472999698711177139961703163652877659348694685892018026108387590026821632 6 k

def cf2V (k : ℕ) : ℕ := ctabN 4222041991127804102948502882288841291285212861197624502382260600166057816709521697847447250078888557006072911236276254561352752455453553837326136144832271412827158443422302982816236636115909618333518316046246985872020353222614357837450616131408088624571707974375051295595747758940782540070569183131084646877997863395667957551717306153842826008604672 6 k

def cf3V (k : ℕ) : ℕ := ctabN 331674075172437012593493585794107509470052337899156741388323512016585631234549143340980987734949288057586895208256740029187103953538148322976538415029002378406334169271471656159038908597131372568290684397898950400733272681744467343262017888882226600258586885707919361168167734617933667664896 5 k

def cf0V (k : ℕ) : ℕ := ctabN 314057971071061739846796675283635708555973018323118879478250360188152411236582312750643485649449359682940826911141393557560011309148971626785202030014868183556040838945377699035375556923568329189673862004708757381261304084149154687094941339133004876315574985238283930777567026020314251264 5 k

def cf1 (i j : Fin 14) : ℤ := (cf1V (j.val + 14 * i.val) : ℤ)

def cf2 (i j : Fin 14) : ℤ := (cf2V (j.val + 14 * i.val) : ℤ)

def cf3 (i j : Fin 14) : ℤ := (cf3V (j.val + 14 * i.val) : ℤ)

def cf0 (i j : Fin 14) : ℤ := (cf0V (j.val + 14 * i.val) : ℤ)

/-- The class-independent part of the certificate of (i, j): nonnegative multipliers whose
combination of the gradients vanishes. -/
def certG (i j : Fin 14) : Prop :=
  let h := i - 1
  let k := i + 1
  0 ≤ cf1 i j ∧ 0 ≤ cf2 i j ∧ 0 ≤ cf3 i j ∧ 0 ≤ cf0 i j ∧
    cf1 i j * (Ac h - Ac i) + cf2 i j * (Ac k - Ac i) + cf3 i j * (Ac i - Ac j) - cf0 i j * Ac i = 0 ∧
    cf1 i j * (Bc h - Bc i) + cf2 i j * (Bc k - Bc i) + cf3 i j * (Bc i - Bc j) - cf0 i j * Bc i = 0

/-- The part of the certificate of (i, j) for class s: the combination of the constants is positive. -/
def certC (s : Fin 26) (i j : Fin 14) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (15 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 16, Bc = BW - 16, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 16))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 16))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 16, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 31))

def certGK : PLift ((allR 14 fun i => allR 14 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 14 fun i => allR 14 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 7 certS = true) :=
  ⟨by decide +kernel⟩

def certCK1 : PLift (allI 7 7 certS = true) :=
  ⟨by decide +kernel⟩

def certCK2 : PLift (allI 14 7 certS = true) :=
  ⟨by decide +kernel⟩

def certCK3 : PLift (allI 21 5 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 26) : certS s = true := by
  rcases (show s < 7 ∨ (7 ≤ s ∧ s < 14) ∨ (14 ≤ s ∧ s < 21) ∨ 21 ≤ s by omega) with h | h | h | h
  · exact allI_get _ _ _ certCK0.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK1.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK2.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK3.down s (by omega) (by omega)

theorem beq_ff (x y : ℕ) (h : x ≠ y) : Nat.beq x y = false := by
  cases hb : Nat.beq x y
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem near_false (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    nearB i.val j.val = false := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have n1 : j.val ≠ i.val := fun h => e2 (Fin.ext h)
  have n2 : j.val ≠ nextF i.val := fun h => e3 (Fin.ext (h.trans b1.symm))
  have n3 : j.val ≠ prevF i.val := fun h => e1 (Fin.ext (h.trans a1.symm))
  rw [nearB, beq_ff _ _ n1, beq_ff _ _ n2, beq_ff _ _ n3]
  rfl

/-- The gradient parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certG_ok (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) : certG i j := by
  obtain ⟨a1, -⟩ := fin_prev i
  obtain ⟨b1, -⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 certGK.down i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certGN, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hk
  obtain ⟨hA, hB⟩ := hk
  have cA := congrArg (Nat.cast : ℕ → ℤ) hA
  have cB := congrArg (Nat.cast : ℕ → ℤ) hB
  push_cast at cA cB
  simp only [certG, cf1, cf2, cf3, cf0, A_W, B_W, a1, b1]
  refine ⟨by positivity, by positivity, by positivity, by positivity, by linear_combination cA,
    by linear_combination cB⟩

/-- The constant parts of the certificates hold in the integers: the natural-number check moved
across. -/
theorem certC_ok (s : Fin 26) (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
    certC s i j := by
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have hk := (allR_iff _ _).1 ((allR_iff _ _).1 (cert_ok s.val s.isLt) i.val i.isLt) j.val j.isLt
  rw [near_false i j e1 e2 e3, Bool.false_or] at hk
  simp only [certCN, Nat.blt_eq, Nat.add_eq, Nat.mul_eq] at hk
  have ck := (Nat.cast_lt (α := ℤ)).mpr hk
  push_cast at ck
  simp only [certC, cf1, cf2, cf3, cf0, a2, b2, C_W, a1, b1]
  ring_nf at ck ⊢
  linarith

theorem farkas4 (v : V) (h i k j : Fin 14) (e1 e2 r l1 l2 l3 l0 : ℤ)
    (hl : 0 ≤ l1 ∧ 0 ≤ l2 ∧ 0 ≤ l3 ∧ 0 ≤ l0)
    (hx : l1 * (Ac h - Ac i) + l2 * (Ac k - Ac i) + l3 * (Ac i - Ac j) - l0 * Ac i = 0)
    (hy : l1 * (Bc h - Bc i) + l2 * (Bc k - Bc i) + l3 * (Bc i - Bc j) - l0 * Bc i = 0)
    (hc : 0 < l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
      l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i))
    (f1 : pot v h ≤ pot v i - e1) (f2 : pot v k ≤ pot v i - e2) (f3 : pot v i ≤ pot v j)
    (f0 : r ≤ pot v i) : False := by
  have g1 := mul_nonpos_of_nonneg_of_nonpos hl.1 (show pot v h - pot v i + e1 ≤ 0 by linarith)
  have g2 := mul_nonpos_of_nonneg_of_nonpos hl.2.1 (show pot v k - pot v i + e2 ≤ 0 by linarith)
  have g3 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.1 (show pot v i - pot v j ≤ 0 by linarith)
  have g0 := mul_nonpos_of_nonneg_of_nonpos hl.2.2.2 (show r - pot v i ≤ 0 by linarith)
  have e : l1 * (pot v h - pot v i + e1) + l2 * (pot v k - pot v i + e2) +
      l3 * (pot v i - pot v j) + l0 * (r - pot v i) =
      l1 * (Cc v.2.2 h - Cc v.2.2 i + e1) + l2 * (Cc v.2.2 k - Cc v.2.2 i + e2) +
        l3 * (Cc v.2.2 i - Cc v.2.2 j) + l0 * (r - Cc v.2.2 i) := by
    simp only [pot]
    linear_combination v.1 * hx + v.2.1 * hy
  linarith

/-- The level of the line of facet i through the points of class s with pot_i = n. -/
def lev (s : Fin 26) (i : Fin 14) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 26) (i : Fin 14) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 26) (i j : Fin 14) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 26) (i : Fin 14) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 26) (i : Fin 14) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 26) (i j : Fin 14) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 26) (i : Fin 14) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 26) (i : Fin 14) (n u : ℤ) :
    lo s i n ≤ u ↔ Dm i (i + 1) * u ≤ Rb s i (i + 1) n := by
  have hd : 0 < -Dm i (i + 1) := by linarith [(orient i).2]
  rw [lo, neg_le, Int.le_ediv_iff_mul_le hd]
  constructor <;> intro h <;> linarith

theorem ka_self (i : Fin 14) : ka i i = gc i := by
  obtain ⟨h1, h2, -, hb⟩ := prim i
  rw [ka, h1, h2]
  linear_combination (gc i) * hb

theorem Dm_self (i : Fin 14) : Dm i i = 0 := by
  obtain ⟨h1, h2, -, -⟩ := prim i
  rw [Dm, h1, h2]
  ring

theorem pot_par_self (s : Fin 26) (i : Fin 14) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 15 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 26) (i : Fin 14) (n u : ℤ) (hn : 15 ≤ n)
    (hd : (n - Cc s i) % gc i = 0) (h1 : lo s i n ≤ u) (h2 : u ≤ hi s i n) :
    ∀ j, pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) := by
  have hi' := pot_par_self s i n u hd
  have hh := (pot_le_iff s i (i - 1) n u).2 ((le_hi_iff s i n u).1 h2)
  have hk := (pot_le_iff s i (i + 1) n u).2 ((lo_le_iff s i n u).1 h1)
  intro j
  by_cases e1 : j = i - 1
  · rw [e1]; exact hh
  by_cases e2 : j = i
  · simp only [e2, hi', lt_irrefl, if_false, sub_zero, le_refl]
  by_cases e3 : j = i + 1
  · rw [e3]; exact hk
  obtain ⟨c1, c2, c3, c0, cx, cy⟩ := certG_ok i j e1 e2 e3
  have cc := certC_ok s i j e1 e2 e3
  simp only [certC] at cc
  by_contra hne
  have f3 : pot (par s i (lev s i n) u) i ≤ pot (par s i (lev s i n) u) j := by
    have := (ite01 (j < i)).2
    rw [hi']
    linarith [not_le.1 hne]
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 15 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-9, 9]: a natural-number check. -/
def cbK : PLift ((allR 26 fun s => allR 14 fun i => Nat.ble (CW s i) 25 && Nat.ble 16 (Nat.add (CW s i) 9)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 26) (j : Fin 14) : -9 ≤ Cc s j ∧ Cc s j ≤ 9 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 9)) (1 * n + 9) ×ˢ
    (Finset.Icc (-(1 * n + 9)) (1 * n + 9) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 6 + 1 * Ac 7 = 12 ∧ 1 * Bc 6 + 1 * Bc 7 = 0 ∧
    1 * Ac 0 + 1 * Ac 13 = (-12) ∧ 1 * Bc 0 + 1 * Bc 13 = 0 ∧
    1 * Ac 11 + 1 * Ac 12 = 0 ∧ 1 * Bc 11 + 1 * Bc 12 = 12 ∧
    1 * Ac 4 + 1 * Ac 5 = 0 ∧ 1 * Bc 4 + 1 * Bc 5 = (-12)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 6 + 1 * Ac 7 = 12 ∧ 1 * Bc 6 + 1 * Bc 7 = 0 ∧
    1 * Ac 0 + 1 * Ac 13 = (-12) ∧ 1 * Bc 0 + 1 * Bc 13 = 0 ∧
    1 * Ac 11 + 1 * Ac 12 = 0 ∧ 1 * Bc 11 + 1 * Bc 12 = 12 ∧
    1 * Ac 4 + 1 * Ac 5 = 0 ∧ 1 * Bc 4 + 1 * Bc 5 = (-12) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 26) :
    12 * x ≤ 2 * F (x, y, s) + 18 ∧
    12 * (-x) ≤ 2 * F (x, y, s) + 18 ∧
    12 * y ≤ 2 * F (x, y, s) + 18 ∧
    12 * (-y) ≤ 2 * F (x, y, s) + 18 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 6 + 1 * pot (x, y, s) 7 =
      12 * x + 1 * Cc s 6 + 1 * Cc s 7 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 6
  have r0 := le_F (x, y, s) 7
  have k0 := Cbound s 6
  have l0 := Cbound s 7
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 13 =
      12 * (-x) + 1 * Cc s 0 + 1 * Cc s 13 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 13
  have k1 := Cbound s 0
  have l1 := Cbound s 13
  have e2 : 1 * pot (x, y, s) 11 + 1 * pot (x, y, s) 12 =
      12 * y + 1 * Cc s 11 + 1 * Cc s 12 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 11
  have r2 := le_F (x, y, s) 12
  have k2 := Cbound s 11
  have l2 := Cbound s 12
  have e3 : 1 * pot (x, y, s) 4 + 1 * pot (x, y, s) 5 =
      12 * (-y) + 1 * Cc s 4 + 1 * Cc s 5 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 4
  have r3 := le_F (x, y, s) 5
  have k3 := Cbound s 4
  have l3 := Cbound s 5
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 26) (i : Fin 14) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 26) (i : Fin 14) (n : ℤ) (hn : 15 ≤ n) :
    PF s i n = if (n - Cc s i) % gc i = 0 then
      (Finset.Icc (lo s i n) (hi s i n)).image (par s i (lev s i n)) else ∅ := by
  split_ifs with hd
  · ext v
    simp only [PF, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨-, hs, hv⟩
      obtain ⟨h1, h2⟩ := (piece_iff v i n).1 hv
      have hl : lev s i n = Ap i * v.1 + Bp i * v.2.1 := by
        rw [lev, ← h1, pot_lev, hs, Int.add_sub_cancel,
          Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
      have hv' := par_inv v i
      rw [hs, ← hl] at hv'
      refine ⟨be i * v.1 - al i * v.2.1, ⟨?_, ?_⟩, hv'.symm⟩
      · rw [lo_le_iff, ← pot_le_iff, ← hv']
        exact h2 (i + 1)
      · rw [le_hi_iff, ← pot_le_iff, ← hv']
        exact h2 (i - 1)
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      have hp := par_piece s i n u hn hd h1 h2
      have hv := (piece_iff (par s i (lev s i n) u) i n).2 ⟨pot_par_self s i n u hd, hp⟩
      exact ⟨mem_Bx _ n (le_of_eq hv.1), rfl, hv⟩
  · rw [PF]
    apply Finset.filter_false_of_mem
    rintro v - ⟨hs, hv⟩
    obtain ⟨h1, -⟩ := (piece_iff v i n).1 hv
    apply hd
    rw [← hs, ← h1, pot_lev, Int.add_sub_cancel, Int.mul_emod_right]

/-- The length of the piece (s, i) at level n, as an integer. -/
def inner (s : Fin 26) (i : Fin 14) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 26) (i : Fin 14) (n : ℤ) (hn : 15 ≤ n) :
    (PF s i n).card = (inner s i n).toNat := by
  rw [piece_eq s i n hn, inner]
  split_ifs
  · rw [Finset.card_image_of_injective _ (par_inj s i _), Int.card_Icc]
  · rfl

/-- The number of points with F = n. -/
noncomputable def cnt (n : ℤ) : ℕ := Set.ncard {v : V | F v = n}

theorem cnt_eq_card (n : ℤ) : cnt n = ((Bx n).filter (fun v => F v = n)).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨mem_Bx v n (le_of_eq h), h⟩, fun h => h.2⟩

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 26 × Fin 14, (PF p.1 p.2 n).card := by
  rw [cnt_eq_card, Finset.card_eq_sum_card_fiberwise (f := fun v => (v.2.2, fi v))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [PF, Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h2]
    exact ⟨rfl, h1, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by rw [h1, h3]⟩

/-- The closed form of the sphere size: the sum of the piece lengths. -/
def S (n : ℤ) : ℤ := ∑ p : Fin 26 × Fin 14, inner p.1 p.2 n

/-! Shifting n by 84 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 209611516573171790798667459156 7 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 14) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 264166415776817972379978765 7 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 48

def mh (i : Fin 14) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 209347350157322915232249552327 7 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 35

def mk (i : Fin 14) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 14, (84 : ℤ) = gc i * Lq i ∧ 84 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 84 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 14, (84 : ℤ) = gc i * Lq i ∧ 84 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 84 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 26) (i : Fin 14) (n : ℤ) :
    inner s i (n + 84) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 84 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 84 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 84) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 84) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 84) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
    rw [← e2]; simp only [Rb, hl]; ring
  rw [inner, inner, hm]
  split_ifs
  · simp only [hi, lo, r1, r2]
    rw [Int.add_mul_ediv_left _ _ (ne_of_gt (orient i).1),
      Int.add_mul_ediv_left _ _ (ne_of_gt (show 0 < -Dm i (i + 1) by linarith [(orient i).2]))]
    ring
  · ring

/-- The growth of S over one period. -/
def Gs (n : ℤ) : ℤ :=
  ∑ q : Fin 26 × Fin 14, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 84) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 84 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 84 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 15 + r with r < 84: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 158741991851520 4 k

def uhMV (k : ℕ) : ℕ := ctabN 56868951897972778 4 k

def ukPV (k : ℕ) : ℕ := ctabN 65593583407763523 4 k

def ukMV (k : ℕ) : ℕ := ctabN 176609055869440 4 k

def dhV (k : ℕ) : ℕ := ctabN 803217494667329026296 5 k

def dkV (k : ℕ) : ℕ := ctabN 910544262246412509639 5 k

def mhkV (k : ℕ) : ℕ := ctabN 16125 1 k

def uh (i : Fin 14) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 14) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 14) : ℤ := dhV i.val

def dk (i : Fin 14) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 0 1 (Nat.add i (Nat.mul 14 s))

def QQ (s i : ℕ) : ℕ := ctabN 33758874528669317787504426744970091797459873161280747873821811592993801374322234279080547682594629537770085696232128936664899436703017867457037712079653583657881245188998269767892768282670620951360011190630241736776149254748392461482328420697220414321868489488143339321377330993958304826967210038805402225297285364090047295057802709905567867961876844091989526742545343423307812514936608615464425914328622212386856096889861621265433341567651148658928888788332609828440747218636101320446375183505834314274553537900949408208576293491622733886106581422 5 (Nat.add i (Nat.mul 14 s))

def AH (s i : ℕ) : ℕ := ctabN 295842500972863671265952182381214504554846747667737202531915273454002544999688259084616517311214408639977092710067966038032937095605410076384440546774172997015438979315481259730797737513088190602851755953533859752645494076077109213455917815599330125546442435657021656104348192986151870828596016228839229117673195381361035249934814994160858753610738910965075756046560762990696041251456359001961316301877916057882341570702166956124651276493367058688419463278264761278457501458818873949931508277900674951465631419263312837427100803168601223329266178390305591295296546462902836174203844868913989158620380341209193192730686054060511312868553254543607599490824693407956015677570852050229400430992238737099056995668632698333653907876023223324525292987791511313401795992006555751562891979177351734280150641938472592946069329695249098704722260406972349909135780964249260393321880224260 8 (Nat.add i (Nat.mul 14 s))

def AK (s i : ℕ) : ℕ := ctabN 3066119576330031561666228682455043134096877933504985936187241052426010758538221940236024383282848965247038191300539353006132129353419106079511035344078145641330429132097710209928763527787436483615137816770855753373925984026658894623681360538412614351198309338427240223758313941674192680042171211981430741333519945398295145930787204044819641630761752428062455391299139374655056781420085237392809426321749583410554252605126480208415728498240149614064228328755239989917599195333449896787191706957872522077436841116020702306389604071202531815102585847303521866748583036699402108342370034373129001803144517320167877820455312726747072638154563586140167126502149680284802434864100901547860057917442199498095149190575755913832431012738188603347185286301911468242847200628598251370509867539698276161525021906990088430842662844608908530877046589772086111815281060455559128762746547746089 8 (Nat.add i (Nat.mul 14 s))

def WH (s i : ℕ) : ℕ := ctabN 2535481324400313177802136162939384550721337061667432514775232341870420276315194829955990660339141177344277894081625543856329923736632199487814681636331917226823994832905933231396077561644403235615967530476604530111154104994439717741840160810819858521526505611685337680728255371079085893892795871362380431530275617251083075984590758082754293140113552499454693079896596457218614413903133404971615526792316699419762278717804097767372303170114669143445516100694962194695589879396130084578470883061305051520299465639013571223110498967128202007407016462798370646348683801226604497023137681414553411930297470269437342946850705413130354300117459964719688733518202665 6 (Nat.add i (Nat.mul 14 s))

def WK (s i : ℕ) : ℕ := ctabN 440413355949671860678842288601751419309721647975021061489168385610850932119271376555578121284590570162793739237113694790160704335803991157675901490507063010746993270768457125464274668046664880067672752510586908882355208775313796489378968951325629071557395969169014459688174880648226437509713135829481889656839676378274192624948978944708210112079443419207771420228636161690623555960061842661021489428031963118702400499090866196368033093942678912843074838882368063502547357381290555751801606636496836280576340243030480139326956934507899672531712930216558371390401468122274080675516746463222695454407297791462363661490206890290067862948940868037508323250176 6 (Nat.add i (Nat.mul 14 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 26 fun s => allR 14 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 31 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 26) (i : Fin 14) :
    PP s.val i.val < gcV i.val ∧
    (15 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
    (AH s.val i.val : ℤ) = uh i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i - 1) - (if i - 1 < i then 1 else 0)) + dh i * WH s.val i.val -
      (uhMV i.val : ℤ) * LqV i.val ∧
    (AK s.val i.val : ℤ) = uk i * ((QQ s.val i.val : ℤ) - 0) +
      (Cc s i - Cc s (i + 1) - (if i + 1 < i then 1 else 0)) + dk i * WK s.val i.val -
      (ukMV i.val : ℤ) * LqV i.val := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 pieceOK_eq s.val s.isLt) i.val i.isLt
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨a1, a2⟩ := fin_prev i
  obtain ⟨b1, b2⟩ := fin_next i
  have c2 := congrArg (Nat.cast : ℕ → ℤ) h2
  have c3 := congrArg (Nat.cast : ℕ → ℤ) h3
  have c4 := congrArg (Nat.cast : ℕ → ℤ) h4
  push_cast at c2 c3 c4
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [C_W, show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
    linear_combination c2
  · rw [a2, C_W, C_W, a1, show uh i = (uhPV i.val : ℤ) - uhMV i.val from rfl,
      show dh i = ((dhV i.val : ℕ) : ℤ) from rfl]
    linear_combination c3
  · rw [b2, C_W, C_W, b1, show uk i = (ukPV i.val : ℤ) - ukMV i.val from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl]
    linear_combination c4

/-- Piece (s, i) at n = 15 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 15 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 26) (i : Fin 14) (r : ℕ) :
    ((15 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (15 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 26) (i : Fin 14) (r : ℕ) (hr : r < 84) :
    inner s i ((15 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (84 : ℤ) = gc i * Lq i := (shift_ok i).1
  rw [inner, innerZ]
  by_cases hd : divN s.val i.val r = true
  · rw [if_pos ((div_nat s i r).2 hd), if_pos hd]
    have hg0 : 0 < gcV i.val := by
      have := (prim i).2.2.1
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl] at this
      exact_mod_cast this
    have hd' : (PP s.val i.val + r) % gcV i.val = 0 := by
      simpa only [divN, Nat.beq_eq, Nat.add_eq, nmod] using hd
    have hτ : tauN s.val i.val r ≤ LqV i.val := by
      have h2 : 84 = gcV i.val * LqV i.val := by
        rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, show Lq i = ((LqV i.val : ℕ) : ℤ) from rfl] at hL
        exact_mod_cast hL
      simp only [tauN, Nat.add_eq, ndiv]
      apply Nat.lt_succ_iff.1
      rw [Nat.div_lt_iff_lt_mul hg0, Nat.succ_eq_add_one]
      nlinarith
    have hτg : ((PP s.val i.val : ℕ) : ℤ) + r = gc i * (tauN s.val i.val r : ℤ) := by
      have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd')
      simp only [tauN, Nat.add_eq, ndiv]
      rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl]
      exact_mod_cast this.symm
    have hl : lev s i ((15 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (15 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((15 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((15 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
        (numK s.val i.val r : ℤ) := by
      simp only [numK, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hkb]
      simp only [uk, dk] at hAk ⊢
      linear_combination hQ + hτg - hAk
    have dh0 : 0 < dhV i.val := by
      have : (0 : ℤ) < dhV i.val := by rw [show ((dhV i.val : ℕ) : ℤ) = dh i from rfl, f2]; exact o1
      exact_mod_cast this
    have dk0 : 0 < dkV i.val := by
      have : (0 : ℤ) < dkV i.val := by rw [show ((dkV i.val : ℕ) : ℤ) = dk i from rfl, f4]; linarith
      exact_mod_cast this
    rw [hi, lo, ← f2, ← f4, show dh i = ((dhV i.val : ℕ) : ℤ) from rfl,
      show dk i = ((dkV i.val : ℕ) : ℤ) from rfl, ediv_shift _ _ _ _ dh0 kh, ediv_shift _ _ _ _ dk0 kk]
    simp only [lenN, wN, Nat.add_eq, ndiv]
    push_cast
    ring
  · rw [if_neg (fun h => hd ((div_nat s i r).1 h)), if_neg hd]

def dtabV (k : ℕ) : ℕ := ctabN 82244860532940447173407508663130369420427712280221680546920 7 k

def tblV (k : ℕ) : ℕ := ctabN 98011752716364426473406305979501587418291855998556119141528 7 k

def initV (k : ℕ) : ℕ := ctabN 650485857 5 k

/-- The step of the closed form at residue t mod 28. -/
def dv (t : ℕ) : ℕ := dtabV (t % 28)

/-- The sequence in closed form: b(n + 28) = b(n) + dv (n - 6) for n ≥ 6. -/
def b (n : ℕ) : ℕ :=
  if n < 6 then initV n else dv (n - 6) * ((n - 6) / 28) + tblV ((n - 6) % 28)

theorem b_step (n : ℕ) (hn : 6 ≤ n) : b (n + 28) = b n + dv (n - 6) := by
  rw [b, b, if_neg (show ¬ (n + 28 < 6) by omega), if_neg (show ¬ (n < 6) by omega),
    show n + 28 - 6 = n - 6 + 28 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 28)]
  ring

theorem b_shift (n : ℕ) (hn : 6 ≤ n) : b (n + 84) = b n + 3 * dv (n - 6) := by
  rw [b, b, if_neg (show ¬ (n + 84 < 6) by omega), if_neg (show ¬ (n < 6) by omega),
    show n + 84 - 6 = n - 6 + 28 * 3 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 28)]
  ring

/-- The window at n = 15 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 84 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 26 fun s => allR 14 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 26 fun s => sumR 14 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 15 r)) &&
    Nat.beq (sumR 26 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 3 (dv (Nat.add 9 r)))

/-! The window n = 15, ..., 98, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 4 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 8 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 12 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 16 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 20 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 24 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 28 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK8 : PLift (allI 32 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK9 : PLift (allI 36 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK10 : PLift (allI 40 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK11 : PLift (allI 44 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK12 : PLift (allI 48 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK13 : PLift (allI 52 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK14 : PLift (allI 56 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK15 : PLift (allI 60 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK16 : PLift (allI 64 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK17 : PLift (allI 68 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK18 : PLift (allI 72 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK19 : PLift (allI 76 4 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK20 : PLift (allI 80 4 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 84) :
    (∀ s, s < 26 → ∀ i, i < 14 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 26 fun s => sumR 14 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (15 + r) ∧
    (sumR 26 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0) = 3 * dv (9 + r) := by
  have h : periodR r = true := by
    rcases (show r < 4 ∨ (4 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 12) ∨ (12 ≤ r ∧ r < 16) ∨ (16 ≤ r ∧ r < 20) ∨ (20 ≤ r ∧ r < 24) ∨ (24 ≤ r ∧ r < 28) ∨ (28 ≤ r ∧ r < 32) ∨ (32 ≤ r ∧ r < 36) ∨ (36 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 44) ∨ (44 ≤ r ∧ r < 48) ∨ (48 ≤ r ∧ r < 52) ∨ (52 ≤ r ∧ r < 56) ∨ (56 ≤ r ∧ r < 60) ∨ (60 ≤ r ∧ r < 64) ∨ (64 ≤ r ∧ r < 68) ∨ (68 ≤ r ∧ r < 72) ∨ (72 ≤ r ∧ r < 76) ∨ (76 ≤ r ∧ r < 80) ∨ 80 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact allI_get _ _ _ periodK0.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK1.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK2.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK3.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK4.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK5.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK6.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK7.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK8.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK9.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK10.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK11.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK12.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK13.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK14.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK15.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK16.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK17.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK18.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK19.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK20.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 26) (hi : i < 14) (hr : r < 84) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 26 fun s => sumR 14 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 26 × Fin 14, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 14 fun i => f s i : ℕ) : ℤ)) 26]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 14]

theorem S_window (r : ℕ) (hr : r < 84) : S ((15 : ℤ) + r) = b (15 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 84) : Gs ((15 : ℤ) + r) = ((3 * dv (9 + r) : ℕ) : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.2
  rw [sumR2] at h
  rw [← h, Gs]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rcases Bool.eq_false_or_eq_true (divN q.1.val q.2.val r) with hd | hd
  · rw [if_pos ((div_nat q.1 q.2 r).2 hd), hd, cond_true, (tab_facet q.2).2.2.2.2]
  · rw [if_neg (fun h' => by
      have := (div_nat q.1 q.2 r).1 h'
      rw [hd] at this
      exact Bool.noConfusion this), hd]
    rfl

/-- Every piece length is nonnegative from n = 15 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 26) (i : Fin 14) (n : ℤ) (hn : 15 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 15 + t := ⟨(n - 15).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 84
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 84) (by omega) (by omega)
      have e : (15 : ℤ) + t = (15 + (t - 84 : ℕ)) + 84 := by
        push_cast [Nat.cast_sub (by omega : 84 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 15 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 84 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 15 ≤ n) : (3 : ℤ) * (dv (n - 6) : ℤ) = Gs n := by
  have hr : (n - 15) % 84 < 84 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((15 : ℤ) + (((n - 15) % 84 : ℕ) : ℤ)) + 84 * (((n - 15) / 84 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 6) = dv (9 + (n - 15) % 84) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 15 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 99
    · obtain ⟨r, rfl⟩ : ∃ r, n = 15 + r := ⟨n - 15, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 84) (by omega) (by omega)
      have h2 := S_shift ((n - 84 : ℕ) : ℤ)
      have h3 := b_shift (n - 84) (by omega)
      have h4 := grow (n - 84) (by omega)
      rw [show n - 84 + 84 = n by omega] at h3
      rw [show ((n - 84 : ℕ) : ℤ) + 84 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 14 lie in the box -3 ≤ x ≤ 3, -3 ≤ y ≤ 3 (`small_box`). In natural-number
coordinates a = x + 3, b = y + 3 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 26) (h : F (x, y, s) ≤ 14) :
    -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 3, (b : ℤ) - 3, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 96) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 3) (Nat.mul (BW i) 3)) 16) (Nat.add (Nat.mul 16 a) (Nat.mul 16 b))

theorem pot_box (a b : ℕ) (s : Fin 26) (i : Fin 14) :
    pot ((a : ℤ) - 3, (b : ℤ) - 3, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 14 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 26) : F ((a : ℤ) - 3, (b : ℤ) - 3, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 3, (b : ℤ) - 3, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 3, (b : ℤ) - 3, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 14 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 14 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 3, (b : ℤ) - 3, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 3, (b : ℤ) - 3, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 3, (b : ℤ) - 3, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 7 fun a => sumR 7 fun b => sumR 26 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 6 .. 14, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 6 9 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 6 ≤ n) (h2 : n < 15) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 26) : V := ((q.1 : ℤ) - 3, (q.2.1 : ℤ) - 3, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 14) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 7 ×ˢ (Finset.range 7 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 26 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 3).toNat, (y + 3).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 3).toNat (y + 3).toNat s
        rw [show (((x + 3).toNat : ℕ) : ℤ) - 3 = x by omega,
          show (((y + 3).toNat : ℕ) : ℤ) - 3 = y by omega, h] at e
        exact_mod_cast e.symm
      · simp only [ib, Prod.mk.injEq]
        exact ⟨by omega, by omega, by trivial⟩
    · rintro ⟨a, b, s', ⟨-, hF⟩, he⟩
      rw [← he, ib, F_FN, hF]
  rw [cnt, hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ ib_inj, Finset.card_filter,
    Finset.sum_product, cntB, sumR_eq]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_product, sumR_eq]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 26]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 6 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 6. The terms from 6 to 14 are counted in the box, those from 15 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 28, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 6 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 15 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 6).map b = [1, 3, 8, 11, 12, 19]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 6) : a n = b n := by
  have h : (List.range 6).map a = (List.range 6).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 6 ∨ (6 ≤ n ∧ n < 15) ∨ 15 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 28 → dv (t + 10) + dv (t + 8) + dv (t + 2) + dv (t + 0) = dv (t + 9) + dv (t + 7) + dv (t + 3) + dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 28 → dv (t + 10) + dv (t + 8) + dv (t + 2) + dv (t + 0) = dv (t + 9) + dv (t + 7) + dv (t + 3) + dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 10) : ℤ) = (dv (t + 9) : ℤ) - (dv (t + 8) : ℤ) + (dv (t + 7) : ℤ) + (dv (t + 3) : ℤ) - (dv (t + 2) : ℤ) + (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 28 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 7, e 8, e 9, e 10]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 28) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 28 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 28 → b (q + 16) + b (q + 14) + b (q + 8) + b (q + 6) = b (q + 15) + b (q + 13) + b (q + 9) + b (q + 7)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 28 → b (q + 16) + b (q + 14) + b (q + 8) + b (q + 6) = b (q + 15) + b (q + 13) + b (q + 9) + b (q + 7) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 16) : ℤ) = b (q + 15) - b (q + 14) + b (q + 13) + b (q + 9) - b (q + 8) + b (q + 7) - b (q + 6) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 28 ∨ 28 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 28 := ⟨q - 28, by omega⟩
      have h0 : (b (v + 16) : ℤ) = b (v + 15) - b (v + 14) + b (v + 13) + b (v + 9) - b (v + 8) + b (v + 7) - b (v + 6) := ih (v + 0) (by omega)
      have hd := drec v
      have s6 : (b (v + 34) : ℤ) = b (v + 6) + dv (v + 0) := by
        have h := b_step (v + 6) (le_trans (by decide : 6 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 28 = v + 34 from Nat.add_assoc _ _ _,
          show v + 6 - 6 = v + 0 from Nat.add_sub_assoc (by decide : 6 ≤ 6) v] at h
        exact_mod_cast h
      have s7 : (b (v + 35) : ℤ) = b (v + 7) + dv (v + 1) := by
        have h := b_step (v + 7) (le_trans (by decide : 6 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 28 = v + 35 from Nat.add_assoc _ _ _,
          show v + 7 - 6 = v + 1 from Nat.add_sub_assoc (by decide : 6 ≤ 7) v] at h
        exact_mod_cast h
      have s8 : (b (v + 36) : ℤ) = b (v + 8) + dv (v + 2) := by
        have h := b_step (v + 8) (le_trans (by decide : 6 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 28 = v + 36 from Nat.add_assoc _ _ _,
          show v + 8 - 6 = v + 2 from Nat.add_sub_assoc (by decide : 6 ≤ 8) v] at h
        exact_mod_cast h
      have s9 : (b (v + 37) : ℤ) = b (v + 9) + dv (v + 3) := by
        have h := b_step (v + 9) (le_trans (by decide : 6 ≤ 9) (Nat.le_add_left _ v))
        rw [show v + 9 + 28 = v + 37 from Nat.add_assoc _ _ _,
          show v + 9 - 6 = v + 3 from Nat.add_sub_assoc (by decide : 6 ≤ 9) v] at h
        exact_mod_cast h
      have s13 : (b (v + 41) : ℤ) = b (v + 13) + dv (v + 7) := by
        have h := b_step (v + 13) (le_trans (by decide : 6 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 28 = v + 41 from Nat.add_assoc _ _ _,
          show v + 13 - 6 = v + 7 from Nat.add_sub_assoc (by decide : 6 ≤ 13) v] at h
        exact_mod_cast h
      have s14 : (b (v + 42) : ℤ) = b (v + 14) + dv (v + 8) := by
        have h := b_step (v + 14) (le_trans (by decide : 6 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 28 = v + 42 from Nat.add_assoc _ _ _,
          show v + 14 - 6 = v + 8 from Nat.add_sub_assoc (by decide : 6 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 43) : ℤ) = b (v + 15) + dv (v + 9) := by
        have h := b_step (v + 15) (le_trans (by decide : 6 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 28 = v + 43 from Nat.add_assoc _ _ _,
          show v + 15 - 6 = v + 9 from Nat.add_sub_assoc (by decide : 6 ≤ 15) v] at h
        exact_mod_cast h
      have s16 : (b (v + 44) : ℤ) = b (v + 16) + dv (v + 10) := by
        have h := b_step (v + 16) (le_trans (by decide : 6 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 28 = v + 44 from Nat.add_assoc _ _ _,
          show v + 16 - 6 = v + 10 from Nat.add_sub_assoc (by decide : 6 ≤ 16) v] at h
        exact_mod_cast h
      show (b (v + 44) : ℤ) = b (v + 43) - b (v + 42) + b (v + 41) + b (v + 37) - b (v + 36) + b (v + 35) - b (v + 34)
      linear_combination s16 - (1) * s15 - (-1) * s14 - (1) * s13 - (1) * s9 - (-1) * s8 - (1) * s7 - (-1) * s6 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 15 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) + a (n - 7) - a (n - 8) + a (n - 9) - a (n - 10) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 16 := ⟨n - 16, by omega⟩
  rw [show q + 16 - 1 = q + 15 from Nat.add_sub_assoc (by decide : 1 ≤ 16) q, show q + 16 - 2 = q + 14 from Nat.add_sub_assoc (by decide : 2 ≤ 16) q, show q + 16 - 3 = q + 13 from Nat.add_sub_assoc (by decide : 3 ≤ 16) q, show q + 16 - 7 = q + 9 from Nat.add_sub_assoc (by decide : 7 ≤ 16) q, show q + 16 - 8 = q + 8 from Nat.add_sub_assoc (by decide : 8 ≤ 16) q, show q + 16 - 9 = q + 7 from Nat.add_sub_assoc (by decide : 9 ≤ 16) q, show q + 16 - 10 = q + 6 from Nat.add_sub_assoc (by decide : 10 ≤ 16) q]
  simp only [a_eq_b]
  exact b_recur q

/-- b (n - k) for k ≤ n, and [n = j]: the shapes of the coefficients of the g.f. -/
def bk (n k : ℕ) : ℕ := cond (Nat.ble k n) (b (Nat.sub n k)) 0

def ind (n j : ℕ) : ℕ := cond (Nat.beq n j) 1 0

theorem cast_bk (n k : ℕ) : ((bk n k : ℕ) : ℚ) = if k ≤ n then ((b (n - k) : ℕ) : ℚ) else 0 := by
  rw [bk]
  by_cases h : k ≤ n
  · rw [if_pos h, Nat.ble_eq_true_of_le h]
    rfl
  · rw [if_neg h]
    cases hb : Nat.ble k n
    · simp
    · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem cast_ind (n j : ℕ) : ((ind n j : ℕ) : ℚ) = if n = j then 1 else 0 := by
  rw [ind]
  by_cases h : n = j
  · subst h
    rw [Nat.beq_refl, if_pos rfl]
    simp
  · rw [if_neg h, beq_ff _ _ h]
    simp

/-- The coefficients of A * DEN and NUM agree below 16, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (bk n 2)) (bk n 8)) (bk n 10)) (ind n 10)) (Nat.mul 2 (ind n 13))) (ind n 15)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 1) (bk n 3)) (bk n 7)) (bk n 9)) (ind n 0)) (Nat.mul 2 (ind n 1))) (Nat.mul 6 (ind n 2))) (Nat.mul 5 (ind n 3))) (Nat.mul 6 (ind n 4))) (Nat.mul 10 (ind n 5))) (Nat.mul 6 (ind n 6))) (Nat.mul 7 (ind n 7))) (Nat.mul 4 (ind n 8))) (Nat.mul 6 (ind n 9))) (ind n 11)) (ind n 12)) (ind n 14)

def gfK : PLift ((allR 16 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 16, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 16) :
    1 * (b (n) : ℚ) - 1 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 1 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 1 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) - 1 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) + 1 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 1 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 1 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 2 + (if n = 2 then (1 : ℚ) else 0) * 6 + (if n = 3 then (1 : ℚ) else 0) * 5 + (if n = 4 then (1 : ℚ) else 0) * 6 + (if n = 5 then (1 : ℚ) else 0) * 10 + (if n = 6 then (1 : ℚ) else 0) * 6 + (if n = 7 then (1 : ℚ) else 0) * 7 + (if n = 8 then (1 : ℚ) else 0) * 4 + (if n = 9 then (1 : ℚ) else 0) * 6 - (if n = 10 then (1 : ℚ) else 0) * 1 + (if n = 11 then (1 : ℚ) else 0) * 1 + (if n = 12 then (1 : ℚ) else 0) * 1 - (if n = 13 then (1 : ℚ) else 0) * 2 + (if n = 14 then (1 : ℚ) else 0) * 1 - (if n = 15 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 16 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 16) : ℚ) - 1 * (if 1 ≤ q + 16 then (b (q + 16 - 1) : ℚ) else 0) + 1 * (if 2 ≤ q + 16 then (b (q + 16 - 2) : ℚ) else 0) - 1 * (if 3 ≤ q + 16 then (b (q + 16 - 3) : ℚ) else 0) - 1 * (if 7 ≤ q + 16 then (b (q + 16 - 7) : ℚ) else 0) + 1 * (if 8 ≤ q + 16 then (b (q + 16 - 8) : ℚ) else 0) - 1 * (if 9 ≤ q + 16 then (b (q + 16 - 9) : ℚ) else 0) + 1 * (if 10 ≤ q + 16 then (b (q + 16 - 10) : ℚ) else 0) =
      (if q + 16 = 0 then (1 : ℚ) else 0) * 1 + (if q + 16 = 1 then (1 : ℚ) else 0) * 2 + (if q + 16 = 2 then (1 : ℚ) else 0) * 6 + (if q + 16 = 3 then (1 : ℚ) else 0) * 5 + (if q + 16 = 4 then (1 : ℚ) else 0) * 6 + (if q + 16 = 5 then (1 : ℚ) else 0) * 10 + (if q + 16 = 6 then (1 : ℚ) else 0) * 6 + (if q + 16 = 7 then (1 : ℚ) else 0) * 7 + (if q + 16 = 8 then (1 : ℚ) else 0) * 4 + (if q + 16 = 9 then (1 : ℚ) else 0) * 6 - (if q + 16 = 10 then (1 : ℚ) else 0) * 1 + (if q + 16 = 11 then (1 : ℚ) else 0) * 1 + (if q + 16 = 12 then (1 : ℚ) else 0) * 1 - (if q + 16 = 13 then (1 : ℚ) else 0) * 2 + (if q + 16 = 14 then (1 : ℚ) else 0) * 1 - (if q + 16 = 15 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 16) : ℤ) = b (q + 15) - b (q + 14) + b (q + 13) + b (q + 9) - b (q + 8) + b (q + 7) - b (q + 6) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 16 - 1 = q + 15 from Nat.add_sub_assoc (by decide : 1 ≤ 16) q, show q + 16 - 2 = q + 14 from Nat.add_sub_assoc (by decide : 2 ≤ 16) q, show q + 16 - 3 = q + 13 from Nat.add_sub_assoc (by decide : 3 ≤ 16) q, show q + 16 - 7 = q + 9 from Nat.add_sub_assoc (by decide : 7 ≤ 16) q, show q + 16 - 8 = q + 8 from Nat.add_sub_assoc (by decide : 8 ≤ 16) q, show q + 16 - 9 = q + 7 from Nat.add_sub_assoc (by decide : 9 ≤ 16) q, show q + 16 - 10 = q + 6 from Nat.add_sub_assoc (by decide : 10 ≤ 16) q, show 1 ≤ q + 16 from le_trans (by decide : 1 ≤ 16) (Nat.le_add_left 16 q), show 2 ≤ q + 16 from le_trans (by decide : 2 ≤ 16) (Nat.le_add_left 16 q), show 3 ≤ q + 16 from le_trans (by decide : 3 ≤ 16) (Nat.le_add_left 16 q), show 7 ≤ q + 16 from le_trans (by decide : 7 ≤ 16) (Nat.le_add_left 16 q), show 8 ≤ q + 16 from le_trans (by decide : 8 ≤ 16) (Nat.le_add_left 16 q), show 9 ≤ q + 16 from le_trans (by decide : 9 ≤ 16) (Nat.le_add_left 16 q), show 10 ≤ q + 16 from le_trans (by decide : 10 ≤ 16) (Nat.le_add_left 16 q), show ¬ q + 16 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 16) (Nat.le_add_left 16 q)), show ¬ q + 16 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 16) (Nat.le_add_left 16 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * (X ^ 10 - X ^ 9 + X ^ 8 - X ^ 7 - X ^ 3 + X ^ 2 - X + 1) = C 1 * A - C 1 * (A * X ^ 1) + C 1 * (A * X ^ 2) - C 1 * (A * X ^ 3) - C 1 * (A * X ^ 7) + C 1 * (A * X ^ 8) - C 1 * (A * X ^ 9) + C 1 * (A * X ^ 10) := by
  simp only [map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (-X ^ 15 + X ^ 14 - 2 * X ^ 13 + X ^ 12 + X ^ 11 - X ^ 10 + 6 * X ^ 9 + 4 * X ^ 8 + 7 * X ^ 7 + 6 * X ^ 6 + 10 * X ^ 5 + 6 * X ^ 4 + 5 * X ^ 3 + 6 * X ^ 2 + 2 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 2 + X ^ 2 * C 6 + X ^ 3 * C 5 + X ^ 4 * C 6 + X ^ 5 * C 10 + X ^ 6 * C 6 + X ^ 7 * C 7 + X ^ 8 * C 4 + X ^ 9 * C 6 - X ^ 10 * C 1 + X ^ 11 * C 1 + X ^ 12 * C 1 - X ^ 13 * C 2 + X ^ 14 * C 1 - X ^ 15 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - X ^ 9 + X ^ 8 - X ^ 7 - X ^ 3 + X ^ 2 - X + 1) =
      -X ^ 15 + X ^ 14 - 2 * X ^ 13 + X ^ 12 + X ^ 11 - X ^ 10 + 6 * X ^ 9 + 4 * X ^ 8 + 7 * X ^ 7 + 6 * X ^ 6 + 10 * X ^ 5 + 6 * X ^ 4 + 5 * X ^ 3 + 6 * X ^ 2 + 2 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 16 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 16 := ⟨n - 16, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - X ^ 9 + X ^ 8 - X ^ 7 - X ^ 3 + X ^ 2 - X + 1) =
      -X ^ 15 + X ^ 14 - 2 * X ^ 13 + X ^ 12 + X ^ 11 - X ^ 10 + 6 * X ^ 9 + 4 * X ^ 8 + 7 * X ^ 7 + 6 * X ^ 6 + 10 * X ^ 5 + 6 * X ^ 4 + 5 * X ^ 3 + 6 * X ^ 2 + 2 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 15 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) + a (n - 7) - a (n - 8) + a (n - 9) - a (n - 10) := Count.recur

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - X ^ 9 + X ^ 8 - X ^ 7 - X ^ 3 + X ^ 2 - X + 1) =
      -X ^ 15 + X ^ 14 - 2 * X ^ 13 + X ^ 12 + X ^ 11 - X ^ 10 + 6 * X ^ 9 + 4 * X ^ 8 + 7 * X ^ 7 + 6 * X ^ 6 + 10 * X ^ 5 + 6 * X ^ 4 + 5 * X ^ 3 + 6 * X ^ 2 + 2 * X + 1 ∧
    ∀ n : ℕ, 15 < n → (a n : ℤ) = a (n - 1) - a (n - 2) + a (n - 3) + a (n - 7) - a (n - 8) + a (n - 9) - a (n - 10) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a310279

theorem OMA.solution : type_of% @OMA.S_oeis_a310279.main :=
  OMA.S_oeis_a310279.conjecture
