import OMAStatements.S_oeis_a313161

namespace OMA.S_oeis_a313161






/-- The vertex of class s in the cell (x, y) of the translation lattice is (x, y, s). -/
abbrev V := ℤ × ℤ × Fin 20

/-- Field k of the B-bit fields packed in the natural number T, as stored. The table accessors call
the kernel's natural number primitives directly: through the operators' type-class instances the
kernel decisions take more memory. -/
def tgetN (T B k : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul B k)) (Nat.pow 2 B)

/-- Field k of the B-bit fields packed in T, each stored as value + off. -/
def tget (T B off k : ℕ) : ℤ := Int.subNatNat (tgetN T B k) off

def CcT (s : ℕ) : ℕ :=
  match s with
  | 0 => 646229971806499424817
  | 1 => 646231134025722381840
  | 2 => 684314734658523218448
  | 3 => 608185887727899098574
  | 4 => 608184725508676141551
  | 5 => 570101124875875304975
  | 6 => 608147534492433171984
  | 7 => 609376000212207091150
  | 8 => 647458437526272294383
  | 9 => 571293561798630259117
  | 10 => 573748167700219505995
  | 11 => 649876979446471535981
  | 12 => 647459599745496299982
  | 13 => 611794541032893656428
  | 14 => 609377162431431096749
  | 15 => 685542001875189414351
  | 16 => 610604464832469381484
  | 17 => 609414353447673017740
  | 18 => 685543164094413419950
  | 19 => 648686866962163544461
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 14) : ℤ := tget 495126361632540212685 5 16 i.val

def Bc (i : Fin 14) : ℤ := tget 614174729717625922892 5 16 i.val

def Cc (s : Fin 20) (i : Fin 14) : ℤ := tget (CcT s.val) 5 16 i.val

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
def R0N (s : Fin 20) : ℕ := tgetN 653041801195121700769524954773 5 s.val

def R0c (s : Fin 20) : ℤ := (R0N s : ℤ)

/-- The pairs (class s, potential t) and the classes whose rule, far, side and near checks are made;
here all of them. -/
def repB (s : Fin 20) (t : Fin 14) : Bool := decide (tgetN 1942668892225729070919461906823518906642406839052139521251812409738904285205208498175 1 (s.val * 14 + t.val) = 1)

def repC (s : Fin 20) : Bool := decide (tgetN 1048575 1 s.val = 1)

/-- The change of the potential j along the edge e. -/
def dl (e : Fin 20 × Fin 20 × ℤ × ℤ) (j : Fin 14) : ℤ := Ac j * e.2.2.1 + Bc j * e.2.2.2 + Cc e.2.1 j - Cc e.1 j

/-- Along an edge e the potential j changes by dl e j. -/
theorem shift (x y : ℤ) (e : Fin 20 × Fin 20 × ℤ × ℤ) (j : Fin 14) :
    pot (x + e.2.2.1, y + e.2.2.2, e.2.1) j = pot (x, y, e.1) j + dl e j := by
  simp only [pot, dl]
  ring

theorem pair_of {a f b : ℤ} (hl : a ≤ f) (hf : f = b) : a ≤ b + 0 := by omega

theorem bound_of {r f b : ℤ} (hr : r < f) (hf : f = b) : r + 1 ≤ b := by omega

theorem not_pair2 {a b : ℤ} (h : ¬ a ≤ b + (-2)) : b ≤ a + 1 := by omega

/-- Three facts pot a_k ≤ pot b_k + t_k and a bound r ≤ pot i0 at (x, y, s), with multipliers
whose x and y parts cancel and whose constants add up to a positive number, cannot hold together. -/
theorem farkas (x y : ℤ) (s : Fin 20) (a1 b1 a2 b2 a3 b3 i0 : Fin 14) (t1 t2 t3 r l1 l2 l3 l0 : ℤ)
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
  ⟨(tget 21995481586786414843246398983328174204053829043413033046347499962829 4 0 (t.val * 4 + k.val)).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 14) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 14) : Bool := decide (tget 5289 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 14) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 14 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 14) (f : ℕ) : ℤ := tget 604366744233595572729060694692512307151863123842979054023256880907995449979174547631796718132662213138867835003280223440317268524893095215002651451189773901467376565740262148542641829904387804569517476610254818445490694919767313441889478629636378586091977265027820844349765343208913736823246659028564352033633697505251831514037777296589670663713252829158535815025533005330587566884421018564857104979105400859847813348060042668321856274764327342577627494797180847730884359451756403205697577889335339427901287348354251220483444410578377546478012221640451292243685733832786565778156989900092259236298879651308941872345388473531197366700740443192701984784731562665453728100190022709353171419367169138750584446861637543502314820106526307293199744438448298323333308159188301974616049713017686135701741608753460472237635972045896699338444819490872647208138824378547661140806636394601208952485370112525862754966716309109402358497238657689916343526752537669225297871356417996315287971535729088892019798279102564373171052951405572966480220839021030540000711930127512807142848246629223813234378664032181857239381303304711920962902395543679878284532499481679453406530298462522637421810729527276519829569174526562697717828727898545786002078461884938337616316411292492347288967406544958473327829487002666472628905935710001616747627460550512896663552360301001611161201260668925021987627366250363328217157759976560659836077188964795048025025434548282023398418965806569664705530230407770171862779062089820018874353731771473065548728001485542107526103548555715632758723786331705497575828214346301516315202736862649277929699730564175038017480552918174311299149986185926727704052405733350617178084058214242977215926572936967222257804407926669227419870340845568708229203841667600452226329237152003163327057445324451865081046995468237534735022075054043874252902456804994241063322317041845802169051312551185400731483158621142721121468736454078711536587606178331599818465625158347721129519021632926559775873723084780235930943635299259285847063141469373056536970537963868978630233867408487475632169543703027407056207686141810461341398972115857241716049557993672264583118404644448588297330302617281747103961283214355074574820576227729290290487099271044195006146071669473682292745194039708350080742294163374131528006467795639745633817536991535614151524193844919003180148939321584745257892064622257439270569564800844090535640886994973658605690222387323983582263907483380986493673039514291953575996691587136 7 64 ((t.val * 14 + j.val) * 6 + f)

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
def farC (s : Fin 20) (t j : Fin 14) : Bool :=
  decide (0 < fd t j 2 * (Cc s (fk1 t j) - Cc s t - 0) + fd t j 3 * (Cc s (fk2 t j) - Cc s t - 0) +
    fd t j 5 * (Cc s t - Cc s j - 1) + fd t j 4 * (R0c s + 1 - Cc s t))

/-- The far certificates of the maximal potential t are valid. -/
def farsOK (t : Fin 14) : Bool :=
  (List.finRange 14).all fun j => !nonadj t j || (farXY t j && (List.finRange 20).all fun s => !repB s t || farC s t j)

/-- Beyond F = R0c s, a potential that is not a neighbor of a maximal potential t has slack at least 2. -/
theorem far (s : Fin 20) (t j : Fin 14) (hxy : farXY t j = true) (hc0 : farC s t j = true) (x y : ℤ)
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
def sd (t : Fin 14) (i f : ℕ) : ℤ := tget 27302482936694811924843156683771297352639317302937978084327710372032576891583070685090615546523168518428173238879341340969870187859969038717399687126046080333782175543086650861201850643923566593512696937083429993760396575547730542663484349231522699442618366145709258072131151427313738215685277502922017065708190945973195083799899607763140712890900968735423748714946834730139160858633177722822641575854494019920354845130824839631886758618979505472166112089508120179971905568190244305251406949302765672900640 6 32 ((t.val * 4 + i) * 5 + f)

def sk (t : Fin 14) (i : ℕ) : Fin 14 := ⟨(sd t i 0).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

def sideXY (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 ≤ sd t i 1 ∧ 0 ≤ sd t i 2 ∧ 0 ≤ sd t i 3 ∧ 0 ≤ sd t i 4 ∧
    sd t i 1 * (Ac (sk t i) - Ac t) + sd t i 2 * (Ac t - Ac (nb t kl)) + sd t i 3 * (Ac t - Ac (nb t kr)) -
      sd t i 4 * Ac t = 0 ∧
    sd t i 1 * (Bc (sk t i) - Bc t) + sd t i 2 * (Bc t - Bc (nb t kl)) + sd t i 3 * (Bc t - Bc (nb t kr)) -
      sd t i 4 * Bc t = 0)

def sideC (s : Fin 20) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  decide (0 < sd t i 1 * (Cc s (sk t i) - Cc s t - 0) + sd t i 2 * (Cc s t - Cc s (nb t kl) - 1) +
    sd t i 3 * (Cc s t - Cc s (nb t kr) - 1) + sd t i 4 * (R0c s + 1 - Cc s t))

def sideOK (t : Fin 14) (kl kr : Fin 4) (i : ℕ) : Bool :=
  !(real t kl && real t kr) || (sideXY t kl kr i && (List.finRange 20).all fun s => !repB s t || sideC s t kl kr i)

/-- All side certificates are valid. -/
def sidesOK : Bool :=
  (List.finRange 14).all fun t =>
    !facetB t || (sideOK t 0 2 0 && sideOK t 0 3 1 && sideOK t 1 2 2 && sideOK t 1 3 3)

/-- Beyond F = R0c s, a facet t has no slot on each side within 1 of it. -/
theorem side (s : Fin 20) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) (hxy : sideXY t kl kr i = true)
    (hc0 : sideC s t kl kr i = true) (x y : ℤ) (hL : pot (x, y, s) t ≤ pot (x, y, s) (nb t kl) + 1)
    (hR : pot (x, y, s) t ≤ pot (x, y, s) (nb t kr) + 1) (h : F (x, y, s) = pot (x, y, s) t)
    (hF : R0c s < F (x, y, s)) : False := by
  have q := of_decide_eq_true hxy
  exact farkas x y s (sk t i) t t (nb t kl) t (nb t kr) t 0 1 1 (R0c s + 1) (sd t i 1) (sd t i 2) (sd t i 3)
    (sd t i 4) ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2, of_decide_eq_true hc0⟩
    (pair_of (le_F _ _) h) hL hR (bound_of hF h)

/-- The edges of E by position p: source and target class, cell offset, and the potential changes dl
(entry p * 14 + j). -/
def srcv (p : ℕ) : ℕ := tgetN 1913329660608696724676453423587383730668029622275763729006299090345762908187223120668807141314246769863347096620546279234470866730160498229116928 5 p

def tgtv (p : ℕ) : ℕ := tgetN 1806033934260862902836220980282579378047645332778460969902779811033433451233873823334907627456647705849492899900483471894626166391147489469470881 5 p

def tgtF (p : ℕ) : Fin 20 := ⟨tgtv p % 20, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 21014400956776753871446421962268265791287850512781670104000533253027471485106012202764558773386021881229356554549368 4 8 p

def dyv (p : ℕ) : ℤ := tget 21014403304743722246548821386743260696165556705729665241626575892015222624448878074613112368010566625632757240789128 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 14) : ℕ := tgetN 12947670240498335609461050034357482459751371423740299216596592346013844813513153033332991909896344489583464632705452690772500400378753777699983808694097579629392902707363906340211521731040055260944065824610989900025438413343583004414783205980082216491716968183148852338395205925007261565504226382814540066864937888232540689861587179822831947120818466201327919123145783004150077104666125681271421139848364966004755768586287519098609869561104206803759755261992734280254741742840045440586911768970769597444336648514729070382442617619187173686527618868602736160883527361270836145867256986355643110282674424757406943318575268294167729487212551118858187956355134179285889801947130583287612851340600387821431037183146458768945562565169078884616111951225157332566083720685524593493366007720697062597637426361708986829447318116758831024203148823759729298738980902181056196410472637997727881624058500735087250135491435157684036850777569207079540384632963821849028999065037620928973493564159403799171796638047652129008780488195487019793739221154405524146730755679655672705298815897364011429230116433276449035607979054538424887664879043744567626020510842160109312288565161873972380784578441598541876217728168086928922876413399703859619463474173612571029037338343841656602324735234088925482551157118499384285900723412920742293820873509601132675610720347088822832466965601501221716457153297962505412624574279414926743951012067124003147393933188413701363741206183030070895036620307083466386620810296162120043134264934422350694681077496543501124788004514352098691805275254618556722266298710577859649351381760865175483483252113321457527 4 (p * 14 + j.val)

def dlv (p : ℕ) (j : Fin 14) : ℤ := (dlvN p j : ℤ) - 8

/-- The edge tables agree with the edges of a list l from position p on, every edge moves, and every
potential changes by at most one along every edge. -/
def dlOKl : List (Fin 20 × Fin 20 × ℤ × ℤ) → ℕ → Bool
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

/-- Descent rules beyond F = R0c s, one word of 36 bits per class s, potential t and admissible
pattern (c0, c1, c2, c3), at position POFF t + (the rank of the pattern among the admissible patterns
of t): kind 0 names an edge by its position in E; kind 1 is a Farkas certificate: multipliers m1, m2,
m3 of the slot facts of slots k1, k2, k3 (slack ≥ c for a multiplier ≥ 0, slack ≤ c for a negative
multiplier, where c ≤ 1) and l0 ≥ 0 of the bound R0c s + 1 ≤ pot t, whose x and y parts cancel and
whose constants add up to a positive number; kind 2 is a line of slot k1 without lattice points
(modulus l0). Fields from bit 0: kind (2 bits), edge position (7), k1, k2, k3 (2 each), m1, m2, m3
(6 each, stored as value + 32), l0 (3). -/
def ruleT : ℕ := 9702662312313127557873622403420358665303758419133353947507325735131670380015955250026752426556072062246700096413948928640463115352466533538568486608292953172961699914273733559714339823818134331311705204706779391907125171488618107249326962201580840175962477457999219534154603528818308400452855732779451621180513312498984939656446482060951124300233655157069581597604700201273361624166450599082657857263132774829800698593370775044270773144899065156491326984844852518587379674175727282920784143943768522591926594221778312279096644553631188223706163999322540470623056548577918312432545858658432925703039265223823406197008712873772899439123080603650914401081507605432334676553964816819146326666316720048652103116388782836953945027575413955337663584130202187839218876634005456324282340963387905219663190533550609952529723520684888269777955893025252187932023826161488978535558767243736665668683606372788786808079883916552630865993543265453331478331001092995773866647068537135163716035185106880517967815872474396758099264173519316053568781115863866208900175609841858840021724456060392369769935050821492628130581475250922982672694445327534157827668661786131735453256097282727680489993683134683462175995851898433849329098012135035020183669020246685558665627176855263914607887196039903490732438974220156624119954220109074069656835415678460430126685887952784188968088579054413568397558139337695048249964770478086769501175511720512211588044832176635264261754230295891373049342397223242691480477072277678059800100633697321836339309749274036426082382390639367960790136539733320493747547927744529155063133844944829660066674348705329810545322922295359592026338394143696271850853536045436779150095671828996761322438388823929534009549367226293588633438597203822725702499844850817767344271422349994367961076051503226868049702035915905054638869798572848368097723925769514177413614502227374126483504058588061283735462902242571910016229431428364977144361110165852352680570825492795945117656574880909261622299820087011207203861268359184106974580409945213050439884044472675805720598631006575133446347216522466823917019591241274506614680864976121932723655476726217110243752825061433076273512584833276892477558623989687232206912820425893987239908411410087208069501461024077506981830565910085839840466231965689232912732129491058021325805674946286940554193188711334773910821462353895849088265820893011747358781798215361318432470915117098210609273260497668541793431275134820728836502009837061077457919967933927897464634904625158668178775623703120538973351253383339091321753143035954843732598675591653700885381176796840182667567034424899086062529564569384820344012045212306351870847100964263636437633689201928899402150993558201496513933226830647602157158666624344699343763291498926071508559437916162939982432332704769980753250823259334940977062616214139918958163778152086307970821059617431674568838548971324424820425320872150060479724120039877245473527393797529102923475325351154089420394128707090715516219279313534510331579287646597620488451617492493067272691803524282562463632271696651781930683605127926633098280231000124155369394719365351110568089982559510016012649865785518152746526879253180184233714523257394721840310674288233555950084827279995761017755995392287685938045761014125363126586271918211542858599060959529022709800927234900396243611126628867889418641486707861494911029565955471668934244915867609329472901452457006274709006691404355921517888465044274415554250608487801646164558660212881165403181244489974582465825417090005767126203533930300704514666683232283149501080637533092555184638046556827048531179065236147924672152252280469676993199731229665879325422472126665871304762281392308537465200998493637424330537367453047996717793136825059502125414687962942802197530784036387366568509498287470172555503013356412712358506697029760555992499005157379880311016022155511484415932972203599240752858419119783584310700591267849341928087708269721761025003321246223608976863226129087218031184372194271280481492307267440785473479849755766432624430471481738795719092798816441000443513600799174494182729740900021882659218478521387928505215725256016519009040069635683576195276250190539588764087309376815104366352335727116604487233507942768213711461567840808841137473747889855607549734947353517018380006500140897203037305180666525748047518870665383068295696253787482946700948896379390590180714186321291838371166886229247329756353459991218304415258160287221294707722635029002620553309848871810946676841692550341660135819402729666223612084584347644039568109251260634151433486937110475071998285532380644021027847297888457828882879249808055359660581218154810212667757810880479921281882298190487723372367503145250132670025614164306518048484472270861120999316073865081881815794469400609117923381191107672612585931413151974444969283435658849328929242949473606654845418249195891056123424422757635494387580742764471260204194367019895646579462676981097672368800427297150182560747564986319173221345710497185294248576393771581572757468476181613601223098635792917710919900831556992282375643482134411380691283365333479576448102266335754190773228049407060631151711703225565338466777714150614391460081001541879075730081286989313421869660463241547587835754704427349529129382932809741536895468871242641960743590068767079347325712100445929560087580952163204421704990052405392255185477934052288699001080745839052972831768328133191791317974889695644097785867039379104990682858226062066406819974821088059769222265136261036095904698548322699417256004894832378745593575131363884426158180036055280632215784651868878077822707200681321192632170490113520024770302853909708872350415237816141336974716005470344786652434670346778212752521943296933864378637142825705609642299538847874005357016710777281504319624550540343378853968354166984827633881036350831011144171215933214315774795414255839861244327168378217564027369351817755027125080846731865344253175159210335804112774566646729657212687382328463570173435306192306808448086300801300431750151874590257422170681130136768063664257400760322668891946562368316004317649522855912349195933848017756816476963176974401351527049984736058890637730217153522380962491328222071749003713374687387743083799528006654828466467279929695768454040175548277238536083406705215431494682430399158771813840577854200297446359165716403314237738701869569320756759044593247123482738187253852523696892771205643750326196093985177284565772772587464007002655963582505666586843627561414181180578622733456323935195044391367286548963736248107930874817113684503909928685111175583283214252533024713623992167069014190269145176281746444160328008701454793038439929804845694214441273311481008523485223180640865203656264238191696972161178179258189314584405628414829853945858910838402476578848072902410468497443022273416013861845094501634573324909447368927360292839726154665224158883067376749930840603971824497312092014501463111413981047847640867138904302064843993391907163385020797839324817890474508137791897121792349253748905561094556176325174780248197529983819980135472344785290185651049964918378113747976629303754715708691109261499922233870229719795444328905403189371641859984227708898506409642518284456789880433409150288273965823882190694466560724609103752837810822837088391746777211264406492687268725005942437750138642486476960782358185029826086316606066526591405543534537075926909831
def ruleV : ℕ := 6755701589373031577327140129344166188404534872299824240835935344234960394604432035962298719035955656111184956833518602024104413678781414081068131318115398771934468334819747934533010715684512866408219988799308330737328567402198389246981225806321067365692198614236172293803835167688066013125457980531004737205909525322505586491714141855478185418230416823596565622854089694178543391833033365784790712895758227631094036996747868813897653394438826362263981409075582373538690537294947278434542283906979614140061476901002256983119851008943887884372614282667455724122228883999609485770955168264685424427956483891299002318364865680369166843644709504988935126448059930736356235210556621168739240812125983366915582686097106713231131443237068939288776145926088132085853391890718270093273237852360215259969238920148638413599758334441977479055139684983201079951335143358391770084775250035775948433940884520688535162304825983621326953630793807379347113343585785333373126133685357617584053766693429989758165755502841320057243550844150351635525344457524350081615168328181907987241574594346829389821831678996360389174332252657363895291393926692355204721187947776002976994064660395549215972915206359911134920704

def rword (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN ruleV 36 (tgetN ruleT 7 (Nat.add (Nat.mul s.val 174) (Nat.add (tgetN 3358843759544316133653552583543552 8 t.val) (tgetN 87305583187578907323210021642808116784468534029939556330975050532937315040177398902684276921429893915259522667034126499171596990043641226320569027419169198760231880113873025023407913127884012681460823668623415831137492228541645045189924775752338354910829310005854275065317601039903024667794766496020546879761054682198654833110388842820865688705483143970665087012800935413980754234775394834688903316724466131930348087363516829717872505777811299129048666481852088963566560729456935502913441611548098388615443557348951246716198450710016201740317698657039062432370327259661759195918015341614435643896921472026344797151873459577366177144617963318071753077552399731657938933173525770480526744375791206130665327856271205013024912059425747782920598702326160964104477161920072931208090014407823911082021525177430120163832752376257819111552224838723600983038377561349861148191128257237809105608343524863404679337400431029274532167714389177978597354697729970350968969913196250594521654494875769565087846630520341242821501381607372517101951019745972156415303523870808070961014072203931439890561139213367912562083024151648962501677439886122589424005386035622204357937796534906647651601497256334791811018163973229478392724220781276950819834701919487635653648624810569104575918754079154644230720877753477514229590591263850137880500874700188363200827952004495694827596896269298702294026918894139101499207084239215289839696227443306763458527115005477835791013646501273373160907971175812754182528020959943725127241405959164748113563671167392941843636181858323992551152112982045406234410772660612632199965905511206067876954893331726336 5
    (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul t.val 81) c0) (Nat.mul 3 c1)) (Nat.mul 9 c2)) (Nat.mul 27 c3))))))

/-- The field of B bits from bit o of the word w. -/
def fld (w o B : ℕ) : ℕ := Nat.mod (Nat.shiftRight w o) (Nat.pow 2 B)

def rk (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 0 2

def re (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ := fld (rword s t c0 c1 c2 c3) 2 7

def rsl (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (i : ℕ) : Fin 4 :=
  ⟨fld (rword s t c0 c1 c2 c3) (Nat.add 9 (Nat.mul 2 i)) 2 % 4, Nat.mod_lt _ (by norm_num)⟩

def rm (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (i : ℕ) : ℤ := Int.subNatNat (fld (rword s t c0 c1 c2 c3) (Nat.add 15 (Nat.mul 6 i)) 6) 32

def rl0 (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℤ := Int.ofNat (fld (rword s t c0 c1 c2 c3) 33 3)

/-- The class of slot k in the pattern (c0, c1, c2, c3). -/
def cv (c0 c1 c2 c3 : ℕ) (k : Fin 4) : ℕ := if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else c3

/-- The slack of the slot k below t in x and y, and its constant: pot t - pot (nb t k) at (x, y, s)
is dA t k * x + dB t k * y + dC s t k. -/
def dA (t : Fin 14) (k : Fin 4) : ℤ := Ac t - Ac (nb t k)

def dB (t : Fin 14) (k : Fin 4) : ℤ := Bc t - Bc (nb t k)

def dC (s : Fin 20) (t : Fin 14) (k : Fin 4) : ℤ := Cc s t - Cc s (nb t k)

/-- Kind 0: the edge at position re descends from class s for this pattern. -/
def ok0 (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  Nat.blt (re s t c0 c1 c2 c3) 96 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 0)) 1) (Nat.add c0 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 1)) 1) (Nat.add c1 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 2)) 1) (Nat.add c2 8) &&
    Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) (nb t 3)) 1) (Nat.add c3 8)

/-- Kind 1: the Farkas certificate over the slot facts and the bound is valid. -/
def ok1 (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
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
def ok2 (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  decide (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) ≤ 1 ∧ rl0 s t c0 c1 c2 c3 ∣ dA t (rsl s t c0 c1 c2 c3 0) ∧ rl0 s t c0 c1 c2 c3 ∣ dB t (rsl s t c0 c1 c2 c3 0) ∧
    ¬ rl0 s t c0 c1 c2 c3 ∣ (cv c0 c1 c2 c3 (rsl s t c0 c1 c2 c3 0) : ℤ) - dC s t (rsl s t c0 c1 c2 c3 0))

def ruleOK (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : Bool :=
  if rk s t c0 c1 c2 c3 = 0 then ok0 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 1 then ok1 s t c0 c1 c2 c3 else if rk s t c0 c1 c2 c3 = 2 then ok2 s t c0 c1 c2 c3 else false

/-- Every pattern of slack classes that can occur at the maximal potential t has a valid rule. -/
def rulesOK (t : Fin 14) : Bool :=
  (List.range 3).all fun c0 => (List.range 3).all fun c1 => (List.range 3).all fun c2 => (List.range 3).all fun c3 =>
    !adm t c0 c1 c2 c3 || (List.finRange 20).all fun s => !repB s t || ruleOK s t c0 c1 c2 c3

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

theorem far_ok (s : Fin 20) (t j : Fin 14) (hrep : repB s t = true) (hjt : j ≠ t) (hjn : ∀ k, j ≠ nb t k) :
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

theorem side_ok (s : Fin 20) (t : Fin 14) (kl kr : Fin 4) (i : ℕ) (hrep : repB s t = true) (hsp : facetB t = true)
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

theorem rule_ok (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) (hrep : repB s t = true) (h0 : c0 < 3) (h1 : c1 < 3) (h2 : c2 < 3) (h3 : c3 < 3)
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

theorem dlOKl_spec : ∀ (l : List (Fin 20 × Fin 20 × ℤ × ℤ)) (p : ℕ), dlOKl l p = true →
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

theorem adj_of_mem (e : Fin 20 × Fin 20 × ℤ × ℤ) (he : e ∈ E) (x y : ℤ) :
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
theorem farkas_slot (x y : ℤ) (s : Fin 20) (t : Fin 14) (k1 k2 k3 : Fin 4) (c1 c2 c3 m1 m2 m3 l0 : ℤ)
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
theorem far_step (s : Fin 20) (t : Fin 14) (x y : ℤ) (h : F (x, y, s) = pot (x, y, s) t)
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
theorem farkas_ub (x y : ℤ) (s : Fin 20) (a1 a2 a3 : Fin 14) (t l1 l2 l3 px py q lq : ℤ)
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
def BXn (s : Fin 20) : ℕ := tgetN 806063854015180087 3 s.val

def BYn (s : Fin 20) : ℕ := tgetN 329687628813771858 3 s.val

theorem nb_c0 : ∀ s : Fin 20, 0 < 1 * (Cc s 13 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 3 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 20, 0 < 1 * (Cc s 13 - (8)) + 0 * (Cc s 0 - (8)) + 0 * (Cc s 0 - (8)) + 3 * (4) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 20, 0 < 1 * (Cc s 6 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 3 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 20, 0 < 1 * (Cc s 6 - (8)) + 0 * (Cc s 0 - (8)) + 0 * (Cc s 0 - (8)) + 3 * (4) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 20, 0 < 1 * (Cc s 3 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 8 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 20, 0 < 1 * (Cc s 3 - (8)) + 0 * (Cc s 0 - (8)) + 0 * (Cc s 0 - (8)) + 8 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 20, 0 < 1 * (Cc s 10 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 8 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 20, 0 < 1 * (Cc s 10 - (8)) + 0 * (Cc s 0 - (8)) + 0 * (Cc s 0 - (8)) + 8 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 20, 0 < 3 * (Cc s 6 - (-1)) + 3 * (Cc s 13 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 20) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 13 0 0 (R0c s) 1 0 0 (1) (0) ((BXn s : ℤ) + 1) 3 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 0 0 (R0c s) 1 0 0 (-1) (0) ((BXn s : ℤ) + 1) 3 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 0 0 (R0c s) 1 0 0 (0) (1) ((BYn s : ℤ) + 1) 8 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 10 0 0 (R0c s) 1 0 0 (0) (-1) ((BYn s : ℤ) + 1) 8 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 8 lies in the cells |x| ≤ 3, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 20) (hF : F (x, y, s) ≤ 8) :
    -3 ≤ x ∧ x ≤ 3 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 13 0 0 (8) 1 0 0 (1) (0) (4) 3 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 0 0 (8) 1 0 0 (-1) (0) (4) 3 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 0 0 (8) 1 0 0 (0) (1) (2) 8 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 10 0 0 (8) 1 0 0 (0) (-1) (2) 8 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 6 13 0 (-1) 3 3 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 1), 0),
    ((0, 0, 0), 1),
    ((0, 0, 2), 1),
    ((0, 0, 4), 1),
    (((-1), (-1), 10), 2),
    (((-1), 0, 3), 2),
    ((0, 0, 3), 2),
    ((0, 0, 8), 2),
    (((-1), (-1), 16), 3),
    ((0, 0, 12), 3),
    ((1, 0, 2), 3),
    (((-1), (-1), 17), 4),
    (((-1), (-1), 14), 5),
    (((-1), (-1), 7), 6)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide ((-1) ≤ x ∧ x ≤ 1 ∧ (-1) ≤ y ∧ y ≤ 0)

/-- The distance formula: the value listed in O, and the largest potential off O. -/
def fv (v : V) : ℤ :=
  if obox v.1 v.2.1 then ((O.find? fun o => decide (o.1 = v)).map Prod.snd).getD (F v) else F v

theorem fv_out (x y : ℤ) (s : Fin 20) (h : ¬ obox x y = true) : fv (x, y, s) = F (x, y, s) := by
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

/-- The vertex o of O has F and fv below 8 and fv nonnegative, and fv changes by at most one
along the edges at o. -/
def OokB (o : V × ℤ) : Bool :=
  decide (F o.1 < 8 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 8) && E.all fun e =>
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

def Ook8_dec : PLift (Ook 8 = true) := ⟨by
  decide +kernel⟩

def Ook9_dec : PLift (Ook 9 = true) := ⟨by
  decide +kernel⟩

def Ook10_dec : PLift (Ook 10 = true) := ⟨by
  decide +kernel⟩

def Ook11_dec : PLift (Ook 11 = true) := ⟨by
  decide +kernel⟩

def Ook12_dec : PLift (Ook 12 = true) := ⟨by
  decide +kernel⟩

def Ook13_dec : PLift (Ook 13 = true) := ⟨by
  decide +kernel⟩

theorem Ook_all (k : Fin 14) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down, Ook1_dec.down, Ook2_dec.down, Ook3_dec.down, Ook4_dec.down, Ook5_dec.down, Ook6_dec.down, Ook7_dec.down, Ook8_dec.down, Ook9_dec.down, Ook10_dec.down, Ook11_dec.down, Ook12_dec.down, Ook13_dec.down]

theorem O_len : O.length = 14 := by
  decide +kernel

/-- The vertices of O have F and fv below 8 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
theorem O_ok : ∀ o ∈ O, F o.1 < 8 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 8 ∧ ∀ e ∈ E,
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

def R0c_ge_dec : PLift (∀ s, 8 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 8 ≤ R0c s := R0c_ge_dec.down

/-- The near check computes the potentials as differences of natural numbers: at the cell (a, b) of
the near box of class s, pot = potP - potQ. -/
def apN (i : Fin 14) : ℕ := tgetN 78168326144 4 i.val

def amN (i : Fin 14) : ℕ := tgetN 14390408184332579 4 i.val

def bpN (i : Fin 14) : ℕ := tgetN 1240756996014080 4 i.val

def bmN (i : Fin 14) : ℕ := tgetN 4622180 4 i.val

def kpN (s : Fin 20) (i : Fin 14) : ℕ := tgetN 14079388466302160168147860469371314531795688329983285777752241832492806870148699718549624882126127190692180687777022109367858400618820583800036759345117602239722537027682150237121808143811237723187090696630087396696498283546492345150264137644000832000344201057197283050052028392390008412100280126578265352388362619698555578317302606028065546491034647795396976232553460907324647049532828888294730911336743144808009179914110 5 (Nat.add (Nat.mul s.val 14) i.val)

def kmN (s : Fin 20) (i : Fin 14) : ℕ := tgetN 302284369664088678360130912009989268387598201490997295134960788097653740833164788637240460421962038005338958298442461497984650101829685971354991637628964583458680656145092151221286022404203325009709093009837793381269540077386612664700402514089777687232508412087554854561124916121970148145177877957311896062076115755153756054546562951059732657126381703602875073236494220002160396514016135566627226610069373960789688320 5 (Nat.add (Nat.mul s.val 14) i.val)

def pqOK : Bool :=
  (List.finRange 14).all fun i => decide ((apN i : ℤ) - amN i = Ac i ∧ (bpN i : ℤ) - bmN i = Bc i) &&
    (List.finRange 20).all fun s => decide ((kpN s i : ℤ) - kmN s i = Cc s i - Ac i * BXn s - Bc i * BYn s)

def pq_ok_dec : PLift (pqOK = true) := ⟨by
  decide +kernel⟩

theorem pq_ok : pqOK = true := pq_ok_dec.down

def potP (s : Fin 20) (a b : ℕ) (i : Fin 14) : ℕ :=
  Nat.add (Nat.add (Nat.mul (apN i) a) (Nat.mul (bpN i) b)) (kpN s i)

def potQ (s : Fin 20) (a b : ℕ) (i : Fin 14) : ℕ :=
  Nat.add (Nat.add (Nat.mul (amN i) a) (Nat.mul (bmN i) b)) (kmN s i)

theorem potPQ_val (s : Fin 20) (a b : ℕ) (i : Fin 14) :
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
def FP (s : Fin 20) (a b : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((potP s a b 0, potQ s a b 0)) (potP s a b 1, potQ s a b 1)) (potP s a b 2, potQ s a b 2)) (potP s a b 3, potQ s a b 3)) (potP s a b 4, potQ s a b 4)) (potP s a b 5, potQ s a b 5)) (potP s a b 6, potQ s a b 6)) (potP s a b 7, potQ s a b 7)) (potP s a b 8, potQ s a b 8)) (potP s a b 9, potQ s a b 9)) (potP s a b 10, potQ s a b 10)) (potP s a b 11, potQ s a b 11)) (potP s a b 12, potQ s a b 12)) (potP s a b 13, potQ s a b 13)

def FPn (s : Fin 20) (a b p : ℕ) : ℕ × ℕ :=
  pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax (pmax ((Nat.add (potP s a b 0) (dlvN p 0), Nat.add (potQ s a b 0) 8)) (Nat.add (potP s a b 1) (dlvN p 1), Nat.add (potQ s a b 1) 8)) (Nat.add (potP s a b 2) (dlvN p 2), Nat.add (potQ s a b 2) 8)) (Nat.add (potP s a b 3) (dlvN p 3), Nat.add (potQ s a b 3) 8)) (Nat.add (potP s a b 4) (dlvN p 4), Nat.add (potQ s a b 4) 8)) (Nat.add (potP s a b 5) (dlvN p 5), Nat.add (potQ s a b 5) 8)) (Nat.add (potP s a b 6) (dlvN p 6), Nat.add (potQ s a b 6) 8)) (Nat.add (potP s a b 7) (dlvN p 7), Nat.add (potQ s a b 7) 8)) (Nat.add (potP s a b 8) (dlvN p 8), Nat.add (potQ s a b 8) 8)) (Nat.add (potP s a b 9) (dlvN p 9), Nat.add (potQ s a b 9) 8)) (Nat.add (potP s a b 10) (dlvN p 10), Nat.add (potQ s a b 10) 8)) (Nat.add (potP s a b 11) (dlvN p 11), Nat.add (potQ s a b 11) 8)) (Nat.add (potP s a b 12) (dlvN p 12), Nat.add (potQ s a b 12) 8)) (Nat.add (potP s a b 13) (dlvN p 13), Nat.add (potQ s a b 13) 8)

theorem FP_val (s : Fin 20) (a b : ℕ) :
    ((FP s a b).1 : ℤ) - (FP s a b).2 = F ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  simp only [FP, F, pmax_val, potPQ_val]

theorem FPn_val (s : Fin 20) (a b p : ℕ) (hp : p < 96) (hs : srcv p = s.val) :
    ((FPn s a b p).1 : ℤ) - (FPn s a b p).2 = F ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  obtain ⟨e, -, h1, h2, h3, h4, h5⟩ := edge_of p hp
  have hs' : e.1 = s := Fin.ext (h1.trans hs)
  have ht' : e.2.1 = tgtF p := Fin.ext (by
    show e.2.1.val = tgtv p % 20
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
def fvN (s : Fin 20) (a b : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s) ((b : ℤ) - BYn s) then fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s)
  else Int.subNatNat (FP s a b).1 (FP s a b).2

def fvNn (s : Fin 20) (a b p : ℕ) : ℤ :=
  if obox ((a : ℤ) - BXn s + dxv p) ((b : ℤ) - BYn s + dyv p) then
    fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p)
  else Int.subNatNat (FPn s a b p).1 (FPn s a b p).2

theorem fvN_eq (s : Fin 20) (a b : ℕ) : fvN s a b = fv ((a : ℤ) - BXn s, (b : ℤ) - BYn s, s) := by
  unfold fvN
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FP_val, Int.subNatNat_eq_coe]

theorem fvNn_eq (s : Fin 20) (a b p : ℕ) (hp : p < 96) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 52374249922971845605017667046018191997885056588825736683388474981555039712546538144311384997299815331779823137318589677767104126059671582578120192950272
  | 1 => 221813576362501299033339285621319343250618608611688582061089568765855549364666243303101373449399920865751458231886674735092593704960
  | 2 => 478934316709681251402781855840982274100916506041778176
  | 3 => 18075749214476250118742036666721168638909963487655266009230266149083627692061588577401991325993491751373681552177049583616
  | 4 => 21949124046149376116435719405566409484301658165754433042553479920615427249126968885146289205605131841495308016698031128576
  | 5 => 29695873709495921213779032379547828335531330503820905883211062820829472639319808010334840064529160524734327810880669302784
  | 6 => 1153430597084954303022714046790297532456413441349823986544857821220574594751594916130803364055730336426542377393853436846607060910080
  | 7 => 42607123148407611870023784538980484596605165900684294098784676894196434023762318428519963925782848764243986365604025630720
  | 8 => 1241318802502367511031570741945048030215992681903547650076145111462115092450950973594632192
  | 9 => 1666290968545844119630580224598124995727119582171676026949750809970664007211647879195871041117574031968039550976
  | 10 => 457850040859731706390610713817363446950532205741966524761342526287018149394791329645319073116172029539645190338530541272472836133986244055272212429446828735003628594782838409785328044910139715354624
  | 11 => 117730055720291741361711970141528877481860170787826948799253435644352248712938984579740908457485861908402182675867931481328944710831740641037605857452543887725097851997611129939973472256
  | 12 => 1893060906444643040391593405081232928413307954191857739697187217773323268168933460411325952
  | 13 => 18788340734916752701304616074284097166835178545896973685194914038564859616189565151120573769506420458511163264
  | 14 => 76066770606540386913025947101797633235733230700497979791286547682833259766424598379975027771212669952
  | 15 => 2818251099411279659961765150083229061635142139767020366181608510062156008618364354701799927439959285642228137984
  | 16 => 100026218110272937355156925838800907325142552790731019057906242308256943301594377249439374024605921576709034980658023537698933340262494127873176415789964144769112604108724696865842494277683362605039616
  | 17 => 92599309983938288520132026696641835105827972961294983853622982538734882166274610708370597194488966016
  | 18 => 2855132710864513344214120121223649037151568117231264289000024038912237553238090405276691840
  | 19 => 104680453046495577704704945339148253823151730940614455459772033777666342961310287130537971828280798848
  | _ => 0

def nearE (s : Fin 20) (a b : ℕ) : ℕ := tgetN (nearT s.val) 7 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 20) : Bool :=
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

theorem nearOK_all (k : Fin 20) : nearOK k = true := by
  fin_cases k
  exacts [nearOK0_dec.down, nearOK1_dec.down, nearOK2_dec.down, nearOK3_dec.down, nearOK4_dec.down, nearOK5_dec.down, nearOK6_dec.down, nearOK7_dec.down, nearOK8_dec.down, nearOK9_dec.down, nearOK10_dec.down, nearOK11_dec.down, nearOK12_dec.down, nearOK13_dec.down, nearOK14_dec.down, nearOK15_dec.down, nearOK16_dec.down, nearOK17_dec.down, nearOK18_dec.down, nearOK19_dec.down]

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
      show e.2.1.val = tgtv (nearE s (x + BXn s).toNat (y + BYn s).toNat) % 20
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

/-- From n = 8 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 8 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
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

/-- The cells |x| ≤ 3, |y| ≤ 1 of class s. -/
def boxS (s : Fin 20) : Finset V :=
  (Finset.range 7 ×ˢ Finset.range 3).map
    ⟨fun p => ((p.1 : ℤ) - 3, (p.2 : ℤ) - 1, s), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)⟩

theorem boxS_cls (s : Fin 20) (v : V) (h : v ∈ boxS s) : v.2.2 = s := by
  rw [boxS, Finset.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  rfl

theorem mem_boxS (v : V) (h : (fv v).toNat ≤ 8) : v ∈ boxS v.2.2 := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 8 := by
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
  refine ⟨((x + 3).toNat, (y + 1).toNat), ?_, ?_⟩
  · simp only [Finset.mem_product, Finset.mem_range]
    omega
  · show ((((x + 3).toNat : ℕ) : ℤ) - 3, (((y + 1).toNat : ℕ) : ℤ) - 1, s) = (x, y, s)
    rw [Prod.mk.injEq, Prod.mk.injEq]
    exact ⟨by omega, by omega, rfl⟩

/-- Up to n = 8, a n counts the cells of the boxes where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 8) : a n = ∑ s : Fin 20, ((boxS s).filter fun v => (fv v).toNat = n).card := by
  have hd : ((Finset.univ : Finset (Fin 20)) : Set (Fin 20)).PairwiseDisjoint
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

/-- The number of vertices of class s at distance n, for n < 8. -/
def smallT (s : Fin 20) (n : ℕ) : ℕ := tgetN 500824956653518933050737500681970846404501493052815394044882683497129540072932671376670934233889087720053934402904353284928143296994712058335752 3 (Nat.add (Nat.mul s.val 8) n)

/-- The kernel's count of the cells of the box of class s by fv. -/
def smallOK (s : Fin 20) : Bool :=
  (List.range 8).all fun n => decide (((boxS s).filter fun v => (fv v).toNat = n).card = smallT s n)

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

theorem smallOK_all (k : Fin 20) : smallOK k = true := by
  fin_cases k
  exacts [smallOK0_dec.down, smallOK1_dec.down, smallOK2_dec.down, smallOK3_dec.down, smallOK4_dec.down, smallOK5_dec.down, smallOK6_dec.down, smallOK7_dec.down, smallOK8_dec.down, smallOK9_dec.down, smallOK10_dec.down, smallOK11_dec.down, smallOK12_dec.down, smallOK13_dec.down, smallOK14_dec.down, smallOK15_dec.down, smallOK16_dec.down, smallOK17_dec.down, smallOK18_dec.down, smallOK19_dec.down]

/-- The coordination sequence below n = 8. -/
theorem small_vals : (List.range 8).map a = [1, 4, 9, 15, 17, 23, 31, 34] := by
  have hc : ∀ n ∈ List.range 8, a n = ∑ s : Fin 20, smallT s n := by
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
from below, and for n ≥ 14 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 120 moves every quotient by an integer (`inner_shift`,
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
def AW (i : ℕ) : ℕ := tgetN 495126361632540212685 5 i

def BW (i : ℕ) : ℕ := tgetN 614174729717625922892 5 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 5 i

theorem A_W (i : Fin 14) : Ac i = (AW i.val : ℤ) - 16 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 14) : Bc i = (BW i.val : ℤ) - 16 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 20) (i : Fin 14) : Cc s i = (CW s.val i.val : ℤ) - 16 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 13836331953324321 4 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 14) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 1120530548368 3 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 3

def Ap (i : Fin 14) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 34807148184887363 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 7

def Bp (i : Fin 14) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 35267138 2 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 1

def al (i : Fin 14) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 107319572 2 k

def beN (k : ℕ) : ℤ := (beV k : ℤ) - 1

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
def par (s : Fin 20) (i : Fin 14) (c u : ℤ) : V :=
  (al i * c + Bp i * u, be i * c - Ap i * u, s)

theorem pot_par (s : Fin 20) (i j : Fin 14) (c u : ℤ) :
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

theorem par_inj (s : Fin 20) (i : Fin 14) (c : ℤ) : Function.Injective (par s i c) := by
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
(pot_i ≤ pot_j) plus cf0 times (14 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 2832622375203290998560043386947989431562892487536593489933249663244130040377589193869188544648529159938636372167439002932886742137770550025767620231542275348086230424618939331022463750510469000375819199125366528760046754664960302179599615682000476647731689311142552995991984950408960623509504 5 k

def cf2V (k : ℕ) : ℕ := ctabN 372873142637364582865883926484858603699268521957624753087724843872058453150582065158097704635627521380160127141328539144815253284581843575564529818387574544756434752495411876508356044633961743575556119819928986187954369523296748653489058962802998467256979881373658109519465505244160 5 k

def cf3V (k : ℕ) : ℕ := ctabN 151795435433543246031492032715256256980100154838826332582100244225213035773902013283959320421848704988846392270220124274433849104180543733114523071443495660874231010490969217702490649144609356765635196181118291720387302147314405300736 4 k

def cf0V (k : ℕ) : ℕ := ctabN 638413850895298640609532283716768879597051206868017590407174486629259685372766964093740284013786504977745297269128516261467200860178458361616742721361325619808119272928609841594842787339475245628894942827636301022916976609336242121037180742508160048619361968366184431077083330409484626461696 5 k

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
def certC (s : Fin 20) (i j : Fin 14) : Prop :=
  let h := i - 1
  let k := i + 1
  0 < cf1 i j * (Cc s h - Cc s i + (if h < i then 1 else 0)) +
    cf2 i j * (Cc s k - Cc s i + (if k < i then 1 else 0)) + cf3 i j * (Cc s i - Cc s j) +
    cf0 i j * (14 - Cc s i)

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
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 30))

def certGK : PLift ((allR 14 fun i => allR 14 fun j => nearB i j || certGN i j) = true) :=
  ⟨by decide +kernel⟩

/-- The constant parts of the certificates for class s. -/
noncomputable def certS (s : ℕ) : Bool := allR 14 fun i => allR 14 fun j => nearB i j || certCN s i j

/-! The constant parts, checked by the kernel in pieces of consecutive classes. -/

def certCK0 : PLift (allI 0 7 certS = true) :=
  ⟨by decide +kernel⟩

def certCK1 : PLift (allI 7 7 certS = true) :=
  ⟨by decide +kernel⟩

def certCK2 : PLift (allI 14 6 certS = true) :=
  ⟨by decide +kernel⟩

theorem cert_ok (s : ℕ) (hs : s < 20) : certS s = true := by
  rcases (show s < 7 ∨ (7 ≤ s ∧ s < 14) ∨ 14 ≤ s by omega) with h | h | h
  · exact allI_get _ _ _ certCK0.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK1.down s (by omega) (by omega)
  · exact allI_get _ _ _ certCK2.down s (by omega) (by omega)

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
theorem certC_ok (s : Fin 20) (i j : Fin 14) (e1 : j ≠ i - 1) (e2 : j ≠ i) (e3 : j ≠ i + 1) :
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
def lev (s : Fin 20) (i : Fin 14) (n : ℤ) : ℤ := (n - Cc s i) / gc i

theorem lev_mul (s : Fin 20) (i : Fin 14) (n : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    gc i * lev s i n = n - Cc s i :=
  Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hd)

/-- The bound R in Dm i j * u ≤ R that says pot_j ≤ n - [j < i] on the piece (s, i). -/
def Rb (s : Fin 20) (i j : Fin 14) (n : ℤ) : ℤ :=
  n - (if j < i then 1 else 0) - ka i j * lev s i n - Cc s j

def hi (s : Fin 20) (i : Fin 14) (n : ℤ) : ℤ := Rb s i (i - 1) n / Dm i (i - 1)

def lo (s : Fin 20) (i : Fin 14) (n : ℤ) : ℤ := -(Rb s i (i + 1) n / (-Dm i (i + 1)))

theorem pot_le_iff (s : Fin 20) (i j : Fin 14) (n u : ℤ) :
    pot (par s i (lev s i n) u) j ≤ n - (if j < i then 1 else 0) ↔ Dm i j * u ≤ Rb s i j n := by
  rw [pot_par, Rb]
  constructor <;> intro h <;> linarith

theorem le_hi_iff (s : Fin 20) (i : Fin 14) (n u : ℤ) :
    u ≤ hi s i n ↔ Dm i (i - 1) * u ≤ Rb s i (i - 1) n := by
  rw [hi, Int.le_ediv_iff_mul_le (orient i).1, mul_comm]

theorem lo_le_iff (s : Fin 20) (i : Fin 14) (n u : ℤ) :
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

theorem pot_par_self (s : Fin 20) (i : Fin 14) (n u : ℤ) (hd : (n - Cc s i) % gc i = 0) :
    pot (par s i (lev s i n) u) i = n := by
  rw [pot_par, ka_self, Dm_self, lev_mul s i n hd]
  ring

/-- From n = 14 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 20) (i : Fin 14) (n u : ℤ) (hn : 14 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 14 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-7, 7]: a natural-number check. -/
def cbK : PLift ((allR 20 fun s => allR 14 fun i => Nat.ble (CW s i) 23 && Nat.ble 16 (Nat.add (CW s i) 7)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 20) (j : Fin 14) : -7 ≤ Cc s j ∧ Cc s j ≤ 7 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 7)) (1 * n + 7) ×ˢ
    (Finset.Icc (-(1 * n + 7)) (1 * n + 7) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 5 + 1 * Ac 7 = 6 ∧ 1 * Bc 5 + 1 * Bc 7 = 0 ∧
    1 * Ac 0 + 1 * Ac 12 = (-6) ∧ 1 * Bc 0 + 1 * Bc 12 = 0 ∧
    1 * Ac 10 + 0 * Ac 10 = 0 ∧ 1 * Bc 10 + 0 * Bc 10 = 8 ∧
    1 * Ac 3 + 0 * Ac 3 = 0 ∧ 1 * Bc 3 + 0 * Bc 3 = (-8)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 5 + 1 * Ac 7 = 6 ∧ 1 * Bc 5 + 1 * Bc 7 = 0 ∧
    1 * Ac 0 + 1 * Ac 12 = (-6) ∧ 1 * Bc 0 + 1 * Bc 12 = 0 ∧
    1 * Ac 10 + 0 * Ac 10 = 0 ∧ 1 * Bc 10 + 0 * Bc 10 = 8 ∧
    1 * Ac 3 + 0 * Ac 3 = 0 ∧ 1 * Bc 3 + 0 * Bc 3 = (-8) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 20) :
    6 * x ≤ 2 * F (x, y, s) + 14 ∧
    6 * (-x) ≤ 2 * F (x, y, s) + 14 ∧
    8 * y ≤ 1 * F (x, y, s) + 7 ∧
    8 * (-y) ≤ 1 * F (x, y, s) + 7 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 5 + 1 * pot (x, y, s) 7 =
      6 * x + 1 * Cc s 5 + 1 * Cc s 7 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 5
  have r0 := le_F (x, y, s) 7
  have k0 := Cbound s 5
  have l0 := Cbound s 7
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 12 =
      6 * (-x) + 1 * Cc s 0 + 1 * Cc s 12 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 12
  have k1 := Cbound s 0
  have l1 := Cbound s 12
  have e2 : 1 * pot (x, y, s) 10 + 0 * pot (x, y, s) 10 =
      8 * y + 1 * Cc s 10 + 0 * Cc s 10 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 10
  have r2 := le_F (x, y, s) 10
  have k2 := Cbound s 10
  have l2 := Cbound s 10
  have e3 : 1 * pot (x, y, s) 3 + 0 * pot (x, y, s) 3 =
      8 * (-y) + 1 * Cc s 3 + 0 * Cc s 3 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 3
  have r3 := le_F (x, y, s) 3
  have k3 := Cbound s 3
  have l3 := Cbound s 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem mem_Bx (v : V) (n : ℤ) (h : F v ≤ n) : v ∈ Bx n := by
  obtain ⟨x, y, s⟩ := v
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  have h0 := F_nonneg (x, y, s)
  simp only [Bx, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  omega

/-- The piece of the sphere F = n with class s and first maximal facet i. -/
noncomputable def PF (s : Fin 20) (i : Fin 14) (n : ℤ) : Finset V :=
  (Bx n).filter (fun v => v.2.2 = s ∧ F v = n ∧ fi v = i)

theorem piece_eq (s : Fin 20) (i : Fin 14) (n : ℤ) (hn : 14 ≤ n) :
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
def inner (s : Fin 20) (i : Fin 14) (n : ℤ) : ℤ :=
  if (n - Cc s i) % gc i = 0 then hi s i n + 1 - lo s i n else 0

theorem card_piece (s : Fin 20) (i : Fin 14) (n : ℤ) (hn : 14 ≤ n) :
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

theorem cnt_eq_sum (n : ℤ) : cnt n = ∑ p : Fin 20 × Fin 14, (PF p.1 p.2 n).card := by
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
def S (n : ℤ) : ℤ := ∑ p : Fin 20 × Fin 14, inner p.1 p.2 n

/-! Shifting n by 120 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 101365426480207764607773580920 7 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 14) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 89139450136283217212494662732 7 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 36

def mh (i : Fin 14) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 90605424086897341467772901760 7 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 36

def mk (i : Fin 14) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 14, (120 : ℤ) = gc i * Lq i ∧ 120 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 120 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 14, (120 : ℤ) = gc i * Lq i ∧ 120 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 120 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 20) (i : Fin 14) (n : ℤ) :
    inner s i (n + 120) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 120 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 120 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 120) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 120) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 120) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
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
  ∑ q : Fin 20 × Fin 14, (if (n - Cc q.1 q.2) % gc q.2 = 0 then mh q.2 + mk q.2 else 0)

theorem S_shift (n : ℤ) : S (n + 120) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 120 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 120 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 14 + r with r < 120: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 18262008324 3 k

def uhMV (k : ℕ) : ℕ := ctabN 50662420 2 k

def ukPV (k : ℕ) : ℕ := ctabN 277176517704 3 k

def ukMV (k : ℕ) : ℕ := ctabN 4243715 2 k

def dhV (k : ℕ) : ℕ := ctabN 20971559806572636 4 k

def dkV (k : ℕ) : ℕ := ctabN 21482827883554890 4 k

def mhkV (k : ℕ) : ℕ := ctabN 4753552842801741924 5 k

def uh (i : Fin 14) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 14) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 14) : ℤ := dhV i.val

def dk (i : Fin 14) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 918234866274671841305597839434017995600675435571052453634383499286970520311906929932953399645798588226374754887276749485904236187430990663408036941469632726668485628074578125450002676401181871788181937252282033319052428154692280877606265531448762571272 3 (Nat.add i (Nat.mul 14 s))

def QQ (s i : ℕ) : ℕ := ctabN 3787131060022446159481591085536697464726734009818269605114420236245686649539090863681713391162083462325563865014517825703045450927317650047610784196910383860384615904379027488070086803129345801646618640143247799255982630023656138316966697917924488512943088745481023187239227643468244722519274519498052366959584480355027979685927024891752641519905590397829671326362975070450961871283696995989186287761802868213914796077261 5 (Nat.add i (Nat.mul 14 s))

def AH (s i : ℕ) : ℕ := ctabN 1638363615262310152622157675419565207679794802834050726367193086199866752018661593772770045268103905933490003032850043518707113672315323589682043224278593631073034284006429905250476413729354779458886978071684062559275855257397743946409934282968256420460870967504609901900896698939773642838294846084063230725295148630560622023295244505058290112109580205072913041063517253677930403186295527801351010907237643675270051512514193575718070531725228808051980972778397911010443691365821122110884763306280354376261554049306452783666551913262083116998503107815272291913924274212162013309779182682548 7 (Nat.add i (Nat.mul 14 s))

def AK (s i : ℕ) : ℕ := ctabN 2759785432234914079967910739869846812364311865992589228529579522075114613573259282876132537387066325181431398807297079135952269348460278458085908424848029660978717140194260069099629151290791219436244258117975810936104255070977029087241566022905995630328973181386438319823639911878199209673465348214904240697961454630661881229996657815534174857696566899899240137074233671492124329825512263281431208352676169142758198518591037396645158454286871634209174537594194834998216930839805219194212887761048002337704065437010860308604432524473179148152113839500134026629291704954037359117812633911937 7 (Nat.add i (Nat.mul 14 s))

def WH (s i : ℕ) : ℕ := ctabN 1364791725764856124751303237357177522149659242996272510071583896902545597278511919189292260911970959014204326537847319818665965271275644253762676621476260973413407704519369790797555634933902992994709136101782042892206339870796238592807308965235227132729713340299850916761858436290387858557180408869640706728757758957563063891969504817938869477141098200287033063767782556789284004012429671306628780589109982569779634842448445925283401237981204405748913425929700878930514239461899342955146793179838085927808 6 (Nat.add i (Nat.mul 14 s))

def WK (s i : ℕ) : ℕ := ctabN 2665607646428888075536387490996729922743178398268312997761505659549870131074418193325261132644840795800174596643616610181988787869491706014164428945352923789286472054826836832842952569100054550609423819352131949615202938081949509214805716681851131050350122389745131242128964243847864239352495728050593389168634755506335685128549009999284370964902395341951550235786347468054907403411628936154588509321833791352361171960203752708255980171733726913324812477889924760785125163231182055910248656623271673896 6 (Nat.add i (Nat.mul 14 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 20 fun s => allR 14 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 30 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 20) (i : Fin 14) :
    PP s.val i.val < gcV i.val ∧
    (14 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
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

/-- Piece (s, i) at n = 14 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 14 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 20) (i : Fin 14) (r : ℕ) :
    ((14 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (14 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 20) (i : Fin 14) (r : ℕ) (hr : r < 120) :
    inner s i ((14 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (120 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 120 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((14 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (14 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((14 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((14 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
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

def dtabV (k : ℕ) : ℕ := ctabN 9930993972436617219458234751990974906854709257860262097185982479405083563734190753424955537517969191542609538772593696965775938110397464520636380940407295966746907536642127971991685220829781990204579812963817191447814342923600137502650978121046241244288686756320020689713349636043034142307814550110393139663428781390507589773189607438377853636863040942800190000 10 k

def tblV (k : ℕ) : ℕ := ctabN 10520025634076266136244192091592303959386292656346145396885460541673956228243191387914982288183948841001694761556519638219073366357189098830058866399154208899813023249447001885796561163301999157181281190285160402240928779736160289895648641840806282944742302115802675729726267999142064970359848588700346392239561448910458256033264228345104445710632735099452434470 10 k

def initV (k : ℕ) : ℕ := ctabN 151688870400257 6 k

/-- The step of the closed form at residue t mod 120. -/
def dv (t : ℕ) : ℕ := dtabV (t % 120)

/-- The sequence in closed form: b(n + 120) = b(n) + dv (n - 8) for n ≥ 8. -/
def b (n : ℕ) : ℕ :=
  if n < 8 then initV n else dv (n - 8) * ((n - 8) / 120) + tblV ((n - 8) % 120)

theorem b_step (n : ℕ) (hn : 8 ≤ n) : b (n + 120) = b n + dv (n - 8) := by
  rw [b, b, if_neg (show ¬ (n + 120 < 8) by omega), if_neg (show ¬ (n < 8) by omega),
    show n + 120 - 8 = n - 8 + 120 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 120)]
  ring

theorem b_shift (n : ℕ) (hn : 8 ≤ n) : b (n + 120) = b n + 1 * dv (n - 8) := by
  rw [b, b, if_neg (show ¬ (n + 120 < 8) by omega), if_neg (show ¬ (n < 8) by omega),
    show n + 120 - 8 = n - 8 + 120 * 1 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 120)]
  ring

/-- The window at n = 14 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 120 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 20 fun s => allR 14 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 14 r)) &&
    Nat.beq (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 1 (dv (Nat.add 6 r)))

/-! The window n = 14, ..., 133, checked by the kernel in pieces of consecutive levels. -/

def periodK0 : PLift (allI 0 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK1 : PLift (allI 5 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK2 : PLift (allI 10 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK3 : PLift (allI 15 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK4 : PLift (allI 20 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK5 : PLift (allI 25 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK6 : PLift (allI 30 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK7 : PLift (allI 35 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK8 : PLift (allI 40 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK9 : PLift (allI 45 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK10 : PLift (allI 50 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK11 : PLift (allI 55 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK12 : PLift (allI 60 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK13 : PLift (allI 65 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK14 : PLift (allI 70 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK15 : PLift (allI 75 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK16 : PLift (allI 80 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK17 : PLift (allI 85 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK18 : PLift (allI 90 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK19 : PLift (allI 95 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK20 : PLift (allI 100 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK21 : PLift (allI 105 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK22 : PLift (allI 110 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK23 : PLift (allI 115 5 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 120) :
    (∀ s, s < 20 → ∀ i, i < 14 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (14 + r) ∧
    (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0) = 1 * dv (6 + r) := by
  have h : periodR r = true := by
    rcases (show r < 5 ∨ (5 ≤ r ∧ r < 10) ∨ (10 ≤ r ∧ r < 15) ∨ (15 ≤ r ∧ r < 20) ∨ (20 ≤ r ∧ r < 25) ∨ (25 ≤ r ∧ r < 30) ∨ (30 ≤ r ∧ r < 35) ∨ (35 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 45) ∨ (45 ≤ r ∧ r < 50) ∨ (50 ≤ r ∧ r < 55) ∨ (55 ≤ r ∧ r < 60) ∨ (60 ≤ r ∧ r < 65) ∨ (65 ≤ r ∧ r < 70) ∨ (70 ≤ r ∧ r < 75) ∨ (75 ≤ r ∧ r < 80) ∨ (80 ≤ r ∧ r < 85) ∨ (85 ≤ r ∧ r < 90) ∨ (90 ≤ r ∧ r < 95) ∨ (95 ≤ r ∧ r < 100) ∨ (100 ≤ r ∧ r < 105) ∨ (105 ≤ r ∧ r < 110) ∨ (110 ≤ r ∧ r < 115) ∨ 115 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
    · exact allI_get _ _ _ periodK21.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK22.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK23.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 20) (hi : i < 14) (hr : r < 120) :
    innerZ s i r = ((cond (divN s i r) (lenN s i r - wN s i) 0 : ℕ) : ℤ) := by
  rw [innerZ]
  cases hd : divN s i r
  · simp
  · rw [if_pos rfl, cond_true, Nat.cast_sub ((period_facts r hr).1 s hs i hi hd)]

theorem sumR2 (f : ℕ → ℕ → ℕ) :
    ((sumR 20 fun s => sumR 14 fun i => f s i : ℕ) : ℤ) = ∑ q : Fin 20 × Fin 14, (f q.1.val q.2.val : ℤ) := by
  rw [Fintype.sum_prod_type, sumR_eq, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun s => ((sumR 14 fun i => f s i : ℕ) : ℤ)) 20]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [sumR_eq, Nat.cast_sum, ← Fin.sum_univ_eq_sum_range (fun i => (f s.val i : ℤ)) 14]

theorem S_window (r : ℕ) (hr : r < 120) : S ((14 : ℤ) + r) = b (14 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 120) : Gs ((14 : ℤ) + r) = ((1 * dv (6 + r) : ℕ) : ℤ) := by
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

/-- Every piece length is nonnegative from n = 14 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 20) (i : Fin 14) (n : ℤ) (hn : 14 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 14 + t := ⟨(n - 14).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 120
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 120) (by omega) (by omega)
      have e : (14 : ℤ) + t = (14 + (t - 120 : ℕ)) + 120 := by
        push_cast [Nat.cast_sub (by omega : 120 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 14 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 120 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 14 ≤ n) : (1 : ℤ) * (dv (n - 8) : ℤ) = Gs n := by
  have hr : (n - 14) % 120 < 120 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((14 : ℤ) + (((n - 14) % 120 : ℕ) : ℤ)) + 120 * (((n - 14) / 120 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 8) = dv (6 + (n - 14) % 120) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 14 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 134
    · obtain ⟨r, rfl⟩ : ∃ r, n = 14 + r := ⟨n - 14, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 120) (by omega) (by omega)
      have h2 := S_shift ((n - 120 : ℕ) : ℤ)
      have h3 := b_shift (n - 120) (by omega)
      have h4 := grow (n - 120) (by omega)
      rw [show n - 120 + 120 = n by omega] at h3
      rw [show ((n - 120 : ℕ) : ℤ) + 120 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 13 lie in the box -6 ≤ x ≤ 6, -2 ≤ y ≤ 2 (`small_box`). In natural-number
coordinates a = x + 6, b = y + 2 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 20) (h : F (x, y, s) ≤ 13) :
    -6 ≤ x ∧ x ≤ 6 ∧ -2 ≤ y ∧ y ≤ 2 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 6, (b : ℤ) - 2, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 128) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 6) (Nat.mul (BW i) 2)) 16) (Nat.add (Nat.mul 16 a) (Nat.mul 16 b))

theorem pot_box (a b : ℕ) (s : Fin 20) (i : Fin 14) :
    pot ((a : ℤ) - 6, (b : ℤ) - 2, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 14 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 20) : F ((a : ℤ) - 6, (b : ℤ) - 2, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 6, (b : ℤ) - 2, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 6, (b : ℤ) - 2, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 14 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 14 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 6, (b : ℤ) - 2, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 6, (b : ℤ) - 2, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 6, (b : ℤ) - 2, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 13 fun a => sumR 5 fun b => sumR 20 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 8 .. 13, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 8 6 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 8 ≤ n) (h2 : n < 14) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 20) : V := ((q.1 : ℤ) - 6, (q.2.1 : ℤ) - 2, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 13) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 13 ×ˢ (Finset.range 5 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 20 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 6).toNat, (y + 2).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 6).toNat (y + 2).toNat s
        rw [show (((x + 6).toNat : ℕ) : ℤ) - 6 = x by omega,
          show (((y + 2).toNat : ℕ) : ℤ) - 2 = y by omega, h] at e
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 20]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 8 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 8. The terms from 8 to 13 are counted in the box, those from 14 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 120, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 8 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 14 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 8).map b = [1, 4, 9, 15, 17, 23, 31, 34]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 8) : a n = b n := by
  have h : (List.range 8).map a = (List.range 8).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 8 ∨ (8 ≤ n ∧ n < 14) ∨ 14 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 120 → dv (t + 16) + 2 * dv (t + 14) + 2 * dv (t + 12) + 2 * dv (t + 10) + 2 * dv (t + 8) + 2 * dv (t + 6) + 2 * dv (t + 4) + 2 * dv (t + 2) + dv (t + 0) = dv (t + 13) + 3 * dv (t + 11) + 4 * dv (t + 9) + 4 * dv (t + 7) + 3 * dv (t + 5) + dv (t + 3)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 120 → dv (t + 16) + 2 * dv (t + 14) + 2 * dv (t + 12) + 2 * dv (t + 10) + 2 * dv (t + 8) + 2 * dv (t + 6) + 2 * dv (t + 4) + 2 * dv (t + 2) + dv (t + 0) = dv (t + 13) + 3 * dv (t + 11) + 4 * dv (t + 9) + 4 * dv (t + 7) + 3 * dv (t + 5) + dv (t + 3) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 16) : ℤ) = -2 * (dv (t + 14) : ℤ) + (dv (t + 13) : ℤ) - 2 * (dv (t + 12) : ℤ) + 3 * (dv (t + 11) : ℤ) - 2 * (dv (t + 10) : ℤ) + 4 * (dv (t + 9) : ℤ) - 2 * (dv (t + 8) : ℤ) + 4 * (dv (t + 7) : ℤ) - 2 * (dv (t + 6) : ℤ) + 3 * (dv (t + 5) : ℤ) - 2 * (dv (t + 4) : ℤ) + (dv (t + 3) : ℤ) - 2 * (dv (t + 2) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 120 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 16]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 120) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 120 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 120 → b (q + 24) + 2 * b (q + 22) + 2 * b (q + 20) + 2 * b (q + 18) + 2 * b (q + 16) + 2 * b (q + 14) + 2 * b (q + 12) + 2 * b (q + 10) + b (q + 8) = b (q + 21) + 3 * b (q + 19) + 4 * b (q + 17) + 4 * b (q + 15) + 3 * b (q + 13) + b (q + 11)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 120 → b (q + 24) + 2 * b (q + 22) + 2 * b (q + 20) + 2 * b (q + 18) + 2 * b (q + 16) + 2 * b (q + 14) + 2 * b (q + 12) + 2 * b (q + 10) + b (q + 8) = b (q + 21) + 3 * b (q + 19) + 4 * b (q + 17) + 4 * b (q + 15) + 3 * b (q + 13) + b (q + 11) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 24) : ℤ) = -2 * b (q + 22) + b (q + 21) - 2 * b (q + 20) + 3 * b (q + 19) - 2 * b (q + 18) + 4 * b (q + 17) - 2 * b (q + 16) + 4 * b (q + 15) - 2 * b (q + 14) + 3 * b (q + 13) - 2 * b (q + 12) + b (q + 11) - 2 * b (q + 10) - b (q + 8) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 120 ∨ 120 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 120 := ⟨q - 120, by omega⟩
      have h0 : (b (v + 24) : ℤ) = -2 * b (v + 22) + b (v + 21) - 2 * b (v + 20) + 3 * b (v + 19) - 2 * b (v + 18) + 4 * b (v + 17) - 2 * b (v + 16) + 4 * b (v + 15) - 2 * b (v + 14) + 3 * b (v + 13) - 2 * b (v + 12) + b (v + 11) - 2 * b (v + 10) - b (v + 8) := ih (v + 0) (by omega)
      have hd := drec v
      have s8 : (b (v + 128) : ℤ) = b (v + 8) + dv (v + 0) := by
        have h := b_step (v + 8) (le_trans (by decide : 8 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 120 = v + 128 from Nat.add_assoc _ _ _,
          show v + 8 - 8 = v + 0 from Nat.add_sub_assoc (by decide : 8 ≤ 8) v] at h
        exact_mod_cast h
      have s10 : (b (v + 130) : ℤ) = b (v + 10) + dv (v + 2) := by
        have h := b_step (v + 10) (le_trans (by decide : 8 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 120 = v + 130 from Nat.add_assoc _ _ _,
          show v + 10 - 8 = v + 2 from Nat.add_sub_assoc (by decide : 8 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 131) : ℤ) = b (v + 11) + dv (v + 3) := by
        have h := b_step (v + 11) (le_trans (by decide : 8 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 120 = v + 131 from Nat.add_assoc _ _ _,
          show v + 11 - 8 = v + 3 from Nat.add_sub_assoc (by decide : 8 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 132) : ℤ) = b (v + 12) + dv (v + 4) := by
        have h := b_step (v + 12) (le_trans (by decide : 8 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 120 = v + 132 from Nat.add_assoc _ _ _,
          show v + 12 - 8 = v + 4 from Nat.add_sub_assoc (by decide : 8 ≤ 12) v] at h
        exact_mod_cast h
      have s13 : (b (v + 133) : ℤ) = b (v + 13) + dv (v + 5) := by
        have h := b_step (v + 13) (le_trans (by decide : 8 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 120 = v + 133 from Nat.add_assoc _ _ _,
          show v + 13 - 8 = v + 5 from Nat.add_sub_assoc (by decide : 8 ≤ 13) v] at h
        exact_mod_cast h
      have s14 : (b (v + 134) : ℤ) = b (v + 14) + dv (v + 6) := by
        have h := b_step (v + 14) (le_trans (by decide : 8 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 120 = v + 134 from Nat.add_assoc _ _ _,
          show v + 14 - 8 = v + 6 from Nat.add_sub_assoc (by decide : 8 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 135) : ℤ) = b (v + 15) + dv (v + 7) := by
        have h := b_step (v + 15) (le_trans (by decide : 8 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 120 = v + 135 from Nat.add_assoc _ _ _,
          show v + 15 - 8 = v + 7 from Nat.add_sub_assoc (by decide : 8 ≤ 15) v] at h
        exact_mod_cast h
      have s16 : (b (v + 136) : ℤ) = b (v + 16) + dv (v + 8) := by
        have h := b_step (v + 16) (le_trans (by decide : 8 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 120 = v + 136 from Nat.add_assoc _ _ _,
          show v + 16 - 8 = v + 8 from Nat.add_sub_assoc (by decide : 8 ≤ 16) v] at h
        exact_mod_cast h
      have s17 : (b (v + 137) : ℤ) = b (v + 17) + dv (v + 9) := by
        have h := b_step (v + 17) (le_trans (by decide : 8 ≤ 17) (Nat.le_add_left _ v))
        rw [show v + 17 + 120 = v + 137 from Nat.add_assoc _ _ _,
          show v + 17 - 8 = v + 9 from Nat.add_sub_assoc (by decide : 8 ≤ 17) v] at h
        exact_mod_cast h
      have s18 : (b (v + 138) : ℤ) = b (v + 18) + dv (v + 10) := by
        have h := b_step (v + 18) (le_trans (by decide : 8 ≤ 18) (Nat.le_add_left _ v))
        rw [show v + 18 + 120 = v + 138 from Nat.add_assoc _ _ _,
          show v + 18 - 8 = v + 10 from Nat.add_sub_assoc (by decide : 8 ≤ 18) v] at h
        exact_mod_cast h
      have s19 : (b (v + 139) : ℤ) = b (v + 19) + dv (v + 11) := by
        have h := b_step (v + 19) (le_trans (by decide : 8 ≤ 19) (Nat.le_add_left _ v))
        rw [show v + 19 + 120 = v + 139 from Nat.add_assoc _ _ _,
          show v + 19 - 8 = v + 11 from Nat.add_sub_assoc (by decide : 8 ≤ 19) v] at h
        exact_mod_cast h
      have s20 : (b (v + 140) : ℤ) = b (v + 20) + dv (v + 12) := by
        have h := b_step (v + 20) (le_trans (by decide : 8 ≤ 20) (Nat.le_add_left _ v))
        rw [show v + 20 + 120 = v + 140 from Nat.add_assoc _ _ _,
          show v + 20 - 8 = v + 12 from Nat.add_sub_assoc (by decide : 8 ≤ 20) v] at h
        exact_mod_cast h
      have s21 : (b (v + 141) : ℤ) = b (v + 21) + dv (v + 13) := by
        have h := b_step (v + 21) (le_trans (by decide : 8 ≤ 21) (Nat.le_add_left _ v))
        rw [show v + 21 + 120 = v + 141 from Nat.add_assoc _ _ _,
          show v + 21 - 8 = v + 13 from Nat.add_sub_assoc (by decide : 8 ≤ 21) v] at h
        exact_mod_cast h
      have s22 : (b (v + 142) : ℤ) = b (v + 22) + dv (v + 14) := by
        have h := b_step (v + 22) (le_trans (by decide : 8 ≤ 22) (Nat.le_add_left _ v))
        rw [show v + 22 + 120 = v + 142 from Nat.add_assoc _ _ _,
          show v + 22 - 8 = v + 14 from Nat.add_sub_assoc (by decide : 8 ≤ 22) v] at h
        exact_mod_cast h
      have s24 : (b (v + 144) : ℤ) = b (v + 24) + dv (v + 16) := by
        have h := b_step (v + 24) (le_trans (by decide : 8 ≤ 24) (Nat.le_add_left _ v))
        rw [show v + 24 + 120 = v + 144 from Nat.add_assoc _ _ _,
          show v + 24 - 8 = v + 16 from Nat.add_sub_assoc (by decide : 8 ≤ 24) v] at h
        exact_mod_cast h
      show (b (v + 144) : ℤ) = -2 * b (v + 142) + b (v + 141) - 2 * b (v + 140) + 3 * b (v + 139) - 2 * b (v + 138) + 4 * b (v + 137) - 2 * b (v + 136) + 4 * b (v + 135) - 2 * b (v + 134) + 3 * b (v + 133) - 2 * b (v + 132) + b (v + 131) - 2 * b (v + 130) - b (v + 128)
      linear_combination s24 - (-2) * s22 - (1) * s21 - (-2) * s20 - (3) * s19 - (-2) * s18 - (4) * s17 - (-2) * s16 - (4) * s15 - (-2) * s14 - (3) * s13 - (-2) * s12 - (1) * s11 - (-2) * s10 - (-1) * s8 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 23 < n → (a n : ℤ) = -2 * a (n - 2) + a (n - 3) - 2 * a (n - 4) + 3 * a (n - 5) - 2 * a (n - 6) + 4 * a (n - 7) - 2 * a (n - 8) + 4 * a (n - 9) - 2 * a (n - 10) + 3 * a (n - 11) - 2 * a (n - 12) + a (n - 13) - 2 * a (n - 14) - a (n - 16) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 24 := ⟨n - 24, by omega⟩
  rw [show q + 24 - 2 = q + 22 from Nat.add_sub_assoc (by decide : 2 ≤ 24) q, show q + 24 - 3 = q + 21 from Nat.add_sub_assoc (by decide : 3 ≤ 24) q, show q + 24 - 4 = q + 20 from Nat.add_sub_assoc (by decide : 4 ≤ 24) q, show q + 24 - 5 = q + 19 from Nat.add_sub_assoc (by decide : 5 ≤ 24) q, show q + 24 - 6 = q + 18 from Nat.add_sub_assoc (by decide : 6 ≤ 24) q, show q + 24 - 7 = q + 17 from Nat.add_sub_assoc (by decide : 7 ≤ 24) q, show q + 24 - 8 = q + 16 from Nat.add_sub_assoc (by decide : 8 ≤ 24) q, show q + 24 - 9 = q + 15 from Nat.add_sub_assoc (by decide : 9 ≤ 24) q, show q + 24 - 10 = q + 14 from Nat.add_sub_assoc (by decide : 10 ≤ 24) q, show q + 24 - 11 = q + 13 from Nat.add_sub_assoc (by decide : 11 ≤ 24) q, show q + 24 - 12 = q + 12 from Nat.add_sub_assoc (by decide : 12 ≤ 24) q, show q + 24 - 13 = q + 11 from Nat.add_sub_assoc (by decide : 13 ≤ 24) q, show q + 24 - 14 = q + 10 from Nat.add_sub_assoc (by decide : 14 ≤ 24) q, show q + 24 - 16 = q + 8 from Nat.add_sub_assoc (by decide : 16 ≤ 24) q]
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

/-- The coefficients of A * DEN and NUM agree below 24, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (Nat.mul 2 (bk n 2))) (Nat.mul 2 (bk n 4))) (Nat.mul 2 (bk n 6))) (Nat.mul 2 (bk n 8))) (Nat.mul 2 (bk n 10))) (Nat.mul 2 (bk n 12))) (Nat.mul 2 (bk n 14))) (bk n 16)) (Nat.mul 3 (ind n 17))) (ind n 18)) (Nat.mul 3 (ind n 19))) (ind n 20)) (Nat.mul 2 (ind n 21))) (ind n 23)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (bk n 3) (Nat.mul 3 (bk n 5))) (Nat.mul 4 (bk n 7))) (Nat.mul 4 (bk n 9))) (Nat.mul 3 (bk n 11))) (bk n 13)) (ind n 0)) (Nat.mul 4 (ind n 1))) (Nat.mul 11 (ind n 2))) (Nat.mul 22 (ind n 3))) (Nat.mul 33 (ind n 4))) (Nat.mul 49 (ind n 5))) (Nat.mul 58 (ind n 6))) (Nat.mul 70 (ind n 7))) (Nat.mul 70 (ind n 8))) (Nat.mul 72 (ind n 9))) (Nat.mul 65 (ind n 10))) (Nat.mul 53 (ind n 11))) (Nat.mul 43 (ind n 12))) (Nat.mul 25 (ind n 13))) (Nat.mul 18 (ind n 14))) (Nat.mul 4 (ind n 15))) (Nat.mul 3 (ind n 16))

def gfK : PLift ((allR 24 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 24, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 24) :
    1 * (b (n) : ℚ) + 2 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 1 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 2 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 3 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 2 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 4 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) + 2 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 4 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 2 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) - 3 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) + 2 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) - 1 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) + 2 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) + 1 * (if 16 ≤ n then (b (n - 16) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 4 + (if n = 2 then (1 : ℚ) else 0) * 11 + (if n = 3 then (1 : ℚ) else 0) * 22 + (if n = 4 then (1 : ℚ) else 0) * 33 + (if n = 5 then (1 : ℚ) else 0) * 49 + (if n = 6 then (1 : ℚ) else 0) * 58 + (if n = 7 then (1 : ℚ) else 0) * 70 + (if n = 8 then (1 : ℚ) else 0) * 70 + (if n = 9 then (1 : ℚ) else 0) * 72 + (if n = 10 then (1 : ℚ) else 0) * 65 + (if n = 11 then (1 : ℚ) else 0) * 53 + (if n = 12 then (1 : ℚ) else 0) * 43 + (if n = 13 then (1 : ℚ) else 0) * 25 + (if n = 14 then (1 : ℚ) else 0) * 18 + (if n = 15 then (1 : ℚ) else 0) * 4 + (if n = 16 then (1 : ℚ) else 0) * 3 - (if n = 17 then (1 : ℚ) else 0) * 3 - (if n = 18 then (1 : ℚ) else 0) * 1 - (if n = 19 then (1 : ℚ) else 0) * 3 - (if n = 20 then (1 : ℚ) else 0) * 1 - (if n = 21 then (1 : ℚ) else 0) * 2 - (if n = 23 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 24 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 24) : ℚ) + 2 * (if 2 ≤ q + 24 then (b (q + 24 - 2) : ℚ) else 0) - 1 * (if 3 ≤ q + 24 then (b (q + 24 - 3) : ℚ) else 0) + 2 * (if 4 ≤ q + 24 then (b (q + 24 - 4) : ℚ) else 0) - 3 * (if 5 ≤ q + 24 then (b (q + 24 - 5) : ℚ) else 0) + 2 * (if 6 ≤ q + 24 then (b (q + 24 - 6) : ℚ) else 0) - 4 * (if 7 ≤ q + 24 then (b (q + 24 - 7) : ℚ) else 0) + 2 * (if 8 ≤ q + 24 then (b (q + 24 - 8) : ℚ) else 0) - 4 * (if 9 ≤ q + 24 then (b (q + 24 - 9) : ℚ) else 0) + 2 * (if 10 ≤ q + 24 then (b (q + 24 - 10) : ℚ) else 0) - 3 * (if 11 ≤ q + 24 then (b (q + 24 - 11) : ℚ) else 0) + 2 * (if 12 ≤ q + 24 then (b (q + 24 - 12) : ℚ) else 0) - 1 * (if 13 ≤ q + 24 then (b (q + 24 - 13) : ℚ) else 0) + 2 * (if 14 ≤ q + 24 then (b (q + 24 - 14) : ℚ) else 0) + 1 * (if 16 ≤ q + 24 then (b (q + 24 - 16) : ℚ) else 0) =
      (if q + 24 = 0 then (1 : ℚ) else 0) * 1 + (if q + 24 = 1 then (1 : ℚ) else 0) * 4 + (if q + 24 = 2 then (1 : ℚ) else 0) * 11 + (if q + 24 = 3 then (1 : ℚ) else 0) * 22 + (if q + 24 = 4 then (1 : ℚ) else 0) * 33 + (if q + 24 = 5 then (1 : ℚ) else 0) * 49 + (if q + 24 = 6 then (1 : ℚ) else 0) * 58 + (if q + 24 = 7 then (1 : ℚ) else 0) * 70 + (if q + 24 = 8 then (1 : ℚ) else 0) * 70 + (if q + 24 = 9 then (1 : ℚ) else 0) * 72 + (if q + 24 = 10 then (1 : ℚ) else 0) * 65 + (if q + 24 = 11 then (1 : ℚ) else 0) * 53 + (if q + 24 = 12 then (1 : ℚ) else 0) * 43 + (if q + 24 = 13 then (1 : ℚ) else 0) * 25 + (if q + 24 = 14 then (1 : ℚ) else 0) * 18 + (if q + 24 = 15 then (1 : ℚ) else 0) * 4 + (if q + 24 = 16 then (1 : ℚ) else 0) * 3 - (if q + 24 = 17 then (1 : ℚ) else 0) * 3 - (if q + 24 = 18 then (1 : ℚ) else 0) * 1 - (if q + 24 = 19 then (1 : ℚ) else 0) * 3 - (if q + 24 = 20 then (1 : ℚ) else 0) * 1 - (if q + 24 = 21 then (1 : ℚ) else 0) * 2 - (if q + 24 = 23 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 24) : ℤ) = -2 * b (q + 22) + b (q + 21) - 2 * b (q + 20) + 3 * b (q + 19) - 2 * b (q + 18) + 4 * b (q + 17) - 2 * b (q + 16) + 4 * b (q + 15) - 2 * b (q + 14) + 3 * b (q + 13) - 2 * b (q + 12) + b (q + 11) - 2 * b (q + 10) - b (q + 8) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 24 - 2 = q + 22 from Nat.add_sub_assoc (by decide : 2 ≤ 24) q, show q + 24 - 3 = q + 21 from Nat.add_sub_assoc (by decide : 3 ≤ 24) q, show q + 24 - 4 = q + 20 from Nat.add_sub_assoc (by decide : 4 ≤ 24) q, show q + 24 - 5 = q + 19 from Nat.add_sub_assoc (by decide : 5 ≤ 24) q, show q + 24 - 6 = q + 18 from Nat.add_sub_assoc (by decide : 6 ≤ 24) q, show q + 24 - 7 = q + 17 from Nat.add_sub_assoc (by decide : 7 ≤ 24) q, show q + 24 - 8 = q + 16 from Nat.add_sub_assoc (by decide : 8 ≤ 24) q, show q + 24 - 9 = q + 15 from Nat.add_sub_assoc (by decide : 9 ≤ 24) q, show q + 24 - 10 = q + 14 from Nat.add_sub_assoc (by decide : 10 ≤ 24) q, show q + 24 - 11 = q + 13 from Nat.add_sub_assoc (by decide : 11 ≤ 24) q, show q + 24 - 12 = q + 12 from Nat.add_sub_assoc (by decide : 12 ≤ 24) q, show q + 24 - 13 = q + 11 from Nat.add_sub_assoc (by decide : 13 ≤ 24) q, show q + 24 - 14 = q + 10 from Nat.add_sub_assoc (by decide : 14 ≤ 24) q, show q + 24 - 16 = q + 8 from Nat.add_sub_assoc (by decide : 16 ≤ 24) q, show 2 ≤ q + 24 from le_trans (by decide : 2 ≤ 24) (Nat.le_add_left 24 q), show 3 ≤ q + 24 from le_trans (by decide : 3 ≤ 24) (Nat.le_add_left 24 q), show 4 ≤ q + 24 from le_trans (by decide : 4 ≤ 24) (Nat.le_add_left 24 q), show 5 ≤ q + 24 from le_trans (by decide : 5 ≤ 24) (Nat.le_add_left 24 q), show 6 ≤ q + 24 from le_trans (by decide : 6 ≤ 24) (Nat.le_add_left 24 q), show 7 ≤ q + 24 from le_trans (by decide : 7 ≤ 24) (Nat.le_add_left 24 q), show 8 ≤ q + 24 from le_trans (by decide : 8 ≤ 24) (Nat.le_add_left 24 q), show 9 ≤ q + 24 from le_trans (by decide : 9 ≤ 24) (Nat.le_add_left 24 q), show 10 ≤ q + 24 from le_trans (by decide : 10 ≤ 24) (Nat.le_add_left 24 q), show 11 ≤ q + 24 from le_trans (by decide : 11 ≤ 24) (Nat.le_add_left 24 q), show 12 ≤ q + 24 from le_trans (by decide : 12 ≤ 24) (Nat.le_add_left 24 q), show 13 ≤ q + 24 from le_trans (by decide : 13 ≤ 24) (Nat.le_add_left 24 q), show 14 ≤ q + 24 from le_trans (by decide : 14 ≤ 24) (Nat.le_add_left 24 q), show 16 ≤ q + 24 from le_trans (by decide : 16 ≤ 24) (Nat.le_add_left 24 q), show ¬ q + 24 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 17 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 17 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 18 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 18 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 19 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 19 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 20 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 20 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 21 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 21 < 24) (Nat.le_add_left 24 q)), show ¬ q + 24 = 23 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 23 < 24) (Nat.le_add_left 24 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = C 1 * A + C 2 * (A * X ^ 2) - C 1 * (A * X ^ 3) + C 2 * (A * X ^ 4) - C 3 * (A * X ^ 5) + C 2 * (A * X ^ 6) - C 4 * (A * X ^ 7) + C 2 * (A * X ^ 8) - C 4 * (A * X ^ 9) + C 2 * (A * X ^ 10) - C 3 * (A * X ^ 11) + C 2 * (A * X ^ 12) - C 1 * (A * X ^ 13) + C 2 * (A * X ^ 14) + C 1 * (A * X ^ 16) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (-X ^ 23 - 2 * X ^ 21 - X ^ 20 - 3 * X ^ 19 - X ^ 18 - 3 * X ^ 17 + 3 * X ^ 16 + 4 * X ^ 15 + 18 * X ^ 14 + 25 * X ^ 13 + 43 * X ^ 12 + 53 * X ^ 11 + 65 * X ^ 10 + 72 * X ^ 9 + 70 * X ^ 8 + 70 * X ^ 7 + 58 * X ^ 6 + 49 * X ^ 5 + 33 * X ^ 4 + 22 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 4 + X ^ 2 * C 11 + X ^ 3 * C 22 + X ^ 4 * C 33 + X ^ 5 * C 49 + X ^ 6 * C 58 + X ^ 7 * C 70 + X ^ 8 * C 70 + X ^ 9 * C 72 + X ^ 10 * C 65 + X ^ 11 * C 53 + X ^ 12 * C 43 + X ^ 13 * C 25 + X ^ 14 * C 18 + X ^ 15 * C 4 + X ^ 16 * C 3 - X ^ 17 * C 3 - X ^ 18 * C 1 - X ^ 19 * C 3 - X ^ 20 * C 1 - X ^ 21 * C 2 - X ^ 23 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 23 - 2 * X ^ 21 - X ^ 20 - 3 * X ^ 19 - X ^ 18 - 3 * X ^ 17 + 3 * X ^ 16 + 4 * X ^ 15 + 18 * X ^ 14 + 25 * X ^ 13 + 43 * X ^ 12 + 53 * X ^ 11 + 65 * X ^ 10 + 72 * X ^ 9 + 70 * X ^ 8 + 70 * X ^ 7 + 58 * X ^ 6 + 49 * X ^ 5 + 33 * X ^ 4 + 22 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 24 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 24 := ⟨n - 24, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 23 - 2 * X ^ 21 - X ^ 20 - 3 * X ^ 19 - X ^ 18 - 3 * X ^ 17 + 3 * X ^ 16 + 4 * X ^ 15 + 18 * X ^ 14 + 25 * X ^ 13 + 43 * X ^ 12 + 53 * X ^ 11 + 65 * X ^ 10 + 72 * X ^ 9 + 70 * X ^ 8 + 70 * X ^ 7 + 58 * X ^ 6 + 49 * X ^ 5 + 33 * X ^ 4 + 22 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 23 < n → (a n : ℤ) = -2 * a (n - 2) + a (n - 3) - 2 * a (n - 4) + 3 * a (n - 5) - 2 * a (n - 6) + 4 * a (n - 7) - 2 * a (n - 8) + 4 * a (n - 9) - 2 * a (n - 10) + 3 * a (n - 11) - 2 * a (n - 12) + a (n - 13) - 2 * a (n - 14) - a (n - 16) := Count.recur

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 + 1) ^ 2 * (X ^ 4 + 1) * (X ^ 2 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 23 - 2 * X ^ 21 - X ^ 20 - 3 * X ^ 19 - X ^ 18 - 3 * X ^ 17 + 3 * X ^ 16 + 4 * X ^ 15 + 18 * X ^ 14 + 25 * X ^ 13 + 43 * X ^ 12 + 53 * X ^ 11 + 65 * X ^ 10 + 72 * X ^ 9 + 70 * X ^ 8 + 70 * X ^ 7 + 58 * X ^ 6 + 49 * X ^ 5 + 33 * X ^ 4 + 22 * X ^ 3 + 11 * X ^ 2 + 4 * X + 1 ∧
    ∀ n : ℕ, 23 < n → (a n : ℤ) = -2 * a (n - 2) + a (n - 3) - 2 * a (n - 4) + 3 * a (n - 5) - 2 * a (n - 6) + 4 * a (n - 7) - 2 * a (n - 8) + 4 * a (n - 9) - 2 * a (n - 10) + 3 * a (n - 11) - 2 * a (n - 12) + a (n - 13) - 2 * a (n - 14) - a (n - 16) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a313161

theorem OMA.solution : type_of% @OMA.S_oeis_a313161.main :=
  OMA.S_oeis_a313161.conjecture
