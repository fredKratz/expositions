import OMAStatements.S_oeis_a313217

namespace OMA.S_oeis_a313217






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
  | 0 => 47097869523214044
  | 1 => 33007706180471993
  | 2 => 43234551823562888
  | 3 => 38430785539705224
  | 4 => 52520880162970283
  | 5 => 52539645143452058
  | 6 => 33026471160953768
  | 7 => 37810372684270778
  | 8 => 48037218327361673
  | 9 => 47736978639653273
  | 10 => 42933212355795609
  | 11 => 38130545851996824
  | 12 => 52220640475261883
  | 13 => 47718213659171498
  | 14 => 42595442707123659
  | 15 => 37829137664752553
  | 16 => 47399208990981323
  | 17 => 33326710848662168
  | 18 => 42632972668087209
  | 19 => 47417973971463098
  | _ => 0

/-- The potential t is Ac t * x + Bc t * y + Cc s t at (x, y, s) (packed tables). -/
def Ac (i : Fin 14) : ℤ := tget 19555552174110292 4 8 i.val

def Bc (i : Fin 14) : ℤ := tget 48676327443800902 4 8 i.val

def Cc (s : Fin 20) (i : Fin 14) : ℤ := tget (CcT s.val) 4 8 i.val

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
def R0N (s : Fin 20) : ℕ := tgetN 859696906533026243999568643667 5 s.val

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
  ⟨(tget 21995790118890912569379303040092605156628200208490591102184190902541 4 0 (t.val * 4 + k.val)).toNat % 14, Nat.mod_lt _ (by norm_num)⟩

/-- The slot k of t holds another potential. -/
def real (t : Fin 14) (k : Fin 4) : Bool := decide (nb t k ≠ t)

/-- The potential t is a facet: a slot on each side cannot both come within 1 of t beyond R0c. -/
def facetB (t : Fin 14) : Bool := decide (tget 11513 1 0 t.val = 1)

/-- The potential j is neither t nor in a slot of t. -/
def nonadj (t j : Fin 14) : Bool :=
  decide (j ≠ t) && decide (j ≠ nb t 0) && decide (j ≠ nb t 1) && decide (j ≠ nb t 2) && decide (j ≠ nb t 3)

/-- Certificates of the far facts, the same for every class: for maximal potential t and a potential
j that is not a neighbor of t, the fields k1, k2, m1, m2, m0, mj of entry t * 14 + j give the facts
pot k1 ≤ pot t, pot k2 ≤ pot t, R0c s + 1 ≤ pot t and pot t ≤ pot j + 1 with multipliers m1, m2, m0, mj. -/
def fd (t j : Fin 14) (f : ℕ) : ℤ := tget 604366744233595572729060693716165690076987254481539993195693726596511749806993721530426325927156248947240784517766075093304461191165244044920751047946475575597366410236416075045656864599007162194074457092385812467434257418885694763425951309319332345126947133997957571389582057379383598678149144916541498502263646379475760374007069465593679846222787063975399118911432202799436679431969224482694317265515448822582946043251453845065075231606561647675048929945893387229988771741055196249438131853491479963937515328671641978422863182843429226303742409931612669633110486536894557612331483715067895206703693536870830923224724072662487667895712919774882127459444031994414192049507354763933048411462167886625827566889984595293516269149574518841061552628730226119849616985491925620706505733067654233517165590384471256681477780378930462917263661394473344381652243474204067301102077263163239403968971984689391537673689776991818792004726691429045773363478554240628841466351632238115191162202693159510958343360210543161569401770121276790854939180357300101920394442707020149310660979170460423854107749128998544167668464732766673113303546798381485857189640599945567877325739580671417408578884015987759479281559358206238187716173045476496028420765110448978161315220425071877468491570125860045910709466029676290577980677903620899528204034794269668631776870908877784949851269021694243708320456394970162802811673249741572466798227484541228048339528461901826199031565482989626745783212296367402753282079403834386902552658974710776004274766418732693699170907856749012793797717737533568957596876335998324530913194578570759393942999596137486809267393709758094867015342152801358478718504086205810425322034129172764135009851070902526104415359512329784027502131008954495731486465733682774988393778884941332421498823101476618049064626738154804218720881594598395445961537361146906800489995973164559254732769780444411970512233974774910569430664586451933157862232359781879889522295130118433122872609316470241517670425258625464592720551779755677482253301349327681738472392577745053302147889094014109019454914579075425098150144012820141884117705445704672777773863333983971382281981181315423991970502129642161644541755842217286875013486798520161881110237596590904824717315426835916378919052064644943351221373034789682522851574815220016169681573845152856251768185757226705258688528546144651265148470560042893230885729652580035644383970679750657148716102819730200533429791099584925643883443983484347040809882755136 7 64 ((t.val * 14 + j.val) * 6 + f)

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
def sd (t : Fin 14) (i f : ℕ) : ℤ := tget 27302482936694811924843156686593725243408524932460598209032694746444243575590099235239972429649161273230853455058331160325260076620893271206578386361126344508369452503684670562443730312274981979781627773238558766957541992842517286564962430231619238028141981925078119845505839644889132880874555646465278939132792940138406699992719914418892987525438889286393154065973325535355056829800770070528127725313768554202637167457141382294372850349803413943385243430011991765149867660935291365374630618586087659055136 6 32 ((t.val * 4 + i) * 5 + f)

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
def srcv (p : ℕ) : ℕ := tgetN 1740163189068604628811107130138990975537852389177635908018629310276614203014347554155204306495895034957732092368747834614384344170496 5 p

def tgtv (p : ℕ) : ℕ := tgetN 1642580996493315561483996550663099287787506797950656592941927427118459935784817731642354787768129050550344311829781002039121972500641 5 p

def tgtF (p : ℕ) : Fin 20 := ⟨tgtv p % 20, Nat.mod_lt _ (by norm_num)⟩

def dxv (p : ℕ) : ℤ := tget 4892797047579506554403161933733361112783275833320707042360307222072149501605042761002212362181712596797319 4 8 p

def dyv (p : ℕ) : ℤ := tget 4892797047445485891436417908125112045902279516781863970501183356578834136508656993128579239396871268501624 4 8 p

/-- dlv p j + 8, as a natural number (the rule checks compare naturals). -/
def dlvN (p : ℕ) (j : Fin 14) : ℕ := tgetN 13965890848331119172896216182714217021375266919698687688154586190419881219077648204111909954105718768277871253083525072833483729273367181274446421532335162870122065535230065860155217603322335999990963290539197020335783201816940531262910737803535520640343311631850835499492093280819418296810382769411516752049489684844645737190379605527653615284791988473245014800160714773552621747930304682818474398859290945137790547128151016724715876737575479422082458664782676121106626353992825097516256801474286120691462304968877888190098203224418759230271515516240353318177768346083840043027350655917486176883893156228467133689224747489436400984875403989505575791471942038957882354930662119201009994160440689177736334247176856634848694804514920631455651672379532516710596573713522481246849084092293057375951556615514072165852192863725458938374362398817778506381647200537392926498136846160227793541161709356945170219055957393019871348908608673896162460860647010153052142123327024414018371804457168545895992665740383591135041404355694871489733909287658039063008203972380988379177165146599877287362325485625100187944703640116000264251851677825048722773899014174302040484449944989185298089823404842938945331247460005359609016941389644018655033800214610539614759669785724723830052076482477838803786557361556596521637234906368378608479058848269937360780465432496597424755127679135625636429620475180475364365797982487778910346174158114455671992615732432857462497818653555156552754229906684697997517293721 4 (p * 14 + j.val)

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
def ruleT : ℕ := 416821639248632484225459139752419494284987259617697260728814037161649984812387251590783742333035206479520564363119729442606490088477524947462012215996683223140016671467843763145309558477640646604694916714267180377118563381755438082551738255066325507206961300415586346843871082878282568080129125540439209610833988801369366738513683832948598124777694418727000573346534336881015238722869862539485053911996786135043970596517251069856336028328311669367464117194352018903844788668037446761461586502076436372387710921090549639944501501201176694429688584906604130755558530256636662427543377692756967463443581671405991791422210734839167913950873022719590043240343514348785359339317896516928134211675327988564995904206004386201358970601615858081642267556186227044703655574153224260112800410849851271009995297733158787930913932776998008242342689580291482383136274364568328679016795700479729348324637394938118324080687040391683044408399650671348337545216310294993453822991029506466114238039822329307392792857579151862563962103333969169693244560435837140155445953606082857567116282114143975063558471252088962553187836816460407902402221621543105470048296741920733582784142800298298414870949418187761800073896505671714282149342170389502008394812541896811344001156353714099630471232398809032797024124827904852680635381232366415161418012416048426361528332979430064929155217847274453265522808629029767068327536743802161499449450708999286776127832111095539280753542299721458456615664936396860236855963728983667908054336563853777034385140396198508427194839063585171580999140025638168836567514536182927620264992851493731625166728150603226849170677156696973006382848725287750800848279778564122680768311643967722191430251878513491443604634572125102466575503617737936180279138420663962934700952409620165560526357240316679895024556644747453539132573083715878970183252525336739988822949130038051967881971577597289509608645596411883808108760745372574910875160677538794651589970524651137665981317861888869259614529279078185368713787794915786734962070136501573433938699785222056873164881401297218853400483484155051278321631809426221453034212054312211012847446747836467446063271661549347490339728540289371727852513046300170198234538554048693744141686012088119728141586593081719488890815269605450123925698553864245210291135273132346878747241187251140162047568776965092111981207497887655715454816179412797854076064104276833452522849777396504096698135577388168696455116380627654520951174063232718513153787663769393438855399468270553009592529118967963800941809848709866599155737716297611666127386981838309743024321729189401361789698298306835991867989689868982920827942315584782824756283137380225863218367676863722408790598713234443302617553724571676888730720466114027171871499136544514468602307453526427629976715697007761564747848068884099605563988558115509871401977479999726618610738502083887701239388500414536578921595131972445916944770481997789061192868429751598685854862418145051458047198944255693526231602780449069578422251474916379631184053094882561270471267391179833872990270192167505785458704332451288209980365513308133045345635023202276614964643061058320657378421259901304223225686507241153863797197071951945664766145105008627136897457853568997930037012037869625214801466032783545417709941943710600033155782519546482036847930491645972885742571787684085965296198485602390544758923809165465151378334594970772368005208120073843755620806793655925438725310505697783473421958326097094661060027459188996709373575361287377396179552536483550084653852953140192345450356014014022438115992015306390617080120445975563902025488664092193960512038026499679539407159049569446788225164081761534867437652971075455601569759523570544255110706677070238554406330253929387263936145691356791484316917142728142651774042849151354489095061244274550899404880770615558471357971568416187628060225781380275688364293705736664784210152979691122204146646085100319864012722530470363794866043217610277735228250470664038314860473822783055451923383266092360970778771132337104221223418075922841857570318008681540582499366424509377916010162346593954234588787502942800384182911527783024056429245789205408064236408074952707979588125450169680359855485944666213797133758615412263188429336037775467889692888217968704046711762570146971186440339354406384910986853268773181765311692678964375999071319751855454732095256084876120534396217639210966168535120115625058677231096643610409384432169836823620561414312910116660017987758029804271127538944240790227899000413190714797225004456219895377117064558103991522673407896320836640674115695843400404899128929752082923296032946609268041195841446309165524064016198583028634482475842688514276904392352477439623267882753160309191494673061092668391602940319342371992034750014504490737358483696736820937505552831891111768669277375525165256282334744447924325636611281316726155840749558793665615977215684046672261443844165346950071433809481134574977982098299819416846942097548236132192708530194487472129957769838696749596207002568744458731978782318761303559206653318150127247430189719738123634496110701676471202686754423077790764979123389644645013694662144141753224418813658870407441632094103510148337258778358037810806157248305634250600485109335821791020874129170042755247065499685410663509691240253953874026968910800210847187887662594688339370655503617261959979248442746828469307259370988340274344953367301082828325860014925742777473286162640359216788103658365123971680309758141234589311255275148399305203489332679777907469235657349689638436289817786395853374308466414059260388601601714656995652298214498678633731467675063096645513814843031732379812252504584112044535124582706053380218569881272769480260305075506040680038234236466369712426376089610862857262843710324597989400545195625640299441690629532514163614383090368347877058346354532100772674509723125767639064289993426215487745760886668710638890166888292369518658975280389905845212663966354926697670758326514817132580723191821429580950638654525453610072427747167256091634744231239456016824078899898603641667895863154748845973915887658533140805305223
def ruleV : ℕ := 2876550605862960306676170151663156373507774376696099744274867276322655802880016271587842072218274334284353169123862209378277869296264925616261922445267295339999810065733248674738813760013347928158662949472768100874294032726197740383534181813405033763851386082832392867951799463488162918361225127798326854256854774213922959342289845871718492337899860369812693615977643735690215718651771395629002374070131335443109458029258893778772813699928416425278329890479039098301537938603465149024367136814552366613199760188622910717166102914321081957282650509259159685128333307178386173919001035539549137027431612585015092763941895428876169515731519149768913694477279962578670900976087367452158362299826511044553043748777159193379396841998157414021918546533231636427241331336134842478296848099822392781953104638829340451293488775339140767353288865720282777226150820420521407439000631568238081002544805951833622680201124060521311658339470102835725461018841838967899167435376805280824091772769342815823040056595299336892040635537400448229582500801940234185611777954847193571046036949877920815382528

def rword (s : Fin 20) (t : Fin 14) (c0 c1 c2 c3 : ℕ) : ℕ :=
  tgetN ruleV 36 (tgetN ruleT 7 (Nat.add (Nat.mul s.val 144) (Nat.add (tgetN 2829593419975499829129352537179392 8 t.val) (tgetN 43476563273415102077173065136192483950572624297547087812876311787320535965489258945519088841464544794585963508620195448550696014083767264192924827144594399639361359643754005717025267323145541223125066665378081318843262916173756322188356700947419852979921117064447166880150112914323256932956706207877570144899895306004728685008013763101448649543501034056235379022399757308554919930852973324084056430878466197246092416532319245757636717826489543435493759756300278089248701389276662239748557366060983682134495403943291629347645043825533549357096772805837275422428544307406051886017439396601706398023875982409542502214127718520870470682424401689887494375478109484146089598491569476119931690788559941169429041126392637848079477362745810737534374446238750480024365876562518547355605579237381439891824291569600892146826429157152508822329284349343591905739251630959680703956989641496798446875079861308682593828341822871862949746130349170037608745168859507459199701710977164658122528785669072505902286763182677530767193471872363073443067932133406519619276637970695309715270437216383485528635557440176881998783594116745839880640764531756495942941986773733532708698861011619603750432923448212357696980031123541005807078640822235633726552473521565040153474304790565579541626387126380253698822429638350134536909173236310963310895422644991789005255752831168479904300166486294878972842498392564499600815746970546259655402541558966202483892108396147411489670979717244044358678660322423118127917062592556697731140576627969214759636736581407189808552054110544363940312560748300071449424639948272046014707183675523175588529535893635072 5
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
  Nat.blt (re s t c0 c1 c2 c3) 88 && Nat.beq (srcv (re s t c0 c1 c2 c3)) s.val && Nat.ble (Nat.add (dlvN (re s t c0 c1 c2 c3) t) 1) 8 &&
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

theorem E_len : E.length = 88 := by
  decide +kernel

/-- The edge at position p of E, read from the tables. -/
theorem edge_of (p : ℕ) (hp : p < 88) : ∃ e ∈ E, e.1.val = srcv p ∧ e.2.1.val = tgtv p ∧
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
def BXn (s : Fin 20) : ℕ := tgetN 818976026524834597 3 s.val

def BYn (s : Fin 20) : ℕ := tgetN 491856875146295003 3 s.val

theorem nb_c0 : ∀ s : Fin 20, 0 < 2 * (Cc s 0 - (R0c s)) + 2 * (Cc s 13 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 16 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c0 : ∀ s : Fin 20, 0 < 2 * (Cc s 4 - (4)) + 6 * (Cc s 13 - (4)) + 0 * (Cc s 0 - (4)) + 22 * (2) := by
  decide +kernel

theorem nb_c1 : ∀ s : Fin 20, 0 < 2 * (Cc s 6 - (R0c s)) + 2 * (Cc s 7 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 16 * ((BXn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c1 : ∀ s : Fin 20, 0 < 5 * (Cc s 6 - (4)) + 2 * (Cc s 9 - (4)) + 0 * (Cc s 0 - (4)) + 24 * (2) := by
  decide +kernel

theorem nb_c2 : ∀ s : Fin 20, 0 < 3 * (Cc s 3 - (R0c s)) + 1 * (Cc s 5 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 22 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c2 : ∀ s : Fin 20, 0 < 4 * (Cc s 4 - (4)) + 1 * (Cc s 13 - (4)) + 0 * (Cc s 0 - (4)) + 22 * (2) := by
  decide +kernel

theorem nb_c3 : ∀ s : Fin 20, 0 < 1 * (Cc s 10 - (R0c s)) + 1 * (Cc s 11 - (R0c s)) + 0 * (Cc s 0 - (R0c s)) + 12 * ((BYn s : ℤ) + 1) := by
  decide +kernel

theorem sb_c3 : ∀ s : Fin 20, 0 < 4 * (Cc s 10 - (4)) + 1 * (Cc s 13 - (4)) + 0 * (Cc s 0 - (4)) + 26 * (2) := by
  decide +kernel

theorem nn_c : ∀ s : Fin 20, 0 < 4 * (Cc s 6 - (-1)) + 4 * (Cc s 13 - (-1)) + 0 * (Cc s 0 - (-1)) + 0 * (0) := by
  decide +kernel

/-- Every vertex of class s with F at most R0c s lies in the near box of class s. -/
theorem near_box (x y : ℤ) (s : Fin 20) (hF : F (x, y, s) ≤ R0c s) :
    -(BXn s : ℤ) ≤ x ∧ x ≤ BXn s ∧ -(BYn s : ℤ) ≤ y ∧ y ≤ BYn s := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 0 13 0 (R0c s) 2 2 0 (1) (0) ((BXn s : ℤ) + 1) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 7 0 (R0c s) 2 2 0 (-1) (0) ((BXn s : ℤ) + 1) 16 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 3 5 0 (R0c s) 3 1 0 (0) (1) ((BYn s : ℤ) + 1) 22 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 10 11 0 (R0c s) 1 1 0 (0) (-1) ((BYn s : ℤ) + 1) 12 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nb_c3 s⟩ (u _) (u _) (u _) (by omega)

/-- Every vertex with F at most 4 lies in the cells |x| ≤ 1, |y| ≤ 1. -/
theorem small_box (x y : ℤ) (s : Fin 20) (hF : F (x, y, s) ≤ 4) :
    -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 := by
  have u := fun k => (le_F (x, y, s) k).trans hF
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc
  · exact farkas_ub x y s 4 13 0 (4) 2 6 0 (1) (0) (2) 22 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c0 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 6 9 0 (4) 5 2 0 (-1) (0) (2) 24 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c1 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 4 13 0 (4) 4 1 0 (0) (1) (2) 22 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c2 s⟩ (u _) (u _) (u _) (by omega)
  · exact farkas_ub x y s 10 13 0 (4) 4 1 0 (0) (-1) (2) 26 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, sb_c3 s⟩ (u _) (u _) (u _) (by omega)

theorem F_nonneg (v : V) : 0 ≤ F v := by
  obtain ⟨x, y, s⟩ := v
  by_contra hc
  have u := fun k => (le_F (x, y, s) k).trans (show F (x, y, s) ≤ -1 by omega)
  exact farkas_ub x y s 6 13 0 (-1) 4 4 0 (0) (0) (0) 0 ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide +kernel, by decide +kernel, nn_c s⟩ (u _) (u _) (u _) (by norm_num)

/-- The vertices near v0 where the graph distance is not the largest potential, with the distance. -/
def O : List (V × ℤ) :=
  [((0, 0, 3), 0),
    ((0, 0, 10), 1),
    ((0, 0, 11), 1),
    ((0, 0, 18), 2)]

/-- The cells (x, y) of the vertices of O. -/
def obox (x y : ℤ) : Bool := decide (0 ≤ x ∧ x ≤ 0 ∧ 0 ≤ y ∧ y ≤ 0)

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

/-- The vertex o of O has F and fv below 4 and fv nonnegative, and fv changes by at most one
along the edges at o. -/
def OokB (o : V × ℤ) : Bool :=
  decide (F o.1 < 4 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 4) && E.all fun e =>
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

theorem Ook_all (k : Fin 4) : Ook k = true := by
  fin_cases k
  exacts [Ook0_dec.down, Ook1_dec.down, Ook2_dec.down, Ook3_dec.down]

theorem O_len : O.length = 4 := by
  decide +kernel

/-- The vertices of O have F and fv below 4 and fv nonnegative, and fv changes by at most one
along the edges at the vertices of O. -/
theorem O_ok : ∀ o ∈ O, F o.1 < 4 ∧ 0 ≤ fv o.1 ∧ fv o.1 < 4 ∧ ∀ e ∈ E,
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

def R0c_ge_dec : PLift (∀ s, 4 ≤ R0c s) := ⟨by
  decide +kernel⟩

theorem R0c_ge : ∀ s, 4 ≤ R0c s := R0c_ge_dec.down

/-- The near check computes the potentials as differences of natural numbers: at the cell (a, b) of
the near box of class s, pot = potP - potQ. -/
def apN (i : Fin 14) : ℕ := tgetN 1402048512 3 i.val

def amN (i : Fin 14) : ℕ := tgetN 2413771621020 3 i.val

def bpN (i : Fin 14) : ℕ := tgetN 1433113985024 3 i.val

def bmN (i : Fin 14) : ℕ := tgetN 683362 3 i.val

def kpN (s : Fin 20) (i : Fin 14) : ℕ := tgetN 13477309787651757158897170031683867233222125293270527293586057518460590891302384011755900912135928580187442423871884677330003941773367365105057874372089019226076846993120300906043273462370677347305803426377899817531135754671626764442586055488236939896940091361230799943825005008898323437951800612172195283138615659555923360382677654734006021930112802578822873587122529719047510873710298503054650023721737270052309424375297335745031287137883946207811709406356672719228189765333730426541114693655864162777118 6 (Nat.add (Nat.mul s.val 14) i.val)

def kmN (s : Fin 20) (i : Fin 14) : ℕ := tgetN 2952125667923485142582426764446162051857082005339577702326849715664043732081043534912574452801868623809249948113676394959262629957696259051153904815085943310407369182685007470056395752767574810869722535983500752026333469355126270500822935891024903249697640657414393396046504752081816587495361640649231809393466203295803381314333243102028675353246321024099976024341237798889652174564984704705967518221815406409226054516578552682765803933191754794367328741892087350921278275771658366214120872238108377088 6 (Nat.add (Nat.mul s.val 14) i.val)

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

theorem FPn_val (s : Fin 20) (a b p : ℕ) (hp : p < 88) (hs : srcv p = s.val) :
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

theorem fvNn_eq (s : Fin 20) (a b p : ℕ) (hp : p < 88) (hs : srcv p = s.val) :
    fvNn s a b p = fv ((a : ℤ) - BXn s + dxv p, (b : ℤ) - BYn s + dyv p, tgtF p) := by
  unfold fvNn
  split_ifs with h
  · rfl
  · rw [fv_out _ _ _ h, ← FPn_val s a b p hp hs, Int.subNatNat_eq_coe]

/-- For each class s and each cell of its near box with F at most R0c s, other than v0, the position
in E of an edge along which fv decreases. -/
def nearT (s : ℕ) : ℕ :=
  match s with
  | 0 => 2582328682099893101398346974832012581935508461777156968876254476002451441520329864404514716701474356379278123232391069696
  | 1 => 13686502778230429650566284988401969901141009815809255460268696430758373670285134438219636628111097154358950683545627274644553728
  | 2 => 213190549941675869854519666624730176607996887946830396428475181724562580515806664209793203019407828516037543779771473750654976
  | 3 => 93854655512351217601030918047147333740058267003522908211668036907118872826524762967422910601322912276422012625568671866230652523356082081601098256129982464
  | 4 => 13837695771699527948326588185607386574437364147531173795015293911204991175099353209712054141535614908044817243685398389121468141395076761208120920930982559744
  | 5 => 140781983264429531616781028135299565116288801115645750144327560724493039730847633428728105243514609829794407089137455878019569596195483311723969963569971200
  | 6 => 68246426635937692931394218457745471804551202847757711904662381559203668798182448279046459017480508133842765077278748251563409408
  | 7 => 81886324966004289608210226369738132669417725294494009364959495865100046075892776256792975062688387239246674676338537507617505280
  | 8 => 92786146307404785610372597359792352502505859108372727715856063589992644667685190637076591545293862188584263540961232836578246656
  | 9 => 1251017243287733034473261046160048069407675559081268947217858975119808951943705214777819136
  | 10 => 39783270595136690174711578259374709538176438456407483981337441398393576829549290967783589295959962164649693117356790398568339208049353773911603383190922723328
  | 11 => 7560477724714961159478031462189571972852027772150940205300712290585837380601008400246250491875714507358522653933255673888993242802395593005217202156549806392801340038233260018471691700253595068385984512
  | 12 => 362010814119068982859464043969230856956095807148942943595852340931285537085143292128509506403790845112982963796144748446571852649978117520490327901959356416
  | 13 => 1846064786287543033873569720468363172790246533135041797097726073993399646111472588190384128
  | 14 => 54482627524907493255123545792851602675879702985956724791919928269380548963227196879939163850331628467172655027019680698197670190901685109955183288600947064832
  | 15 => 23753307330757081521590339141464941694366458049792694862590623620257457904050131818176110705608754182639663198730905659748396351488
  | 16 => 61404774988689808447466246198602634140789978286043370199709841615463519064509957365363482404347865636885792171678248881486214504143024028819276090549915877376
  | 17 => 271217064443592184228928086176378663040627201955853287991100073649071744
  | 18 => 71783046817764142269351818172449643772891703195225724286003590127659749230681567445508161946504394430118934092360541083024625125886590393210813187386974928896
  | 19 => 72647902803570284731331994441876855970131066066802191755321807866702343627392368589358912674917591847342205424995805930653090514188946130373965349503430033408
  | _ => 0

def nearE (s : Fin 20) (a b : ℕ) : ℕ := tgetN (nearT s.val) 7 (a * (2 * BYn s + 1) + b)

/-- The near check of class s. -/
def nearOK (s : Fin 20) : Bool :=
  !repC s || (List.range (2 * BXn s + 1)).all fun a => (List.range (2 * BYn s + 1)).all fun b =>
    Nat.blt (Nat.add (R0N s) (FP s a b).2) (FP s a b).1 ||
      (Nat.beq a (BXn s) && Nat.beq b (BYn s) && Nat.beq s.val 3) ||
      (Nat.blt (nearE s a b) 88 && Nat.beq (srcv (nearE s a b)) s.val &&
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
    have hs0 : s = 3 := Fin.ext h4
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

/-- From n = 4 on, the coordination sequence counts the level set F = n. -/
theorem a_eq_F (n : ℕ) (hn : 4 ≤ n) : a n = Set.ncard {v : V | (F v).toNat = n} := by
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
def boxS (s : Fin 20) : Finset V :=
  (Finset.range 3 ×ˢ Finset.range 3).map
    ⟨fun p => ((p.1 : ℤ) - 1, (p.2 : ℤ) - 1, s), fun a b h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)⟩

theorem boxS_cls (s : Fin 20) (v : V) (h : v ∈ boxS s) : v.2.2 = s := by
  rw [boxS, Finset.mem_map] at h
  obtain ⟨p, -, rfl⟩ := h
  rfl

theorem mem_boxS (v : V) (h : (fv v).toNat ≤ 4) : v ∈ boxS v.2.2 := by
  obtain ⟨x, y, s⟩ := v
  have hb : F (x, y, s) ≤ 4 := by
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

/-- Up to n = 4, a n counts the cells of the boxes where fv = n. -/
theorem a_small (n : ℕ) (hn : n ≤ 4) : a n = ∑ s : Fin 20, ((boxS s).filter fun v => (fv v).toNat = n).card := by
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

/-- The number of vertices of class s at distance n, for n < 4. -/
def smallT (s : Fin 20) (n : ℕ) : ℕ := tgetN 731109046248677894281976684582266110782002696256 2 (Nat.add (Nat.mul s.val 4) n)

/-- The kernel's count of the cells of the box of class s by fv. -/
def smallOK (s : Fin 20) : Bool :=
  (List.range 4).all fun n => decide (((boxS s).filter fun v => (fv v).toNat = n).card = smallT s n)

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

/-- The coordination sequence below n = 4. -/
theorem small_vals : (List.range 4).map a = [1, 4, 9, 15] := by
  have hc : ∀ n ∈ List.range 4, a n = ∑ s : Fin 20, smallT s n := by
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
from below, and for n ≥ 17 the other facets lie below by Farkas certificates (`certG_ok`,
`certC_ok`). So each piece is an interval of integers (`piece_eq`), the sphere size is a sum of floor
quotients (`cnt_eq_S`), and shifting n by 420 moves every quotient by an integer (`inner_shift`,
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
def AW (i : ℕ) : ℕ := tgetN 19555552174110292 4 i

def BW (i : ℕ) : ℕ := tgetN 48676327443800902 4 i

def CW (s i : ℕ) : ℕ := tgetN (CcT s) 4 i

theorem A_W (i : Fin 14) : Ac i = (AW i.val : ℤ) - 8 := by rw [Ac, tget, Int.subNatNat_eq_coe]; rfl

theorem B_W (i : Fin 14) : Bc i = (BW i.val : ℤ) - 8 := by rw [Bc, tget, Int.subNatNat_eq_coe]; rfl

theorem C_W (s : Fin 20) (i : Fin 14) : Cc s i = (CW s.val i.val : ℤ) - 8 := by rw [Cc, tget, Int.subNatNat_eq_coe]; rfl

def gcV (k : ℕ) : ℕ := ctabN 156607830 2 k

def gcN (k : ℕ) : ℤ := (gcV k : ℤ)

def gc (i : Fin 14) : ℤ := gcN i.val

def ApV (k : ℕ) : ℕ := ctabN 572014412865 3 k

def ApN (k : ℕ) : ℤ := (ApV k : ℤ) - 3

def Ap (i : Fin 14) : ℤ := ApN i.val

def BpV (k : ℕ) : ℕ := ctabN 34565048359715109 4 k

def BpN (k : ℕ) : ℤ := (BpV k : ℤ) - 6

def Bp (i : Fin 14) : ℤ := BpN i.val

def alV (k : ℕ) : ℕ := ctabN 1317502759706 3 k

def alN (k : ℕ) : ℤ := (alV k : ℤ) - 2

def al (i : Fin 14) : ℤ := alN i.val

def beV (k : ℕ) : ℕ := ctabN 173703488 2 k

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
(pot_i ≤ pot_j) plus cf0 times (17 ≤ pot_i) is a contradiction, for every class. -/

def cf1V (k : ℕ) : ℕ := ctabN 3552226439003581270662088677361276030931362037626783522247257050370586717150153746772414470351554749119666201075100165347697873656813971744462533517868576126007121321189625473555016800307739912549591159568755532663927977523429032570035745016878068666986901758283083618032945469394506741710848 5 k

def cf2V (k : ℕ) : ℕ := ctabN 10059670858751484374562157846581527447984356290987185395211038100386450406733401770493566760493357769355820701453175560529614582873467195946758585533542121621714694286148317165518596343130056800385338653333709881302823914995690110516238673382719984164943198125828313854558174541703172964352 5 k

def cf3V (k : ℕ) : ℕ := ctabN 131007388944925832006902875475117435086705204314354580968255265538766130478128089490867219445516067258038648178088877602984738675403550853494317821036047689186543266142193902108100844103797532444298259530999869456864766264300172302848 4 k

def cf0V (k : ℕ) : ℕ := ctabN 28444947176460163427431210689096173227995374683040904271525859996656410762846790405321477385418157292156352597652751679891481650220216771911713366653724756826015173887416306126348346765750823281637687758713340693442106332008562233600 4 k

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
    cf0 i j * (17 - Cc s i)

/-- j is i or a neighbour of i around the growth polygon. -/
def nearB (i j : ℕ) : Bool := Nat.beq j i || Nat.beq j (nextF i) || Nat.beq j (prevF i)

/-- certG in natural numbers: Ac = AW - 8, Bc = BW - 8, the negative terms moved across. -/
def certGN (i j : ℕ) : Bool :=
  Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (AW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (AW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (AW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (AW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (AW j))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (BW (prevF i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (BW (nextF i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (BW i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 8))
      (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (BW i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (BW j)))

/-- certC in natural numbers: Cc = CW - 8, the negative terms moved across. -/
def certCN (s i j : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (Nat.add (Nat.add (cf1V (Nat.add j (Nat.mul 14 i))) (cf2V (Nat.add j (Nat.mul 14 i)))) (cf0V (Nat.add j (Nat.mul 14 i)))) (CW s i)) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (CW s j)))
    (Nat.add (Nat.add (Nat.add (Nat.mul (cf1V (Nat.add j (Nat.mul 14 i))) (Nat.add (CW s (prevF i)) (ehV i))) (Nat.mul (cf2V (Nat.add j (Nat.mul 14 i))) (Nat.add (CW s (nextF i)) (ekV i)))) (Nat.mul (cf3V (Nat.add j (Nat.mul 14 i))) (CW s i))) (Nat.mul (cf0V (Nat.add j (Nat.mul 14 i))) 25))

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

/-- From n = 17 on, the points of the interval [lo, hi] are the piece. -/
theorem par_piece (s : Fin 20) (i : Fin 14) (n u : ℤ) (hn : 17 ≤ n)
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
  exact farkas4 (par s i (lev s i n) u) (i - 1) i (i + 1) j _ _ 17 _ _ _ _ ⟨c1, c2, c3, c0⟩ cx cy cc
    (by rw [hi']; exact hh) (by rw [hi']; exact hk) f3 (by rw [hi']; exact hn)

/-- The class constants lie in [-6, 6]: a natural-number check. -/
def cbK : PLift ((allR 20 fun s => allR 14 fun i => Nat.ble (CW s i) 14 && Nat.ble 8 (Nat.add (CW s i) 6)) = true) :=
  ⟨by decide +kernel⟩

theorem Cbound (s : Fin 20) (j : Fin 14) : -6 ≤ Cc s j ∧ Cc s j ≤ 6 := by
  have h := (allR_iff _ _).1 ((allR_iff _ _).1 cbK.down s.val s.isLt) j.val j.isLt
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at h
  rw [C_W]
  omega

/-- The box that holds the sphere F = n. -/
noncomputable def Bx (n : ℤ) : Finset V :=
  Finset.Icc (-(1 * n + 6)) (1 * n + 6) ×ˢ
    (Finset.Icc (-(1 * n + 6)) (1 * n + 6) ×ˢ Finset.univ)

/-! Weighted pairs of facets whose gradients add up to a multiple of an axis direction. -/

def box_pairsK : PLift (1 * Ac 6 + 1 * Ac 7 = 8 ∧ 1 * Bc 6 + 1 * Bc 7 = 0 ∧
    1 * Ac 0 + 1 * Ac 13 = (-8) ∧ 1 * Bc 0 + 1 * Bc 13 = 0 ∧
    1 * Ac 10 + 1 * Ac 11 = 0 ∧ 1 * Bc 10 + 1 * Bc 11 = 12 ∧
    1 * Ac 3 + 1 * Ac 4 = 0 ∧ 1 * Bc 3 + 1 * Bc 4 = (-12)) :=
  ⟨by decide +kernel⟩

theorem box_pairs : 1 * Ac 6 + 1 * Ac 7 = 8 ∧ 1 * Bc 6 + 1 * Bc 7 = 0 ∧
    1 * Ac 0 + 1 * Ac 13 = (-8) ∧ 1 * Bc 0 + 1 * Bc 13 = 0 ∧
    1 * Ac 10 + 1 * Ac 11 = 0 ∧ 1 * Bc 10 + 1 * Bc 11 = 12 ∧
    1 * Ac 3 + 1 * Ac 4 = 0 ∧ 1 * Bc 3 + 1 * Bc 4 = (-12) := box_pairsK.down

/-- Each weighted pair of facets bounds one coordinate by F. -/
theorem coord_le (x y : ℤ) (s : Fin 20) :
    8 * x ≤ 2 * F (x, y, s) + 12 ∧
    8 * (-x) ≤ 2 * F (x, y, s) + 12 ∧
    12 * y ≤ 2 * F (x, y, s) + 12 ∧
    12 * (-y) ≤ 2 * F (x, y, s) + 12 := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := box_pairs
  have e0 : 1 * pot (x, y, s) 6 + 1 * pot (x, y, s) 7 =
      8 * x + 1 * Cc s 6 + 1 * Cc s 7 := by
    simp only [pot]; linear_combination x * p1 + y * p2
  have q0 := le_F (x, y, s) 6
  have r0 := le_F (x, y, s) 7
  have k0 := Cbound s 6
  have l0 := Cbound s 7
  have e1 : 1 * pot (x, y, s) 0 + 1 * pot (x, y, s) 13 =
      8 * (-x) + 1 * Cc s 0 + 1 * Cc s 13 := by
    simp only [pot]; linear_combination x * p3 + y * p4
  have q1 := le_F (x, y, s) 0
  have r1 := le_F (x, y, s) 13
  have k1 := Cbound s 0
  have l1 := Cbound s 13
  have e2 : 1 * pot (x, y, s) 10 + 1 * pot (x, y, s) 11 =
      12 * y + 1 * Cc s 10 + 1 * Cc s 11 := by
    simp only [pot]; linear_combination x * p5 + y * p6
  have q2 := le_F (x, y, s) 10
  have r2 := le_F (x, y, s) 11
  have k2 := Cbound s 10
  have l2 := Cbound s 11
  have e3 : 1 * pot (x, y, s) 3 + 1 * pot (x, y, s) 4 =
      12 * (-y) + 1 * Cc s 3 + 1 * Cc s 4 := by
    simp only [pot]; linear_combination x * p7 + y * p8
  have q3 := le_F (x, y, s) 3
  have r3 := le_F (x, y, s) 4
  have k3 := Cbound s 3
  have l3 := Cbound s 4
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

theorem piece_eq (s : Fin 20) (i : Fin 14) (n : ℤ) (hn : 17 ≤ n) :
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

theorem card_piece (s : Fin 20) (i : Fin 14) (n : ℤ) (hn : 17 ≤ n) :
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

/-! Shifting n by 420 = gc i * Lq i moves each quotient of a piece length by an integer. -/

def LqV (k : ℕ) : ℕ := ctabN 35028799409468928340112942165482752210 9 k

def LqN (k : ℕ) : ℤ := (LqV k : ℤ)

def Lq (i : Fin 14) : ℤ := LqN i.val

def mhV (k : ℕ) : ℕ := ctabN 5981646482842064736813893593058110689 9 k

def mhN (k : ℕ) : ℤ := (mhV k : ℤ) - 120

def mh (i : Fin 14) : ℤ := mhN i.val

def mkV (k : ℕ) : ℕ := ctabN 47453126395778414298280496781481506912 9 k

def mkN (k : ℕ) : ℤ := (mkV k : ℤ) - 180

def mk (i : Fin 14) : ℤ := mkN i.val

def shift_okK : PLift (∀ i : Fin 14, (420 : ℤ) = gc i * Lq i ∧ 420 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 420 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i) :=
  ⟨by decide +kernel⟩

theorem shift_ok : ∀ i : Fin 14, (420 : ℤ) = gc i * Lq i ∧ 420 - ka i (i - 1) * Lq i = Dm i (i - 1) * mh i ∧ 420 - ka i (i + 1) * Lq i = (-Dm i (i + 1)) * mk i := shift_okK.down

theorem inner_shift (s : Fin 20) (i : Fin 14) (n : ℤ) :
    inner s i (n + 420) = inner s i n + (if (n - Cc s i) % gc i = 0 then mh i + mk i else 0) := by
  obtain ⟨e0, e1, e2⟩ := shift_ok i
  have hg := (prim i).2.2.1
  have hx : n + 420 - Cc s i = (n - Cc s i) + gc i * Lq i := by linear_combination e0
  have hm : (n + 420 - Cc s i) % gc i = (n - Cc s i) % gc i := by
    rw [hx, Int.add_mul_emod_self_left]
  have hl : lev s i (n + 420) = lev s i n + Lq i := by
    rw [lev, lev, hx, Int.add_mul_ediv_left _ _ (ne_of_gt hg)]
  have r1 : Rb s i (i - 1) (n + 420) = Rb s i (i - 1) n + Dm i (i - 1) * mh i := by
    rw [← e1]; simp only [Rb, hl]; ring
  have r2 : Rb s i (i + 1) (n + 420) = Rb s i (i + 1) n + (-Dm i (i + 1)) * mk i := by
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

theorem S_shift (n : ℤ) : S (n + 420) = S n + Gs n := by
  simp only [S, Gs, inner_shift, Finset.sum_add_distrib]

theorem Gs_periodic (x q : ℤ) : Gs (x + 420 * q) = Gs x := by
  simp only [Gs]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have e : x + 420 * q - Cc r.1 r.2 = (x - Cc r.1 r.2) + gc r.2 * (Lq r.2 * q) := by
    linear_combination q * (shift_ok r.2).1
  rw [e, Int.add_mul_emod_self_left]

/-! ## The period in natural numbers

On the line of facet i a piece length is (uh i c + vh)/dh i + (uk i c + vk)/dk i + 1 at level c. From
the window start, n = 17 + r with r < 420: the level is QQ - 0 + tauN with tauN = (PP + r) / gc i, on
the levels with gc i ∣ PP + r, and the two numerators plus dh i WH, dk i WK are the natural numbers
numH, numK (`piece_facts`, `inner_nat`). -/

def uhPV (k : ℕ) : ℕ := ctabN 17641251036 3 k

def uhMV (k : ℕ) : ℕ := ctabN 1375463932416 3 k

def ukPV (k : ℕ) : ℕ := ctabN 2407330317312 3 k

def ukMV (k : ℕ) : ℕ := ctabN 9339450 2 k

def dhV (k : ℕ) : ℕ := ctabN 26677976857606056 4 k

def dkV (k : ℕ) : ℕ := ctabN 39103544119183221 4 k

def mhkV (k : ℕ) : ℕ := ctabN 782052334434085306581 5 k

def uh (i : Fin 14) : ℤ := (uhPV i.val : ℤ) - uhMV i.val

def uk (i : Fin 14) : ℤ := (ukPV i.val : ℤ) - ukMV i.val

def dh (i : Fin 14) : ℤ := dhV i.val

def dk (i : Fin 14) : ℤ := dkV i.val

def tab_facetK : PLift (∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i) :=
  ⟨by decide +kernel⟩

theorem tab_facet : ∀ i : Fin 14, uh i = gc i - ka i (i - 1) ∧ dh i = Dm i (i - 1) ∧ uk i = gc i - ka i (i + 1) ∧ dk i = -Dm i (i + 1) ∧ (mhkV i.val : ℤ) = mh i + mk i := tab_facetK.down

def PP (s i : ℕ) : ℕ := ctabN 994218668350217222537754701275980293354467465691485828051344707985803777735928062145 1 (Nat.add i (Nat.mul 14 s))

def QQ (s i : ℕ) : ℕ := ctabN 6527665973269631892902114559437309065807590630517483712709559183481738658566340669026409087736125662917010739249046571527208778670351066671231231072294920246947085979067871279208195036322447137421493356364034534004649221913533228080731925490635910369068839609918148053625383078865239793950654536513858113060962285869012355479289475654660550103438064876312383813886702644680793082333847031625426130800447434281492068838790 5 (Nat.add i (Nat.mul 14 s))

def AH (s i : ℕ) : ℕ := ctabN 1646131745748635830581342242919678671587054209477025168941213347039502136269365789363470024121533246168709572021688419863193065690260121783181191914213454628899828115997328389919801540030290198711220126085656420311670723397544305283426359319796976193311725671011124292297969944098045225524586015335920344553503958844026901450099640161013990720254742268193003261430215214383878583863254794973832883978303445109537322766015683496819598587891812523433654172845583053735725825735182793070990448144142245391252207202928172137789352023411492110941390598743289916304876298919575637052326024860186 7 (Nat.add i (Nat.mul 14 s))

def AK (s i : ℕ) : ℕ := ctabN 23320695676806768732210468798608565564731949522171825685467719141351079022420937905879700686206353730945995710239197269118901468166827506242035616557207594973528504808017931866618780248151162537844060677019302590997584602553892796261572556856922049698176344231862043166214632494196243777643615758523602096963453101599129501473067182211755680732998956808385052645291918639293203169494358141944054759438139154199863916102572269659054754745382175831808177564349896515102605583668344632105606348984629812801730 6 (Nat.add i (Nat.mul 14 s))

def WH (s i : ℕ) : ℕ := ctabN 71770945710384313585946824656941701238999251388786859008599762956792986163723200832801357825662587018632389952016471906593009768143283724299978789809261165061199387081869685550435344145413970868798727509720551627970459054852528827953744540253984231500070336555093096828119023092627386873508007434825756883407184405079489423495395127970194750812903856374173742936172682660475029295177081531503657083227974238999821298976259037841174237767554024937902084762295964064849974262506857636193957686136245217536281558144751776347600815018797674869669048684394487894062651238385236874137929473064960 7 (Nat.add i (Nat.mul 14 s))

def WK (s i : ℕ) : ℕ := ctabN 761782291402970901175329739735245480058209182461322313379196012414914348530451642539059508992057064265997360712827193424297290330857137613198472773983385771026507553417099263043325766345372163798261427033946037892406998776436480813336872073191405867365419066315934800450293106864321509459308954006075296421350984950500496242066719751187368948645264582434015327508030516540434182994628571174610027307867997858526884277230457171476214358296988714924192013213012163387412277977228165350171072264980868420419786163010757808819842161557280828187109756979428753544011374509244260446617891598412349633544422103311491539988000381262006321220861375707026717067617996641641528407 8 (Nat.add i (Nat.mul 14 s))

/-- The constants of every piece at the window start, a natural-number check. -/
noncomputable def pieceOK : Bool :=
  allR 20 fun s => allR 14 fun i =>
    Nat.blt (PP s i) (gcV i) &&
    Nat.beq 25 (Nat.add (Nat.add (Nat.mul (gcV i) (QQ s i)) (PP s i)) (CW s i)) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AH s i) (Nat.mul (uhMV i) (QQ s i))) (CW s (prevF i))) (ehV i)) (Nat.mul (uhMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (uhPV i) (QQ s i)) (CW s i)) (Nat.mul (dhV i) (WH s i))) &&
    Nat.beq (Nat.add (Nat.add (Nat.add (Nat.add (AK s i) (Nat.mul (ukMV i) (QQ s i))) (CW s (nextF i))) (ekV i)) (Nat.mul (ukMV i) (LqV i)))
      (Nat.add (Nat.add (Nat.mul (ukPV i) (QQ s i)) (CW s i)) (Nat.mul (dkV i) (WK s i)))

def pieceOK_eqK : PLift (pieceOK = true) :=
  ⟨by decide +kernel⟩

theorem pieceOK_eq : pieceOK = true := pieceOK_eqK.down

theorem piece_facts (s : Fin 20) (i : Fin 14) :
    PP s.val i.val < gcV i.val ∧
    (17 : ℤ) - Cc s i = gc i * ((QQ s.val i.val : ℤ) - 0) + PP s.val i.val ∧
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

/-- Piece (s, i) at n = 17 + r: the level step, whether the level has points, the two numerators
shifted by WH and WK, and the length plus WH + WK. -/
def tauN (s i r : ℕ) : ℕ := Nat.div (Nat.add (PP s i) r) (gcV i)

def divN (s i r : ℕ) : Bool := Nat.beq (Nat.mod (Nat.add (PP s i) r) (gcV i)) 0

def numH (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AH s i) (Nat.mul (uhPV i) (tauN s i r))) (Nat.mul (uhMV i) (Nat.sub (LqV i) (tauN s i r)))

def numK (s i r : ℕ) : ℕ :=
  Nat.add (Nat.add (AK s i) (Nat.mul (ukPV i) (tauN s i r))) (Nat.mul (ukMV i) (Nat.sub (LqV i) (tauN s i r)))

def lenN (s i r : ℕ) : ℕ := Nat.add (Nat.add (Nat.div (numH s i r) (dhV i)) (Nat.div (numK s i r) (dkV i))) 1

def wN (s i : ℕ) : ℕ := Nat.add (WH s i) (WK s i)

/-- The length of piece (s, i) at 17 + r from its natural-number form. -/
def innerZ (s i r : ℕ) : ℤ := if divN s i r = true then (lenN s i r : ℤ) - (wN s i : ℤ) else 0

theorem ediv_shift (X : ℤ) (N W d : ℕ) (hd : 0 < d) (h : X + d * W = N) :
    X / d = ((N / d : ℕ) : ℤ) - W := by
  rw [Int.natCast_ediv, show X = (N : ℤ) + (-(W : ℤ)) * d by linear_combination h,
    Int.add_mul_ediv_right _ _ (by exact_mod_cast hd.ne')]
  ring

theorem div_nat (s : Fin 20) (i : Fin 14) (r : ℕ) :
    ((17 : ℤ) + r - Cc s i) % gc i = 0 ↔ divN s.val i.val r = true := by
  obtain ⟨-, hQ, -, -⟩ := piece_facts s i
  rw [show (17 : ℤ) + r - Cc s i = ((PP s.val i.val + r : ℕ) : ℤ) + gc i * ((QQ s.val i.val : ℤ) - 0) by
    push_cast; linear_combination hQ, Int.add_mul_emod_self_left]
  simp only [divN, Nat.beq_eq, Nat.add_eq, nmod]
  rw [show gc i = ((gcV i.val : ℕ) : ℤ) from rfl, ← Int.natCast_emod, Nat.cast_eq_zero]

theorem inner_nat (s : Fin 20) (i : Fin 14) (r : ℕ) (hr : r < 420) :
    inner s i ((17 : ℤ) + r) = innerZ s.val i.val r := by
  obtain ⟨hP, hQ, hAh, hAk⟩ := piece_facts s i
  obtain ⟨f1, f2, f3, f4, -⟩ := tab_facet i
  obtain ⟨o1, o2⟩ := orient i
  have hL : (420 : ℤ) = gc i * Lq i := (shift_ok i).1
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
      have h2 : 420 = gcV i.val * LqV i.val := by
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
    have hl : lev s i ((17 : ℤ) + r) = ((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r := by
      rw [lev, show (17 : ℤ) + r - Cc s i = gc i * (((QQ s.val i.val : ℤ) - 0) + tauN s.val i.val r) by
        linear_combination hQ + hτg, Int.mul_ediv_cancel_left _ (ne_of_gt (prim i).2.2.1)]
    have hka : ka i (i - 1) = gc i - uh i := by linarith
    have hkb : ka i (i + 1) = gc i - uk i := by linarith
    have kh : Rb s i (i - 1) ((17 : ℤ) + r) + (dhV i.val : ℤ) * (WH s.val i.val : ℤ) =
        (numH s.val i.val r : ℤ) := by
      simp only [numH, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
      push_cast [Nat.cast_sub hτ]
      rw [Rb, hl, hka]
      simp only [uh, dh] at hAh ⊢
      linear_combination hQ + hτg - hAh
    have kk : Rb s i (i + 1) ((17 : ℤ) + r) + (dkV i.val : ℤ) * (WK s.val i.val : ℤ) =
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

def dtabV (k : ℕ) : ℕ := ctabN 124016081913298647802562337389760525468435276691798117721796782033029028384887576368023446359435341639137966826815428021004184745937062797852235189538404032909363820281200921321713804775510722838583896182876639536676708497457565767139505277060399861688833349538729926296016952453524097301763935554295793142587174234101732644363956467898926945677555692259253985982354637588729942247403196890967755703561212682529408133268385813363731558648436460228854475275467803692920137642121737480442539296421927095185404942760749232498640431312434258317145958842680417725331237373517368964420684161942308272514379668736335483103341679979772570757790365153197115751918407305482750227287559685154271842116117540 11 k

def tblV (k : ℕ) : ℕ := ctabN 125887679842339772400858769083288783689324731120202180179873947440555249282711863615209863108353934353695333776908506052100473796591713121538485195184193259665113032208993469842393813616915273728902818717812123041480398217275064527140912934682161849684895143994048711304537632910482902471912403354989741802636115376234373154164848847767631411474888207943604694882831575089817709001963118146746142352495072851593410610453389014653222574719853914593058564438030927704885805075289353743025781666614892208308828389003499995032747795818710958534710882318377996021477317081436624995602021734225649095610310152392957204087664130382743688003511843083204295143079430900540884960130766013319329820467841043 11 k

def initV (k : ℕ) : ℕ := ctabN 63809 4 k

/-- The step of the closed form at residue t mod 210. -/
def dv (t : ℕ) : ℕ := dtabV (t % 210)

/-- The sequence in closed form: b(n + 210) = b(n) + dv (n - 4) for n ≥ 4. -/
def b (n : ℕ) : ℕ :=
  if n < 4 then initV n else dv (n - 4) * ((n - 4) / 210) + tblV ((n - 4) % 210)

theorem b_step (n : ℕ) (hn : 4 ≤ n) : b (n + 210) = b n + dv (n - 4) := by
  rw [b, b, if_neg (show ¬ (n + 210 < 4) by omega), if_neg (show ¬ (n < 4) by omega),
    show n + 210 - 4 = n - 4 + 210 by omega, dv, dv, Nat.add_mod_right,
    Nat.add_div_right _ (by norm_num : 0 < 210)]
  ring

theorem b_shift (n : ℕ) (hn : 4 ≤ n) : b (n + 420) = b n + 2 * dv (n - 4) := by
  rw [b, b, if_neg (show ¬ (n + 420 < 4) by omega), if_neg (show ¬ (n < 4) by omega),
    show n + 420 - 4 = n - 4 + 210 * 2 by omega, dv, dv, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by norm_num : 0 < 210)]
  ring

/-- The window at n = 17 + r: every piece length is nonnegative, the closed form agrees with b, and
the growth over 420 terms agrees with the steps. -/
noncomputable def periodR (r : ℕ) : Bool :=
  (allR 20 fun s => allR 14 fun i => !divN s i r || Nat.ble (wN s i) (lenN s i r)) &&
    Nat.beq (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (Nat.sub (lenN s i r) (wN s i)) 0)
      (b (Nat.add 17 r)) &&
    Nat.beq (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0)
      (Nat.mul 2 (dv (Nat.add 13 r)))

/-! The window n = 17, ..., 436, checked by the kernel in pieces of consecutive levels. -/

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

def periodK24 : PLift (allI 120 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK25 : PLift (allI 125 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK26 : PLift (allI 130 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK27 : PLift (allI 135 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK28 : PLift (allI 140 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK29 : PLift (allI 145 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK30 : PLift (allI 150 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK31 : PLift (allI 155 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK32 : PLift (allI 160 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK33 : PLift (allI 165 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK34 : PLift (allI 170 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK35 : PLift (allI 175 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK36 : PLift (allI 180 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK37 : PLift (allI 185 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK38 : PLift (allI 190 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK39 : PLift (allI 195 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK40 : PLift (allI 200 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK41 : PLift (allI 205 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK42 : PLift (allI 210 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK43 : PLift (allI 215 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK44 : PLift (allI 220 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK45 : PLift (allI 225 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK46 : PLift (allI 230 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK47 : PLift (allI 235 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK48 : PLift (allI 240 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK49 : PLift (allI 245 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK50 : PLift (allI 250 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK51 : PLift (allI 255 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK52 : PLift (allI 260 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK53 : PLift (allI 265 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK54 : PLift (allI 270 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK55 : PLift (allI 275 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK56 : PLift (allI 280 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK57 : PLift (allI 285 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK58 : PLift (allI 290 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK59 : PLift (allI 295 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK60 : PLift (allI 300 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK61 : PLift (allI 305 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK62 : PLift (allI 310 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK63 : PLift (allI 315 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK64 : PLift (allI 320 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK65 : PLift (allI 325 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK66 : PLift (allI 330 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK67 : PLift (allI 335 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK68 : PLift (allI 340 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK69 : PLift (allI 345 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK70 : PLift (allI 350 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK71 : PLift (allI 355 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK72 : PLift (allI 360 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK73 : PLift (allI 365 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK74 : PLift (allI 370 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK75 : PLift (allI 375 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK76 : PLift (allI 380 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK77 : PLift (allI 385 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK78 : PLift (allI 390 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK79 : PLift (allI 395 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK80 : PLift (allI 400 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK81 : PLift (allI 405 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK82 : PLift (allI 410 5 periodR = true) :=
  ⟨by decide +kernel⟩

def periodK83 : PLift (allI 415 5 periodR = true) :=
  ⟨by decide +kernel⟩

theorem period_facts (r : ℕ) (hr : r < 420) :
    (∀ s, s < 20 → ∀ i, i < 14 → divN s i r = true → wN s i ≤ lenN s i r) ∧
    (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (lenN s i r - wN s i) 0) = b (17 + r) ∧
    (sumR 20 fun s => sumR 14 fun i => cond (divN s i r) (mhkV i) 0) = 2 * dv (13 + r) := by
  have h : periodR r = true := by
    rcases (show r < 5 ∨ (5 ≤ r ∧ r < 10) ∨ (10 ≤ r ∧ r < 15) ∨ (15 ≤ r ∧ r < 20) ∨ (20 ≤ r ∧ r < 25) ∨ (25 ≤ r ∧ r < 30) ∨ (30 ≤ r ∧ r < 35) ∨ (35 ≤ r ∧ r < 40) ∨ (40 ≤ r ∧ r < 45) ∨ (45 ≤ r ∧ r < 50) ∨ (50 ≤ r ∧ r < 55) ∨ (55 ≤ r ∧ r < 60) ∨ (60 ≤ r ∧ r < 65) ∨ (65 ≤ r ∧ r < 70) ∨ (70 ≤ r ∧ r < 75) ∨ (75 ≤ r ∧ r < 80) ∨ (80 ≤ r ∧ r < 85) ∨ (85 ≤ r ∧ r < 90) ∨ (90 ≤ r ∧ r < 95) ∨ (95 ≤ r ∧ r < 100) ∨ (100 ≤ r ∧ r < 105) ∨ (105 ≤ r ∧ r < 110) ∨ (110 ≤ r ∧ r < 115) ∨ (115 ≤ r ∧ r < 120) ∨ (120 ≤ r ∧ r < 125) ∨ (125 ≤ r ∧ r < 130) ∨ (130 ≤ r ∧ r < 135) ∨ (135 ≤ r ∧ r < 140) ∨ (140 ≤ r ∧ r < 145) ∨ (145 ≤ r ∧ r < 150) ∨ (150 ≤ r ∧ r < 155) ∨ (155 ≤ r ∧ r < 160) ∨ (160 ≤ r ∧ r < 165) ∨ (165 ≤ r ∧ r < 170) ∨ (170 ≤ r ∧ r < 175) ∨ (175 ≤ r ∧ r < 180) ∨ (180 ≤ r ∧ r < 185) ∨ (185 ≤ r ∧ r < 190) ∨ (190 ≤ r ∧ r < 195) ∨ (195 ≤ r ∧ r < 200) ∨ (200 ≤ r ∧ r < 205) ∨ (205 ≤ r ∧ r < 210) ∨ (210 ≤ r ∧ r < 215) ∨ (215 ≤ r ∧ r < 220) ∨ (220 ≤ r ∧ r < 225) ∨ (225 ≤ r ∧ r < 230) ∨ (230 ≤ r ∧ r < 235) ∨ (235 ≤ r ∧ r < 240) ∨ (240 ≤ r ∧ r < 245) ∨ (245 ≤ r ∧ r < 250) ∨ (250 ≤ r ∧ r < 255) ∨ (255 ≤ r ∧ r < 260) ∨ (260 ≤ r ∧ r < 265) ∨ (265 ≤ r ∧ r < 270) ∨ (270 ≤ r ∧ r < 275) ∨ (275 ≤ r ∧ r < 280) ∨ (280 ≤ r ∧ r < 285) ∨ (285 ≤ r ∧ r < 290) ∨ (290 ≤ r ∧ r < 295) ∨ (295 ≤ r ∧ r < 300) ∨ (300 ≤ r ∧ r < 305) ∨ (305 ≤ r ∧ r < 310) ∨ (310 ≤ r ∧ r < 315) ∨ (315 ≤ r ∧ r < 320) ∨ (320 ≤ r ∧ r < 325) ∨ (325 ≤ r ∧ r < 330) ∨ (330 ≤ r ∧ r < 335) ∨ (335 ≤ r ∧ r < 340) ∨ (340 ≤ r ∧ r < 345) ∨ (345 ≤ r ∧ r < 350) ∨ (350 ≤ r ∧ r < 355) ∨ (355 ≤ r ∧ r < 360) ∨ (360 ≤ r ∧ r < 365) ∨ (365 ≤ r ∧ r < 370) ∨ (370 ≤ r ∧ r < 375) ∨ (375 ≤ r ∧ r < 380) ∨ (380 ≤ r ∧ r < 385) ∨ (385 ≤ r ∧ r < 390) ∨ (390 ≤ r ∧ r < 395) ∨ (395 ≤ r ∧ r < 400) ∨ (400 ≤ r ∧ r < 405) ∨ (405 ≤ r ∧ r < 410) ∨ (410 ≤ r ∧ r < 415) ∨ 415 ≤ r by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
    · exact allI_get _ _ _ periodK24.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK25.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK26.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK27.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK28.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK29.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK30.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK31.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK32.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK33.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK34.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK35.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK36.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK37.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK38.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK39.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK40.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK41.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK42.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK43.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK44.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK45.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK46.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK47.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK48.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK49.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK50.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK51.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK52.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK53.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK54.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK55.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK56.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK57.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK58.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK59.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK60.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK61.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK62.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK63.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK64.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK65.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK66.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK67.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK68.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK69.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK70.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK71.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK72.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK73.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK74.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK75.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK76.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK77.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK78.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK79.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK80.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK81.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK82.down r (by omega) (by omega)
    · exact allI_get _ _ _ periodK83.down r (by omega) (by omega)
  simp only [periodR, Bool.and_eq_true, Nat.beq_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun s hs i hi hd => ?_, h2, h3⟩
  have h4 := (allR_iff _ _).1 ((allR_iff _ _).1 h1 s hs) i hi
  rw [hd] at h4
  simpa using h4

theorem innerZ_eq (s i r : ℕ) (hs : s < 20) (hi : i < 14) (hr : r < 420) :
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

theorem S_window (r : ℕ) (hr : r < 420) : S ((17 : ℤ) + r) = b (17 + r) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (period_facts r hr).2.1
  rw [sumR2] at h
  rw [← h, S]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [inner_nat q.1 q.2 r hr, innerZ_eq _ _ _ q.1.isLt q.2.isLt hr]

theorem Gs_window (r : ℕ) (hr : r < 420) : Gs ((17 : ℤ) + r) = ((2 * dv (13 + r) : ℕ) : ℤ) := by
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

/-- Every piece length is nonnegative from n = 17 on: checked on one period, then shifted. -/
theorem inner_nonneg (s : Fin 20) (i : Fin 14) (n : ℤ) (hn : 17 ≤ n) : 0 ≤ inner s i n := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = 17 + t := ⟨(n - 17).toNat, by omega⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 420
    · rw [inner_nat s i t ht, innerZ_eq _ _ _ s.isLt i.isLt ht]
      exact Nat.cast_nonneg _
    · have := ih (t - 420) (by omega) (by omega)
      have e : (17 : ℤ) + t = (17 + (t - 420 : ℕ)) + 420 := by
        push_cast [Nat.cast_sub (by omega : 420 ≤ t)]; ring
      rw [e, inner_shift]
      have hpos : 0 ≤ mh i + mk i := by
        rw [← (tab_facet i).2.2.2.2]
        exact Nat.cast_nonneg _
      split_ifs <;> linarith

theorem cnt_eq_S (n : ℤ) (hn : 17 ≤ n) : (cnt n : ℤ) = S n := by
  rw [cnt_eq_sum, S, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [card_piece p.1 p.2 n hn]
  exact Int.toNat_of_nonneg (inner_nonneg p.1 p.2 n hn)

/-- The growth of b over 420 terms is that of S, from the window by periodicity. -/
theorem grow (n : ℕ) (hn : 17 ≤ n) : (2 : ℤ) * (dv (n - 4) : ℤ) = Gs n := by
  have hr : (n - 17) % 420 < 420 := Nat.mod_lt _ (by norm_num)
  have e1 : (n : ℤ) = ((17 : ℤ) + (((n - 17) % 420 : ℕ) : ℤ)) + 420 * (((n - 17) / 420 : ℕ) : ℤ) := by
    omega
  have e2 : dv (n - 4) = dv (13 + (n - 17) % 420) := by
    simp only [dv]
    congr 1
    omega
  rw [e1, Gs_periodic, Gs_window _ hr, e2]
  push_cast
  ring

theorem S_eq_b (n : ℕ) (hn : 17 ≤ n) : S n = b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 437
    · obtain ⟨r, rfl⟩ : ∃ r, n = 17 + r := ⟨n - 17, by omega⟩
      push_cast
      exact S_window r (by omega)
    · have h1 := ih (n - 420) (by omega) (by omega)
      have h2 := S_shift ((n - 420 : ℕ) : ℤ)
      have h3 := b_shift (n - 420) (by omega)
      have h4 := grow (n - 420) (by omega)
      rw [show n - 420 + 420 = n by omega] at h3
      rw [show ((n - 420 : ℕ) : ℤ) + 420 = n by omega] at h2
      rw [h2, h1, h3]
      push_cast
      linarith

/-! ## The small spheres

The points with F ≤ 16 lie in the box -5 ≤ x ≤ 5, -3 ≤ y ≤ 3 (`small_box`). In natural-number
coordinates a = x + 5, b = y + 3 every potential is PtN - NtN (`pot_box`), so F is their largest
difference FN (`F_FN`), and the kernel counts the box points on each level (`smallOK`). -/

theorem small_box (x y : ℤ) (s : Fin 20) (h : F (x, y, s) ≤ 16) :
    -5 ≤ x ∧ x ≤ 5 ∧ -3 ≤ y ∧ y ≤ 3 := by
  obtain ⟨b1, b2, b3, b4⟩ := coord_le x y s
  omega

/-- Potential i at the box point ((a : ℤ) - 5, (b : ℤ) - 3, s) is PtN i a b s - NtN i a b. -/
def PtN (i a b s : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) a) 64) (Nat.mul (BW i) b)) (CW s i)

def NtN (i a b : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.mul (AW i) 5) (Nat.mul (BW i) 3)) 8) (Nat.add (Nat.mul 8 a) (Nat.mul 8 b))

theorem pot_box (a b : ℕ) (s : Fin 20) (i : Fin 14) :
    pot ((a : ℤ) - 5, (b : ℤ) - 3, s) i = (PtN i.val a b s.val : ℤ) - NtN i.val a b := by
  simp only [pot, PtN, NtN, A_W, B_W, C_W, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- F at the box point (a, b, s), in natural numbers. -/
noncomputable def FN (a b s : ℕ) : ℕ := maxR 14 fun i => Nat.sub (PtN i a b s) (NtN i a b)

theorem F_FN (a b : ℕ) (s : Fin 20) : F ((a : ℤ) - 5, (b : ℤ) - 3, s) = (FN a b s.val : ℤ) := by
  have h0 := F_nonneg ((a : ℤ) - 5, (b : ℤ) - 3, s)
  simp only [FN, Nat.sub_eq]
  apply le_antisymm
  · obtain ⟨k, hk⟩ := F_attained ((a : ℤ) - 5, (b : ℤ) - 3, s)
    have h1 := pot_box a b s k
    have h2 := le_maxR 14 (fun i => PtN i a b s.val - NtN i a b) k.val k.isLt
    omega
  · have h3 : (maxR 14 fun i => PtN i a b s.val - NtN i a b) ≤
        (F ((a : ℤ) - 5, (b : ℤ) - 3, s)).toNat := by
      apply maxR_le
      intro k hk
      have h1 : pot ((a : ℤ) - 5, (b : ℤ) - 3, s) ⟨k, hk⟩ = (PtN k a b s.val : ℤ) - NtN k a b :=
        pot_box a b s ⟨k, hk⟩
      have h2 := le_F ((a : ℤ) - 5, (b : ℤ) - 3, s) ⟨k, hk⟩
      omega
    omega

/-- The number of box points with FN = f. -/
noncomputable def cntB (f : ℕ) : ℕ :=
  sumR 11 fun a => sumR 7 fun b => sumR 20 fun s => cond (Nat.beq (FN a b s) f) 1 0

/-- The small sphere f agrees with b. -/
noncomputable def smallR (f : ℕ) : Bool := Nat.beq (cntB f) (b f)

/-! The small spheres 4 .. 16, checked by the kernel in pieces of consecutive levels. -/

def smallK0 : PLift (allI 4 13 smallR = true) :=
  ⟨by decide +kernel⟩

theorem small_eq (n : ℕ) (h1 : 4 ≤ n) (h2 : n < 17) : cntB n = b n := by
  have h : smallR n = true := by
    exact allI_get _ _ _ smallK0.down n (by omega) (by omega)
  simpa only [smallR, Nat.beq_eq] using h

/-- The box points by natural-number coordinates. -/
def ib (q : ℕ × ℕ × Fin 20) : V := ((q.1 : ℤ) - 5, (q.2.1 : ℤ) - 3, q.2.2)

theorem ib_inj : Function.Injective ib := by
  rintro ⟨a, b, s⟩ ⟨a', b', s'⟩ h
  simp only [ib, Prod.mk.injEq] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  rw [e1, e2]

theorem cnt_small (f : ℕ) (hf : f ≤ 16) : cnt f = cntB f := by
  have hs : {v : V | F v = (f : ℤ)} = ↑(((Finset.range 11 ×ˢ (Finset.range 7 ×ˢ Finset.univ)).filter
      (fun q : ℕ × ℕ × Fin 20 => FN q.1 q.2.1 q.2.2.val = f)).image ib) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter, Set.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro h
      obtain ⟨hx1, hx2, hy1, hy2⟩ := small_box x y s (by omega)
      refine ⟨(x + 5).toNat, (y + 3).toNat, s, ⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
      · have e := F_FN (x + 5).toNat (y + 3).toNat s
        rw [show (((x + 5).toNat : ℕ) : ℤ) - 5 = x by omega,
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
  rw [sumR_eq, ← Fin.sum_univ_eq_sum_range (fun s => cond (Nat.beq (FN a b s) f) 1 0) 20]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  dsimp only
  cases h : Nat.beq (FN a b s.val) f
  · rw [if_neg (Nat.ne_of_beq_eq_false h)]
    rfl
  · rw [if_pos (Nat.eq_of_beq_eq_true h)]
    rfl

/-! ## The coordination sequence

`a n` counts the level set F = n from n = 4 on (`a_eq_cnt`, from `a_eq_F`), and `small_vals`
lists the terms below 4. The terms from 4 to 16 are counted in the box, those from 17 on
are S(n), and all agree with the closed form b (`a_eq_b`). The step from n to n + 210, the closed form
per residue (`a_closed`), the controls, the recurrence and the g.f. follow, their base cases checked by
the kernel on b. -/

theorem a_eq_cnt (n : ℕ) (hn : 4 ≤ n) : a n = cnt n := by
  rw [a_eq_F n hn, cnt]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have := F_nonneg v
  omega

theorem a_eq_S (n : ℕ) (hn : 17 ≤ n) : (a n : ℤ) = S n := by
  rw [a_eq_cnt n (by omega)]
  exact cnt_eq_S n (by exact_mod_cast hn)

def smallR0K : PLift ((List.range 4).map b = [1, 4, 9, 15]) :=
  ⟨by decide +kernel⟩

theorem a_lt_R0 (n : ℕ) (hn : n < 4) : a n = b n := by
  have h : (List.range 4).map a = (List.range 4).map b := by
    rw [small_vals]
    exact smallR0K.down.symm
  exact List.map_inj_left.1 h n (List.mem_range.2 hn)

/-- The coordination sequence in closed form. -/
theorem a_eq_b (n : ℕ) : a n = b n := by
  rcases (show n < 4 ∨ (4 ≤ n ∧ n < 17) ∨ 17 ≤ n by omega) with h | ⟨h1, h2⟩ | h
  · exact a_lt_R0 n h
  · rw [a_eq_cnt n h1, cnt_small _ (by omega)]
    exact small_eq n h1 h2
  · have h1 := a_eq_S n h
    rw [S_eq_b n h] at h1
    exact_mod_cast h1

/-! The steps and the values on one period, by the kernel in pieces of 8 residues, and the closed form
per residue on each piece. -/

/-! The steps satisfy the recurrence, on one period of the residues (negative terms moved across). -/

def drec_baseK : PLift (∀ t : ℕ, t < 210 → dv (t + 16) + 3 * dv (t + 14) + 5 * dv (t + 12) + 4 * dv (t + 10) + 4 * dv (t + 8) + 4 * dv (t + 6) + 5 * dv (t + 4) + 3 * dv (t + 2) + dv (t + 0) = 2 * dv (t + 15) + 4 * dv (t + 13) + 5 * dv (t + 11) + 4 * dv (t + 9) + 4 * dv (t + 7) + 5 * dv (t + 5) + 4 * dv (t + 3) + 2 * dv (t + 1)) :=
  ⟨by decide +kernel⟩

theorem drec_base : ∀ t : ℕ, t < 210 → dv (t + 16) + 3 * dv (t + 14) + 5 * dv (t + 12) + 4 * dv (t + 10) + 4 * dv (t + 8) + 4 * dv (t + 6) + 5 * dv (t + 4) + 3 * dv (t + 2) + dv (t + 0) = 2 * dv (t + 15) + 4 * dv (t + 13) + 5 * dv (t + 11) + 4 * dv (t + 9) + 4 * dv (t + 7) + 5 * dv (t + 5) + 4 * dv (t + 3) + 2 * dv (t + 1) := drec_baseK.down

theorem drec (t : ℕ) : (dv (t + 16) : ℤ) = 2 * (dv (t + 15) : ℤ) - 3 * (dv (t + 14) : ℤ) + 4 * (dv (t + 13) : ℤ) - 5 * (dv (t + 12) : ℤ) + 5 * (dv (t + 11) : ℤ) - 4 * (dv (t + 10) : ℤ) + 4 * (dv (t + 9) : ℤ) - 4 * (dv (t + 8) : ℤ) + 4 * (dv (t + 7) : ℤ) - 4 * (dv (t + 6) : ℤ) + 5 * (dv (t + 5) : ℤ) - 5 * (dv (t + 4) : ℤ) + 4 * (dv (t + 3) : ℤ) - 3 * (dv (t + 2) : ℤ) + 2 * (dv (t + 1) : ℤ) - (dv (t + 0) : ℤ) := by
  have e : ∀ o : ℕ, dv (t + o) = dv (t % 210 + o) := fun o => by
    rw [dv, dv, Nat.mod_add_mod]
  rw [e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13, e 14, e 15, e 16]
  have h := congrArg (Nat.cast : ℕ → ℤ) (drec_base (t % 210) (Nat.mod_lt _ (by norm_num)))
  push_cast at h
  linarith

/-! The recurrence on its first 210 terms, by the kernel (negative terms moved across). -/

def recur_baseK : PLift (∀ q : ℕ, q < 210 → b (q + 20) + 3 * b (q + 18) + 5 * b (q + 16) + 4 * b (q + 14) + 4 * b (q + 12) + 4 * b (q + 10) + 5 * b (q + 8) + 3 * b (q + 6) + b (q + 4) = 2 * b (q + 19) + 4 * b (q + 17) + 5 * b (q + 15) + 4 * b (q + 13) + 4 * b (q + 11) + 5 * b (q + 9) + 4 * b (q + 7) + 2 * b (q + 5)) :=
  ⟨by decide +kernel⟩

theorem recur_base : ∀ q : ℕ, q < 210 → b (q + 20) + 3 * b (q + 18) + 5 * b (q + 16) + 4 * b (q + 14) + 4 * b (q + 12) + 4 * b (q + 10) + 5 * b (q + 8) + 3 * b (q + 6) + b (q + 4) = 2 * b (q + 19) + 4 * b (q + 17) + 5 * b (q + 15) + 4 * b (q + 13) + 4 * b (q + 11) + 5 * b (q + 9) + 4 * b (q + 7) + 2 * b (q + 5) := recur_baseK.down

theorem b_recur (q : ℕ) : (b (q + 20) : ℤ) = 2 * b (q + 19) - 3 * b (q + 18) + 4 * b (q + 17) - 5 * b (q + 16) + 5 * b (q + 15) - 4 * b (q + 14) + 4 * b (q + 13) - 4 * b (q + 12) + 4 * b (q + 11) - 4 * b (q + 10) + 5 * b (q + 9) - 5 * b (q + 8) + 4 * b (q + 7) - 3 * b (q + 6) + 2 * b (q + 5) - b (q + 4) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases (show q < 210 ∨ 210 ≤ q by omega) with hq | hq
    · have h := congrArg (Nat.cast : ℕ → ℤ) (recur_base q hq)
      push_cast at h
      linarith
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 210 := ⟨q - 210, by omega⟩
      have h0 : (b (v + 20) : ℤ) = 2 * b (v + 19) - 3 * b (v + 18) + 4 * b (v + 17) - 5 * b (v + 16) + 5 * b (v + 15) - 4 * b (v + 14) + 4 * b (v + 13) - 4 * b (v + 12) + 4 * b (v + 11) - 4 * b (v + 10) + 5 * b (v + 9) - 5 * b (v + 8) + 4 * b (v + 7) - 3 * b (v + 6) + 2 * b (v + 5) - b (v + 4) := ih (v + 0) (by omega)
      have hd := drec v
      have s4 : (b (v + 214) : ℤ) = b (v + 4) + dv (v + 0) := by
        have h := b_step (v + 4) (le_trans (by decide : 4 ≤ 4) (Nat.le_add_left _ v))
        rw [show v + 4 + 210 = v + 214 from Nat.add_assoc _ _ _,
          show v + 4 - 4 = v + 0 from Nat.add_sub_assoc (by decide : 4 ≤ 4) v] at h
        exact_mod_cast h
      have s5 : (b (v + 215) : ℤ) = b (v + 5) + dv (v + 1) := by
        have h := b_step (v + 5) (le_trans (by decide : 4 ≤ 5) (Nat.le_add_left _ v))
        rw [show v + 5 + 210 = v + 215 from Nat.add_assoc _ _ _,
          show v + 5 - 4 = v + 1 from Nat.add_sub_assoc (by decide : 4 ≤ 5) v] at h
        exact_mod_cast h
      have s6 : (b (v + 216) : ℤ) = b (v + 6) + dv (v + 2) := by
        have h := b_step (v + 6) (le_trans (by decide : 4 ≤ 6) (Nat.le_add_left _ v))
        rw [show v + 6 + 210 = v + 216 from Nat.add_assoc _ _ _,
          show v + 6 - 4 = v + 2 from Nat.add_sub_assoc (by decide : 4 ≤ 6) v] at h
        exact_mod_cast h
      have s7 : (b (v + 217) : ℤ) = b (v + 7) + dv (v + 3) := by
        have h := b_step (v + 7) (le_trans (by decide : 4 ≤ 7) (Nat.le_add_left _ v))
        rw [show v + 7 + 210 = v + 217 from Nat.add_assoc _ _ _,
          show v + 7 - 4 = v + 3 from Nat.add_sub_assoc (by decide : 4 ≤ 7) v] at h
        exact_mod_cast h
      have s8 : (b (v + 218) : ℤ) = b (v + 8) + dv (v + 4) := by
        have h := b_step (v + 8) (le_trans (by decide : 4 ≤ 8) (Nat.le_add_left _ v))
        rw [show v + 8 + 210 = v + 218 from Nat.add_assoc _ _ _,
          show v + 8 - 4 = v + 4 from Nat.add_sub_assoc (by decide : 4 ≤ 8) v] at h
        exact_mod_cast h
      have s9 : (b (v + 219) : ℤ) = b (v + 9) + dv (v + 5) := by
        have h := b_step (v + 9) (le_trans (by decide : 4 ≤ 9) (Nat.le_add_left _ v))
        rw [show v + 9 + 210 = v + 219 from Nat.add_assoc _ _ _,
          show v + 9 - 4 = v + 5 from Nat.add_sub_assoc (by decide : 4 ≤ 9) v] at h
        exact_mod_cast h
      have s10 : (b (v + 220) : ℤ) = b (v + 10) + dv (v + 6) := by
        have h := b_step (v + 10) (le_trans (by decide : 4 ≤ 10) (Nat.le_add_left _ v))
        rw [show v + 10 + 210 = v + 220 from Nat.add_assoc _ _ _,
          show v + 10 - 4 = v + 6 from Nat.add_sub_assoc (by decide : 4 ≤ 10) v] at h
        exact_mod_cast h
      have s11 : (b (v + 221) : ℤ) = b (v + 11) + dv (v + 7) := by
        have h := b_step (v + 11) (le_trans (by decide : 4 ≤ 11) (Nat.le_add_left _ v))
        rw [show v + 11 + 210 = v + 221 from Nat.add_assoc _ _ _,
          show v + 11 - 4 = v + 7 from Nat.add_sub_assoc (by decide : 4 ≤ 11) v] at h
        exact_mod_cast h
      have s12 : (b (v + 222) : ℤ) = b (v + 12) + dv (v + 8) := by
        have h := b_step (v + 12) (le_trans (by decide : 4 ≤ 12) (Nat.le_add_left _ v))
        rw [show v + 12 + 210 = v + 222 from Nat.add_assoc _ _ _,
          show v + 12 - 4 = v + 8 from Nat.add_sub_assoc (by decide : 4 ≤ 12) v] at h
        exact_mod_cast h
      have s13 : (b (v + 223) : ℤ) = b (v + 13) + dv (v + 9) := by
        have h := b_step (v + 13) (le_trans (by decide : 4 ≤ 13) (Nat.le_add_left _ v))
        rw [show v + 13 + 210 = v + 223 from Nat.add_assoc _ _ _,
          show v + 13 - 4 = v + 9 from Nat.add_sub_assoc (by decide : 4 ≤ 13) v] at h
        exact_mod_cast h
      have s14 : (b (v + 224) : ℤ) = b (v + 14) + dv (v + 10) := by
        have h := b_step (v + 14) (le_trans (by decide : 4 ≤ 14) (Nat.le_add_left _ v))
        rw [show v + 14 + 210 = v + 224 from Nat.add_assoc _ _ _,
          show v + 14 - 4 = v + 10 from Nat.add_sub_assoc (by decide : 4 ≤ 14) v] at h
        exact_mod_cast h
      have s15 : (b (v + 225) : ℤ) = b (v + 15) + dv (v + 11) := by
        have h := b_step (v + 15) (le_trans (by decide : 4 ≤ 15) (Nat.le_add_left _ v))
        rw [show v + 15 + 210 = v + 225 from Nat.add_assoc _ _ _,
          show v + 15 - 4 = v + 11 from Nat.add_sub_assoc (by decide : 4 ≤ 15) v] at h
        exact_mod_cast h
      have s16 : (b (v + 226) : ℤ) = b (v + 16) + dv (v + 12) := by
        have h := b_step (v + 16) (le_trans (by decide : 4 ≤ 16) (Nat.le_add_left _ v))
        rw [show v + 16 + 210 = v + 226 from Nat.add_assoc _ _ _,
          show v + 16 - 4 = v + 12 from Nat.add_sub_assoc (by decide : 4 ≤ 16) v] at h
        exact_mod_cast h
      have s17 : (b (v + 227) : ℤ) = b (v + 17) + dv (v + 13) := by
        have h := b_step (v + 17) (le_trans (by decide : 4 ≤ 17) (Nat.le_add_left _ v))
        rw [show v + 17 + 210 = v + 227 from Nat.add_assoc _ _ _,
          show v + 17 - 4 = v + 13 from Nat.add_sub_assoc (by decide : 4 ≤ 17) v] at h
        exact_mod_cast h
      have s18 : (b (v + 228) : ℤ) = b (v + 18) + dv (v + 14) := by
        have h := b_step (v + 18) (le_trans (by decide : 4 ≤ 18) (Nat.le_add_left _ v))
        rw [show v + 18 + 210 = v + 228 from Nat.add_assoc _ _ _,
          show v + 18 - 4 = v + 14 from Nat.add_sub_assoc (by decide : 4 ≤ 18) v] at h
        exact_mod_cast h
      have s19 : (b (v + 229) : ℤ) = b (v + 19) + dv (v + 15) := by
        have h := b_step (v + 19) (le_trans (by decide : 4 ≤ 19) (Nat.le_add_left _ v))
        rw [show v + 19 + 210 = v + 229 from Nat.add_assoc _ _ _,
          show v + 19 - 4 = v + 15 from Nat.add_sub_assoc (by decide : 4 ≤ 19) v] at h
        exact_mod_cast h
      have s20 : (b (v + 230) : ℤ) = b (v + 20) + dv (v + 16) := by
        have h := b_step (v + 20) (le_trans (by decide : 4 ≤ 20) (Nat.le_add_left _ v))
        rw [show v + 20 + 210 = v + 230 from Nat.add_assoc _ _ _,
          show v + 20 - 4 = v + 16 from Nat.add_sub_assoc (by decide : 4 ≤ 20) v] at h
        exact_mod_cast h
      show (b (v + 230) : ℤ) = 2 * b (v + 229) - 3 * b (v + 228) + 4 * b (v + 227) - 5 * b (v + 226) + 5 * b (v + 225) - 4 * b (v + 224) + 4 * b (v + 223) - 4 * b (v + 222) + 4 * b (v + 221) - 4 * b (v + 220) + 5 * b (v + 219) - 5 * b (v + 218) + 4 * b (v + 217) - 3 * b (v + 216) + 2 * b (v + 215) - b (v + 214)
      linear_combination s20 - (2) * s19 - (-3) * s18 - (4) * s17 - (-5) * s16 - (5) * s15 - (-4) * s14 - (4) * s13 - (-4) * s12 - (4) * s11 - (-4) * s10 - (5) * s9 - (-5) * s8 - (4) * s7 - (-3) * s6 - (2) * s5 - (-1) * s4 + h0 + hd

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 19 < n → (a n : ℤ) = 2 * a (n - 1) - 3 * a (n - 2) + 4 * a (n - 3) - 5 * a (n - 4) + 5 * a (n - 5) - 4 * a (n - 6) + 4 * a (n - 7) - 4 * a (n - 8) + 4 * a (n - 9) - 4 * a (n - 10) + 5 * a (n - 11) - 5 * a (n - 12) + 4 * a (n - 13) - 3 * a (n - 14) + 2 * a (n - 15) - a (n - 16) := by
  intro n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 20 := ⟨n - 20, by omega⟩
  rw [show q + 20 - 1 = q + 19 from Nat.add_sub_assoc (by decide : 1 ≤ 20) q, show q + 20 - 2 = q + 18 from Nat.add_sub_assoc (by decide : 2 ≤ 20) q, show q + 20 - 3 = q + 17 from Nat.add_sub_assoc (by decide : 3 ≤ 20) q, show q + 20 - 4 = q + 16 from Nat.add_sub_assoc (by decide : 4 ≤ 20) q, show q + 20 - 5 = q + 15 from Nat.add_sub_assoc (by decide : 5 ≤ 20) q, show q + 20 - 6 = q + 14 from Nat.add_sub_assoc (by decide : 6 ≤ 20) q, show q + 20 - 7 = q + 13 from Nat.add_sub_assoc (by decide : 7 ≤ 20) q, show q + 20 - 8 = q + 12 from Nat.add_sub_assoc (by decide : 8 ≤ 20) q, show q + 20 - 9 = q + 11 from Nat.add_sub_assoc (by decide : 9 ≤ 20) q, show q + 20 - 10 = q + 10 from Nat.add_sub_assoc (by decide : 10 ≤ 20) q, show q + 20 - 11 = q + 9 from Nat.add_sub_assoc (by decide : 11 ≤ 20) q, show q + 20 - 12 = q + 8 from Nat.add_sub_assoc (by decide : 12 ≤ 20) q, show q + 20 - 13 = q + 7 from Nat.add_sub_assoc (by decide : 13 ≤ 20) q, show q + 20 - 14 = q + 6 from Nat.add_sub_assoc (by decide : 14 ≤ 20) q, show q + 20 - 15 = q + 5 from Nat.add_sub_assoc (by decide : 15 ≤ 20) q, show q + 20 - 16 = q + 4 from Nat.add_sub_assoc (by decide : 16 ≤ 20) q]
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

/-- The coefficients of A * DEN and NUM agree below 20, in natural numbers (negative terms moved
across). -/
def gfL (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (b n) (Nat.mul 3 (bk n 2))) (Nat.mul 5 (bk n 4))) (Nat.mul 4 (bk n 6))) (Nat.mul 4 (bk n 8))) (Nat.mul 4 (bk n 10))) (Nat.mul 5 (bk n 12))) (Nat.mul 3 (bk n 14))) (bk n 16)) (ind n 17)) (ind n 19)

def gfR (n : ℕ) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul 2 (bk n 1)) (Nat.mul 4 (bk n 3))) (Nat.mul 5 (bk n 5))) (Nat.mul 4 (bk n 7))) (Nat.mul 4 (bk n 9))) (Nat.mul 5 (bk n 11))) (Nat.mul 4 (bk n 13))) (Nat.mul 2 (bk n 15))) (ind n 0)) (Nat.mul 2 (ind n 1))) (Nat.mul 4 (ind n 2))) (Nat.mul 5 (ind n 3))) (Nat.mul 5 (ind n 4))) (Nat.mul 11 (ind n 5))) (Nat.mul 8 (ind n 6))) (Nat.mul 12 (ind n 7))) (Nat.mul 10 (ind n 8))) (Nat.mul 9 (ind n 9))) (Nat.mul 13 (ind n 10))) (Nat.mul 6 (ind n 11))) (Nat.mul 10 (ind n 12))) (Nat.mul 2 (ind n 13))) (Nat.mul 6 (ind n 14))) (ind n 15)) (Nat.mul 2 (ind n 16))) (ind n 18)

def gfK : PLift ((allR 20 fun n => Nat.beq (gfL n) (gfR n)) = true) :=
  ⟨by decide +kernel⟩

/-- The coefficient identity of the g.f. below 20, from the kernel check. -/
theorem gf_low (n : ℕ) (hn : n < 20) :
    1 * (b (n) : ℚ) - 2 * (if 1 ≤ n then (b (n - 1) : ℚ) else 0) + 3 * (if 2 ≤ n then (b (n - 2) : ℚ) else 0) - 4 * (if 3 ≤ n then (b (n - 3) : ℚ) else 0) + 5 * (if 4 ≤ n then (b (n - 4) : ℚ) else 0) - 5 * (if 5 ≤ n then (b (n - 5) : ℚ) else 0) + 4 * (if 6 ≤ n then (b (n - 6) : ℚ) else 0) - 4 * (if 7 ≤ n then (b (n - 7) : ℚ) else 0) + 4 * (if 8 ≤ n then (b (n - 8) : ℚ) else 0) - 4 * (if 9 ≤ n then (b (n - 9) : ℚ) else 0) + 4 * (if 10 ≤ n then (b (n - 10) : ℚ) else 0) - 5 * (if 11 ≤ n then (b (n - 11) : ℚ) else 0) + 5 * (if 12 ≤ n then (b (n - 12) : ℚ) else 0) - 4 * (if 13 ≤ n then (b (n - 13) : ℚ) else 0) + 3 * (if 14 ≤ n then (b (n - 14) : ℚ) else 0) - 2 * (if 15 ≤ n then (b (n - 15) : ℚ) else 0) + 1 * (if 16 ≤ n then (b (n - 16) : ℚ) else 0) =
      (if n = 0 then (1 : ℚ) else 0) * 1 + (if n = 1 then (1 : ℚ) else 0) * 2 + (if n = 2 then (1 : ℚ) else 0) * 4 + (if n = 3 then (1 : ℚ) else 0) * 5 + (if n = 4 then (1 : ℚ) else 0) * 5 + (if n = 5 then (1 : ℚ) else 0) * 11 + (if n = 6 then (1 : ℚ) else 0) * 8 + (if n = 7 then (1 : ℚ) else 0) * 12 + (if n = 8 then (1 : ℚ) else 0) * 10 + (if n = 9 then (1 : ℚ) else 0) * 9 + (if n = 10 then (1 : ℚ) else 0) * 13 + (if n = 11 then (1 : ℚ) else 0) * 6 + (if n = 12 then (1 : ℚ) else 0) * 10 + (if n = 13 then (1 : ℚ) else 0) * 2 + (if n = 14 then (1 : ℚ) else 0) * 6 + (if n = 15 then (1 : ℚ) else 0) * 1 + (if n = 16 then (1 : ℚ) else 0) * 2 - (if n = 17 then (1 : ℚ) else 0) * 1 + (if n = 18 then (1 : ℚ) else 0) * 1 - (if n = 19 then (1 : ℚ) else 0) * 1 := by
  have h := (allR_iff _ _).1 gfK.down n hn
  rw [Nat.beq_eq] at h
  have hq := congrArg (Nat.cast : ℕ → ℚ) h
  simp only [gfL, gfR, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero, cast_bk, cast_ind] at hq
  linarith

/-- The coefficient identity of the g.f. from 20 on, from the recurrence. -/
theorem gf_high (q : ℕ) :
    1 * (b (q + 20) : ℚ) - 2 * (if 1 ≤ q + 20 then (b (q + 20 - 1) : ℚ) else 0) + 3 * (if 2 ≤ q + 20 then (b (q + 20 - 2) : ℚ) else 0) - 4 * (if 3 ≤ q + 20 then (b (q + 20 - 3) : ℚ) else 0) + 5 * (if 4 ≤ q + 20 then (b (q + 20 - 4) : ℚ) else 0) - 5 * (if 5 ≤ q + 20 then (b (q + 20 - 5) : ℚ) else 0) + 4 * (if 6 ≤ q + 20 then (b (q + 20 - 6) : ℚ) else 0) - 4 * (if 7 ≤ q + 20 then (b (q + 20 - 7) : ℚ) else 0) + 4 * (if 8 ≤ q + 20 then (b (q + 20 - 8) : ℚ) else 0) - 4 * (if 9 ≤ q + 20 then (b (q + 20 - 9) : ℚ) else 0) + 4 * (if 10 ≤ q + 20 then (b (q + 20 - 10) : ℚ) else 0) - 5 * (if 11 ≤ q + 20 then (b (q + 20 - 11) : ℚ) else 0) + 5 * (if 12 ≤ q + 20 then (b (q + 20 - 12) : ℚ) else 0) - 4 * (if 13 ≤ q + 20 then (b (q + 20 - 13) : ℚ) else 0) + 3 * (if 14 ≤ q + 20 then (b (q + 20 - 14) : ℚ) else 0) - 2 * (if 15 ≤ q + 20 then (b (q + 20 - 15) : ℚ) else 0) + 1 * (if 16 ≤ q + 20 then (b (q + 20 - 16) : ℚ) else 0) =
      (if q + 20 = 0 then (1 : ℚ) else 0) * 1 + (if q + 20 = 1 then (1 : ℚ) else 0) * 2 + (if q + 20 = 2 then (1 : ℚ) else 0) * 4 + (if q + 20 = 3 then (1 : ℚ) else 0) * 5 + (if q + 20 = 4 then (1 : ℚ) else 0) * 5 + (if q + 20 = 5 then (1 : ℚ) else 0) * 11 + (if q + 20 = 6 then (1 : ℚ) else 0) * 8 + (if q + 20 = 7 then (1 : ℚ) else 0) * 12 + (if q + 20 = 8 then (1 : ℚ) else 0) * 10 + (if q + 20 = 9 then (1 : ℚ) else 0) * 9 + (if q + 20 = 10 then (1 : ℚ) else 0) * 13 + (if q + 20 = 11 then (1 : ℚ) else 0) * 6 + (if q + 20 = 12 then (1 : ℚ) else 0) * 10 + (if q + 20 = 13 then (1 : ℚ) else 0) * 2 + (if q + 20 = 14 then (1 : ℚ) else 0) * 6 + (if q + 20 = 15 then (1 : ℚ) else 0) * 1 + (if q + 20 = 16 then (1 : ℚ) else 0) * 2 - (if q + 20 = 17 then (1 : ℚ) else 0) * 1 + (if q + 20 = 18 then (1 : ℚ) else 0) * 1 - (if q + 20 = 19 then (1 : ℚ) else 0) * 1 := by
  have h : (b (q + 20) : ℤ) = 2 * b (q + 19) - 3 * b (q + 18) + 4 * b (q + 17) - 5 * b (q + 16) + 5 * b (q + 15) - 4 * b (q + 14) + 4 * b (q + 13) - 4 * b (q + 12) + 4 * b (q + 11) - 4 * b (q + 10) + 5 * b (q + 9) - 5 * b (q + 8) + 4 * b (q + 7) - 3 * b (q + 6) + 2 * b (q + 5) - b (q + 4) := b_recur (q + 0)
  have hq := congrArg (fun z : ℤ => (z : ℚ)) h
  push_cast at hq
  simp only [show q + 20 - 1 = q + 19 from Nat.add_sub_assoc (by decide : 1 ≤ 20) q, show q + 20 - 2 = q + 18 from Nat.add_sub_assoc (by decide : 2 ≤ 20) q, show q + 20 - 3 = q + 17 from Nat.add_sub_assoc (by decide : 3 ≤ 20) q, show q + 20 - 4 = q + 16 from Nat.add_sub_assoc (by decide : 4 ≤ 20) q, show q + 20 - 5 = q + 15 from Nat.add_sub_assoc (by decide : 5 ≤ 20) q, show q + 20 - 6 = q + 14 from Nat.add_sub_assoc (by decide : 6 ≤ 20) q, show q + 20 - 7 = q + 13 from Nat.add_sub_assoc (by decide : 7 ≤ 20) q, show q + 20 - 8 = q + 12 from Nat.add_sub_assoc (by decide : 8 ≤ 20) q, show q + 20 - 9 = q + 11 from Nat.add_sub_assoc (by decide : 9 ≤ 20) q, show q + 20 - 10 = q + 10 from Nat.add_sub_assoc (by decide : 10 ≤ 20) q, show q + 20 - 11 = q + 9 from Nat.add_sub_assoc (by decide : 11 ≤ 20) q, show q + 20 - 12 = q + 8 from Nat.add_sub_assoc (by decide : 12 ≤ 20) q, show q + 20 - 13 = q + 7 from Nat.add_sub_assoc (by decide : 13 ≤ 20) q, show q + 20 - 14 = q + 6 from Nat.add_sub_assoc (by decide : 14 ≤ 20) q, show q + 20 - 15 = q + 5 from Nat.add_sub_assoc (by decide : 15 ≤ 20) q, show q + 20 - 16 = q + 4 from Nat.add_sub_assoc (by decide : 16 ≤ 20) q, show 1 ≤ q + 20 from le_trans (by decide : 1 ≤ 20) (Nat.le_add_left 20 q), show 2 ≤ q + 20 from le_trans (by decide : 2 ≤ 20) (Nat.le_add_left 20 q), show 3 ≤ q + 20 from le_trans (by decide : 3 ≤ 20) (Nat.le_add_left 20 q), show 4 ≤ q + 20 from le_trans (by decide : 4 ≤ 20) (Nat.le_add_left 20 q), show 5 ≤ q + 20 from le_trans (by decide : 5 ≤ 20) (Nat.le_add_left 20 q), show 6 ≤ q + 20 from le_trans (by decide : 6 ≤ 20) (Nat.le_add_left 20 q), show 7 ≤ q + 20 from le_trans (by decide : 7 ≤ 20) (Nat.le_add_left 20 q), show 8 ≤ q + 20 from le_trans (by decide : 8 ≤ 20) (Nat.le_add_left 20 q), show 9 ≤ q + 20 from le_trans (by decide : 9 ≤ 20) (Nat.le_add_left 20 q), show 10 ≤ q + 20 from le_trans (by decide : 10 ≤ 20) (Nat.le_add_left 20 q), show 11 ≤ q + 20 from le_trans (by decide : 11 ≤ 20) (Nat.le_add_left 20 q), show 12 ≤ q + 20 from le_trans (by decide : 12 ≤ 20) (Nat.le_add_left 20 q), show 13 ≤ q + 20 from le_trans (by decide : 13 ≤ 20) (Nat.le_add_left 20 q), show 14 ≤ q + 20 from le_trans (by decide : 14 ≤ 20) (Nat.le_add_left 20 q), show 15 ≤ q + 20 from le_trans (by decide : 15 ≤ 20) (Nat.le_add_left 20 q), show 16 ≤ q + 20 from le_trans (by decide : 16 ≤ 20) (Nat.le_add_left 20 q), show ¬ q + 20 = 0 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 1 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 2 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 3 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 3 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 4 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 4 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 5 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 5 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 6 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 6 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 7 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 7 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 8 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 8 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 9 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 9 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 10 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 10 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 11 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 11 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 12 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 12 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 13 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 13 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 14 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 14 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 15 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 15 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 16 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 16 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 17 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 17 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 18 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 18 < 20) (Nat.le_add_left 20 q)), show ¬ q + 20 = 19 from Nat.ne_of_gt (lt_of_lt_of_le (by decide : 19 < 20) (Nat.le_add_left 20 q)), if_true, if_false]
  linear_combination (1) * hq

open PowerSeries in
/-- The denominator times A, as a sum of monomials. -/
theorem gf_den (A : ℚ⟦X⟧) : A * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) = C 1 * A - C 2 * (A * X ^ 1) + C 3 * (A * X ^ 2) - C 4 * (A * X ^ 3) + C 5 * (A * X ^ 4) - C 5 * (A * X ^ 5) + C 4 * (A * X ^ 6) - C 4 * (A * X ^ 7) + C 4 * (A * X ^ 8) - C 4 * (A * X ^ 9) + C 4 * (A * X ^ 10) - C 5 * (A * X ^ 11) + C 5 * (A * X ^ 12) - C 4 * (A * X ^ 13) + C 3 * (A * X ^ 14) - C 2 * (A * X ^ 15) + C 1 * (A * X ^ 16) := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The numerator as a sum of monomials. -/
theorem gf_num : (-X ^ 19 + X ^ 18 - X ^ 17 + 2 * X ^ 16 + X ^ 15 + 6 * X ^ 14 + 2 * X ^ 13 + 10 * X ^ 12 + 6 * X ^ 11 + 13 * X ^ 10 + 9 * X ^ 9 + 10 * X ^ 8 + 12 * X ^ 7 + 8 * X ^ 6 + 11 * X ^ 5 + 5 * X ^ 4 + 5 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1 : ℚ⟦X⟧) = X ^ 0 * C 1 + X ^ 1 * C 2 + X ^ 2 * C 4 + X ^ 3 * C 5 + X ^ 4 * C 5 + X ^ 5 * C 11 + X ^ 6 * C 8 + X ^ 7 * C 12 + X ^ 8 * C 10 + X ^ 9 * C 9 + X ^ 10 * C 13 + X ^ 11 * C 6 + X ^ 12 * C 10 + X ^ 13 * C 2 + X ^ 14 * C 6 + X ^ 15 * C 1 + X ^ 16 * C 2 - X ^ 17 * C 1 + X ^ 18 * C 1 - X ^ 19 * C 1 := by
  simp only [map_ofNat, map_one]
  ring

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 19 + X ^ 18 - X ^ 17 + 2 * X ^ 16 + X ^ 15 + 6 * X ^ 14 + 2 * X ^ 13 + 10 * X ^ 12 + 6 * X ^ 11 + 13 * X ^ 10 + 9 * X ^ 9 + 10 * X ^ 8 + 12 * X ^ 7 + 8 * X ^ 6 + 11 * X ^ 5 + 5 * X ^ 4 + 5 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1 := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  rw [gf_den A, gf_num]
  ext n
  have hc : ∀ k, coeff k A = (b k : ℚ) := fun k => by rw [hA, coeff_mk, a_eq_b]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 20 with hn | hn
  · linarith [gf_low n hn]
  · obtain ⟨q, rfl⟩ : ∃ q, n = q + 20 := ⟨n - 20, by omega⟩
    linarith [gf_high q]

end Count

open PowerSeries in
/-- The generating function. -/
theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 19 + X ^ 18 - X ^ 17 + 2 * X ^ 16 + X ^ 15 + 6 * X ^ 14 + 2 * X ^ 13 + 10 * X ^ 12 + 6 * X ^ 11 + 13 * X ^ 10 + 9 * X ^ 9 + 10 * X ^ 8 + 12 * X ^ 7 + 8 * X ^ 6 + 11 * X ^ 5 + 5 * X ^ 4 + 5 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1 := Count.gf

/-- The recurrence. -/
theorem recur : ∀ n : ℕ, 19 < n → (a n : ℤ) = 2 * a (n - 1) - 3 * a (n - 2) + 4 * a (n - 3) - 5 * a (n - 4) + 5 * a (n - 5) - 4 * a (n - 6) + 4 * a (n - 7) - 4 * a (n - 8) + 4 * a (n - 9) - 4 * a (n - 10) + 5 * a (n - 11) - 5 * a (n - 12) + 4 * a (n - 13) - 3 * a (n - 14) + 2 * a (n - 15) - a (n - 16) := Count.recur

open PowerSeries in
/-- main of the statement, word for word. -/
theorem conjecture :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (X ^ 2 - X + 1) * (X ^ 2 + X + 1) * (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1)) =
      -X ^ 19 + X ^ 18 - X ^ 17 + 2 * X ^ 16 + X ^ 15 + 6 * X ^ 14 + 2 * X ^ 13 + 10 * X ^ 12 + 6 * X ^ 11 + 13 * X ^ 10 + 9 * X ^ 9 + 10 * X ^ 8 + 12 * X ^ 7 + 8 * X ^ 6 + 11 * X ^ 5 + 5 * X ^ 4 + 5 * X ^ 3 + 4 * X ^ 2 + 2 * X + 1 ∧
    ∀ n : ℕ, 19 < n → (a n : ℤ) = 2 * a (n - 1) - 3 * a (n - 2) + 4 * a (n - 3) - 5 * a (n - 4) + 5 * a (n - 5) - 4 * a (n - 6) + 4 * a (n - 7) - 4 * a (n - 8) + 4 * a (n - 9) - 4 * a (n - 10) + 5 * a (n - 11) - 5 * a (n - 12) + 4 * a (n - 13) - 3 * a (n - 14) + 2 * a (n - 15) - a (n - 16) :=
  ⟨gf, recur⟩

end OMA.S_oeis_a313217

theorem OMA.solution : type_of% @OMA.S_oeis_a313217.main :=
  OMA.S_oeis_a313217.conjecture
