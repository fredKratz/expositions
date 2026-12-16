import OMAStatements.S_oeis_a349787
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib

/-!
Zhi-Wei Sun, OEIS A349787. Statement #32382. The witness 60104967 is due to
AndrewG179 in the first disproof, #171566. It also refutes Conjecture 2 in
the OEIS entry: neither summand needs to be restricted to a square or cube.
We include zero and one among perfect powers and allow either summand order.
-/

namespace A349787

private abbrev N : ℕ := 60104967

-- After subtracting the two powers of two, only these remainders are possible.
private def remainders : List ℕ :=
  ((List.range 26).flatMap fun a => (List.range (a+1)).map fun b => 2^a + 2^b).filterMap
    fun s => if s ≤ N then some (N-s) else none

private theorem in_remainders {a b r : ℕ} (hb : b ≤ a) (h : N = r + 2^a + 2^b) :
    r ∈ remainders := by
  have ha : a < 26 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    exact ((Nat.le_add_left _ r).trans ((Nat.le_add_right _ (2^b)).trans h.symm.le)).trans_lt (by decide : N < 2^26)
  have hs : 2^a + 2^b ≤ N := by omega
  apply List.mem_filterMap.mpr
  refine ⟨_, List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha,
    List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), rfl⟩⟩, ?_⟩
  simp [hs, show N - (2^a + 2^b) = r by omega]

-- For exponent 2j+3 the table gives the first base whose power exceeds N.
private def width (j : ℕ) : ℕ :=
  [392,36,13,8,6,4,4,3,3,3,3,3][j]?.getD 0

private def higher : List ℕ :=
  (List.range 12).flatMap fun j =>
    (List.range (width j - 2)).map fun i => (i+2)^(2*j+3)

private theorem bound : ∀ j : Fin 12, N < (width j)^(2*(j:ℕ)+3) := by decide

private theorem classify {x e : ℕ} (he : 2 ≤ e) (h : x^e ≤ N) :
    (∃ z : ℕ, x^e = z^2) ∨ x^e ∈ higher := by
  by_cases hx : x ≤ 1
  · left
    interval_cases x
    · exact ⟨0, by simp [zero_pow (by omega : e ≠ 0)]⟩
    · exact ⟨1, by simp⟩
  obtain ⟨k,hk | hk⟩ := Nat.even_or_odd' e
  · exact Or.inl ⟨x^k, by rw [hk, mul_comm 2 k, pow_mul]⟩
  have eb : e < 26 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (by omega : 2 ≤ x) e).trans_lt (h.trans_lt (by decide : N < 2^26)))
  let j := k-1
  have hj : j < 12 := by dsimp [j]; omega
  have ej : 2*j+3 = e := by dsimp [j]; omega
  have xb : x < width j := by
    by_contra! hn
    have hh := (bound ⟨j,hj⟩).trans_le (Nat.pow_le_pow_left hn (2*j+3))
    rw [ej] at hh
    omega
  right
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr hj, List.mem_map.mpr ⟨x-2, List.mem_range.mpr (by omega), ?_⟩⟩
  rw [ej, show x-2+2=x by omega]

-- Each mask records possible residues. A set bit only permits further testing.
private def testMasks (ms : List (ℕ × ℕ)) (v : ℕ) : Bool :=
  ms.all fun (m,bits) => bits.testBit (v % m)

private def squares : List (ℕ × ℕ) :=
  [(256, 0x202021202020212020202120203021202020212020202130202021202030213),
   (315, 0x402082010440290000080600482010610082000481008442002418082280410002401002010213),
   (221, 0x12113018868c17402b011040836001b04082203500ba0c5846032213),
   (97, 0x1eb628b476067981b8b451b5f),
   (139, 0x30ab7730c190a4be0af82daf67cf3112af3),
   (89, 0x1b3c3b902a6b59502770f37),
   (73, 0x1eb22c742790b8d135f),
   (19, 0x30af3),
   (29, 0x13d122f3)]

private def powers : List (ℕ × ℕ) :=
  [(657, 0x103814440010800862303808020a070180a05018240c000101800020080004400480c4109800000e00204141000020000c4402008000401000060300004080602810130100010054723018040401108030717),
   (741, 0x1022884c46c0001030810500284000090000a0c00a0840c880013022014640a14410588084002160060802408800124402408004110181001068463208c1d888203903200040c0041200810001240000a1000c2003221102c18c061102),
   (496, 0x81030229a202008b000808aaa808032900202aab202801a30080aba98181238903022ba20a010b880809a2a9080129002022aa202809a00082abaa818103),
   (755, 0x50c010bcc04824584ac352122412413d1a030831a1717800944891d4a686344824007a10063f430222f0010011436b092c78904900f6640c6b0600cda21a4122c7d65ad8d122900168c0181d0c011bc004a2458d2435b1a2412013f18070c),
   (762, 0x16504c2061009802502600a08d2c82096c209c50c6813e05604c816b0a190436d041b4a10500640a4019090714328a6fba82e1430a00c8160132040c68761cdfe584c2c69409980c02640a1950c829beca09850c0813201a04e09410a190536),
   (727, 0x7ad8a390c84a8601a5816091150c0054ac62890f2a0196c293090d840004f62648a068048147002a1ad04912833cc148830b105600e68130160513244e280823b084c941698014e00146312a08162b994601a7006152130fc5995e),
   (258, 0x3548c34969fea908610b57d3295ea322fab42184245fe7a4b0848beb9ac6319d7),
   (629, 0x10ac824d438564026a1d2b201350a158009a850bc804f4287648068143fa01368e159809a878ac804d5a856022eb1c2b295b50e159109e87cad806d438161326a3c2b001350a159039a873ec808d52)]


private def possible (n : ℕ) := testMasks squares n || testMasks powers n

private theorem possible_of {n : ℕ} (h : (∃ z : ℕ, n = z^2) ∨ n ∈ higher) :
    possible n = true := by
  rcases h with ⟨z,rfl⟩ | h
  · simp only [possible, Bool.or_eq_true]; left
    have tab : squares.all (fun (m,bits) => 0 < m &&
      (List.range m).all (fun i => bits.testBit (i^2 % m))) = true := by decide +kernel
    apply List.all_eq_true.mpr
    rintro ⟨m,bits⟩ hm
    have ok := List.all_eq_true.mp tab _ hm
    change (decide (0 < m) && _) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hp,hw⟩ := ok
    have hz := List.all_eq_true.mp hw (z % m) (List.mem_range.mpr (Nat.mod_lt _ hp))
    simpa only [← Nat.pow_mod] using hz
  · simp only [possible, Bool.or_eq_true]; right
    have tab : higher.all (testMasks powers) = true := by decide +kernel
    exact List.all_eq_true.mp tab _ h

private def excludes (r : ℕ) : Bool :=
  !decide (∃ x y : ℕ, r = x^2 + y^2) &&
    higher.all fun u => r < u || !possible (r-u)

private def row (a : ℕ) : Bool :=
  (List.range (a+1)).all fun b =>
    let s := 2^a + 2^b
    decide (N < s) || excludes (N-s)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rows (a : Fin 26) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem excluded (r : ℕ) (hr : r ∈ remainders) : excludes r = true := by
  obtain ⟨s,hs,he⟩ := List.mem_filterMap.mp hr
  obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hs
  obtain ⟨b,hbin,rfl⟩ := List.mem_map.mp hb
  have ha' := List.mem_range.mp ha
  split_ifs at he with h
  · cases he
    have hx := List.all_eq_true.mp (rows ⟨a,ha'⟩) b hbin
    simpa [show ¬ N < 2^a+2^b by omega] using hx

-- Sun's weaker conjecture also fails, for arbitrary perfect-power exponents.
theorem no_perfect_powers (x y e f a b : ℕ) (he : 2 ≤ e) (hf : 2 ≤ f) :
    60104967 ≠ x^e + y^f + 2^a + 2^b := by
  change N ≠ _
  intro eqn
  have hr : x^e + y^f ∈ remainders := by
    rcases le_total b a with h | h
    · exact in_remainders h eqn
    · exact in_remainders h (by omega)
  have h := excluded _ hr
  simp only [excludes, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.all_eq_true] at h
  have hx := classify he (show x^e ≤ N by rw [eqn]; exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..))
  have hy := classify hf (show y^f ≤ N by rw [eqn]; exact ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..))
  have out {u v : ℕ} (hu : u ∈ higher) (hv : possible v = true)
      (hadd : x^e + y^f = u+v) : False := by
    have bad := h.2 u hu
    rw [hadd, Nat.add_sub_cancel_left, hv] at bad
    simp at bad
  rcases hx with ⟨s,hs⟩ | hx'
  · rcases hy with ⟨t,ht⟩ | hy'
    · exact h.1 ⟨s,t, by rw [hs,ht]⟩
    · exact out hy' (possible_of (Or.inl ⟨s,hs⟩)) (Nat.add_comm ..)
  · exact out hx' (possible_of hy) rfl

end A349787

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349787.main) := by
  intro h
  obtain ⟨x,y,a,b,k,_,_,hk,he⟩ := h 60104967 (by decide)
  exact A349787.no_perfect_powers x y 2 k a b (by decide) (by omega) he
