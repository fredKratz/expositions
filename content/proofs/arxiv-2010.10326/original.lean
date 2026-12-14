/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit 4221f045672622c9f821de17b7ed648d73ad28b9).
Proof from @MattGaiser (PR #185132, commit 9dbf5d4aa78d7be6d51bbaa8c3f3ae5e808cd020).
Source: https://github.com/MattGaiser/open-math-agents/blob/9dbf5d4aa78d7be6d51bbaa8c3f3ae5e808cd020/proofs/arxiv-2010.10326.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_arxiv_2010_10326

/-!
A proof of the cyclomatic bound for vertex and edge metric dimension.

Starting with a nonempty resolving set, grow a subgraph whose vertices and edges
are each distinguished throughout the graph. A new root contributes the union
of its shortest paths to the current landmarks. When there is no common step
toward all landmarks, two children reach private terminals. The two free
outgoing arcs let the increase in cycle rank pay for the root landmark.
At a head reached by several charged arcs, mark all but one of their tails.

When growth stops, each exterior vertex has a parent one step closer to every
landmark. Its distance vector equals that of its parent edge plus one in every
coordinate. The remaining edges cost at most one landmark each.
-/

namespace X1Metric

variable {V : Type*} {G : SimpleGraph V}

/-- The predecessor lemma is from d5's MetricThreadStructure3. -/
theorem exists_predecessor (connected : G.Connected) (a u : V) (positive : 0 < G.dist a u) :
    ∃ w, G.Adj u w ∧ G.dist a w + 1 = G.dist a u := by
  obtain ⟨p, hp⟩ := connected.exists_walk_length_eq_dist u a
  cases p with
  | nil => simp at positive
  | @cons u w a huw p =>
    refine ⟨w, huw, ?_⟩
    have lower := SimpleGraph.dist_le p
    have upper := connected.dist_triangle (u := u) (v := w) (w := a)
    have huw1 := SimpleGraph.dist_eq_one_iff_adj.mpr huw
    simp only [SimpleGraph.Walk.length_cons] at hp
    rw [huw1] at upper
    rw [SimpleGraph.dist_comm (u := w) (v := a)] at lower upper
    rw [SimpleGraph.dist_comm (u := u) (v := a)] at hp upper
    omega

def OnGeodesic (G : SimpleGraph V) (r x z : V) : Prop :=
  G.dist r z = G.dist r x + G.dist x z

theorem geodesic_predecessor (connected : G.Connected) {r x z : V}
    (h : OnGeodesic G r x z) (hne : x ≠ z) :
    ∃ p, G.Adj z p ∧ G.dist r p + 1 = G.dist r z ∧ OnGeodesic G r x p := by
  obtain ⟨p, hp, hxp⟩ := exists_predecessor connected x z
    (Nat.pos_of_ne_zero (fun hz => hne (connected.dist_eq_zero_iff.mp hz)))
  have lower := connected.dist_triangle (u := r) (v := p) (w := z)
  have upper := connected.dist_triangle (u := r) (v := x) (w := p)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hp.symm] at lower
  unfold OnGeodesic at h ⊢
  exact ⟨p, hp, by omega, by omega⟩

end X1Metric

namespace X1Metric

variable {V : Type*} {G : SimpleGraph V}

theorem on_self_left (r z : V) : OnGeodesic G r r z := by
  simp [OnGeodesic]

theorem on_self_right (r z : V) : OnGeodesic G r z z := by
  simp [OnGeodesic]

theorem on_trans (connected : G.Connected) {r a b c : V}
    (hab : OnGeodesic G r a b) (hbc : OnGeodesic G r b c) : OnGeodesic G r a c := by
  have low := connected.dist_triangle (u := r) (v := a) (w := c)
  have high := connected.dist_triangle (u := a) (v := b) (w := c)
  unfold OnGeodesic at *
  omega

theorem on_of_step {r p b : V} (adj : G.Adj p b) (step : G.dist r p + 1 = G.dist r b) :
    OnGeodesic G r p b := by
  simpa only [OnGeodesic, SimpleGraph.dist_eq_one_iff_adj.mpr adj] using step.symm

theorem on_congr {r u v a : V} (depth : G.dist r u = G.dist r v)
    (same : G.dist a u = G.dist a v) : OnGeodesic G r u a ↔ OnGeodesic G r v a := by
  rw [SimpleGraph.dist_comm (u := a) (v := u), SimpleGraph.dist_comm (u := a) (v := v)] at same
  simp only [OnGeodesic, depth, same]

theorem entering_arc (connected : G.Connected) {r u w : V} (K : Set V)
    (hu : u ∉ K) (hw : w ∈ K) (huw : OnGeodesic G r u w) :
    ∃ p b, p ∉ K ∧ b ∈ K ∧ G.Adj p b ∧ G.dist r p + 1 = G.dist r b ∧
      OnGeodesic G r u p ∧ OnGeodesic G r b w := by
  suffices ∀ k w, G.dist r w = k → w ∈ K → OnGeodesic G r u w →
      ∃ p b, p ∉ K ∧ b ∈ K ∧ G.Adj p b ∧ G.dist r p + 1 = G.dist r b ∧
        OnGeodesic G r u p ∧ OnGeodesic G r b w by
    exact this _ w rfl hw huw
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w depth hw huw
    obtain ⟨p, adj, step, hup⟩ := geodesic_predecessor connected huw (fun h => hu (h ▸ hw))
    by_cases hp : p ∈ K
    · obtain ⟨q, b, hq, hb, qb, heights, huq, hbp⟩ := ih _ (by omega) p rfl hp hup
      exact ⟨q, b, hq, hb, qb, heights, huq, on_trans connected hbp (on_of_step adj.symm step)⟩
    · exact ⟨p, w, hp, hw, adj.symm, step, hup, on_self_right r w⟩

def NetVertex (G : SimpleGraph V) (r : V) (T : Set V) (w : V) : Prop :=
  ∃ t ∈ T, OnGeodesic G r w t

end X1Metric

/- Distance and incidence on shortest paths. -/

namespace X1Metric

variable {V : Type*} {G : SimpleGraph V}

noncomputable def pairDist (G : SimpleGraph V) (p a b : V) : ℕ := min (G.dist p a) (G.dist p b)

theorem pairDist_swap (p a b : V) : pairDist G p b a = pairDist G p a b := min_comm _ _

theorem pairDist_congr {a b c d : V} (h : s(a, b) = s(c, d)) (p : V) :
    pairDist G p a b = pairDist G p c d := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact min_comm _ _

theorem length_congr {a b c d : V} (h : s(a, b) = s(c, d)) : G.dist a b = G.dist c d := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact SimpleGraph.dist_comm

theorem on_level_le {r a b : V} (h : OnGeodesic G r a b) : G.dist r a ≤ G.dist r b := by
  unfold OnGeodesic at h
  omega

theorem eq_of_on_level (connected : G.Connected) {r a b : V}
    (h : OnGeodesic G r a b) (le : G.dist r b ≤ G.dist r a) : a = b := by
  unfold OnGeodesic at h
  exact connected.dist_eq_zero_iff.mp (by omega)

theorem pair_at_root {r a b : V} (hab : OnGeodesic G r a b) :
    pairDist G r a b = G.dist r a := min_eq_left (on_level_le hab)

theorem segment_interval (connected : G.Connected) {r t a b : V}
    (hab : OnGeodesic G r a b) (hbt : OnGeodesic G r b t) :
    G.dist r t = pairDist G r a b + G.dist a b + pairDist G t a b := by
  rw [pair_at_root hab]
  have hat := on_trans connected hab hbt
  unfold OnGeodesic at hab hbt hat
  unfold pairDist
  rw [SimpleGraph.dist_comm (u := t) (v := a), SimpleGraph.dist_comm (u := t) (v := b)]
  omega

theorem forward_if_interval (connected : G.Connected) {r t a b : V}
    (lo : G.dist r a ≤ G.dist r b)
    (record : G.dist r t = pairDist G r a b + G.dist a b + pairDist G t a b) :
    OnGeodesic G r a b ∧ OnGeodesic G r b t := by
  unfold pairDist at record
  rw [min_eq_left lo, SimpleGraph.dist_comm (u := t) (v := a),
    SimpleGraph.dist_comm (u := t) (v := b)] at record
  have ra := connected.dist_triangle (u := r) (v := a) (w := t)
  have rb := connected.dist_triangle (u := r) (v := b) (w := t)
  have ab := connected.dist_triangle (u := r) (v := a) (w := b)
  have at' := connected.dist_triangle (u := a) (v := b) (w := t)
  by_cases zero : G.dist a b = 0
  · have eq := connected.dist_eq_zero_iff.mp zero
    subst b
    simp only [SimpleGraph.dist_self, Nat.add_zero, min_self] at record
    exact ⟨on_self_right r a, record⟩
  · unfold OnGeodesic
    omega

theorem orient_interval (connected : G.Connected) {r t a b : V}
    (record : G.dist r t = pairDist G r a b + G.dist a b + pairDist G t a b) :
    ∃ c d, s(a, b) = s(c, d) ∧ OnGeodesic G r c d ∧ OnGeodesic G r d t := by
  by_cases le : G.dist r a ≤ G.dist r b
  · exact ⟨a, b, rfl, forward_if_interval connected le record⟩
  · have rev : G.dist r t = pairDist G r b a + G.dist b a + pairDist G t b a := by
      rw [pairDist_swap (G := G) r a b, SimpleGraph.dist_comm (u := b) (v := a),
        pairDist_swap (G := G) t a b]
      exact record
    exact ⟨b, a, Sym2.eq_iff.mpr (Or.inr ⟨rfl, rfl⟩),
      forward_if_interval connected (by omega) rev⟩

theorem prefix_transfer (connected : G.Connected) {r a b c d p : V}
    (hab : OnGeodesic G r a b) (hcd : OnGeodesic G r c d)
    (depth : G.dist r a = G.dist r c) (len : G.dist a b = G.dist c d)
    (same : pairDist G p a b = pairDist G p c d)
    (hpa : OnGeodesic G r p a) : OnGeodesic G r p c := by
  have low₁ := connected.dist_triangle (u := r) (v := p) (w := b)
  have low₂ := connected.dist_triangle (u := r) (v := p) (w := c)
  have low₃ := connected.dist_triangle (u := r) (v := p) (w := d)
  have close := connected.dist_triangle (u := p) (v := d) (w := c)
  rw [SimpleGraph.dist_comm (u := d) (v := c)] at close
  unfold OnGeodesic at *
  unfold pairDist at same
  omega

theorem upper_transfer (connected : G.Connected) {r p a b c d : V}
    (hab : OnGeodesic G r a b) (hcd : OnGeodesic G r c d)
    (depth : G.dist r a = G.dist r c) (len : G.dist a b = G.dist c d)
    (same : pairDist G p a b = pairDist G p c d)
    (hbp : OnGeodesic G r b p) : OnGeodesic G r d p := by
  have first := segment_interval connected hab hbp
  rw [pair_at_root hab, depth, ← pair_at_root hcd, len, same] at first
  exact (forward_if_interval connected (on_level_le hcd) first).2

theorem head_mark_eq (connected : G.Connected) {r a b c d : V}
    (hab : OnGeodesic G r a b) (depth : G.dist r a = G.dist r c)
    (pos : 0 < G.dist a b) (same : pairDist G b a b = pairDist G b c d) : b = d := by
  unfold pairDist at same
  rw [SimpleGraph.dist_self, Nat.min_zero] at same
  by_contra ne
  have nz : G.dist b d ≠ 0 := fun h => ne (connected.dist_eq_zero_iff.mp h)
  have eq := connected.dist_eq_zero_iff.mp (show G.dist b c = 0 by omega)
  unfold OnGeodesic at hab
  have eqd := congrArg (G.dist r) eq
  omega

end X1Metric

/- Shortest paths in one extension. -/

namespace X1Metric

variable {V : Type*} {G : SimpleGraph V}

def Arc (G : SimpleGraph V) (r : V) (T : Set V) (a b : V) : Prop :=
  G.Adj a b ∧ G.dist r a + 1 = G.dist r b ∧ NetVertex G r T b

theorem Arc.onPath {r a b : V} {T : Set V} (h : Arc G r T a b) :
    OnGeodesic G r a b := on_of_step h.1 h.2.1

theorem net_of_on (conn : G.Connected) {r a b : V} {T : Set V} (h : OnGeodesic G r a b)
    (hb : NetVertex G r T b) : NetVertex G r T a := by
  obtain ⟨t, ht, hbt⟩ := hb
  exact ⟨t, ht, on_trans conn h hbt⟩

theorem geodesic_successor (conn : G.Connected) {r a z : V}
    (haz : OnGeodesic G r a z) (hne : a ≠ z) :
    ∃ b, G.Adj a b ∧ G.dist r a + 1 = G.dist r b ∧ OnGeodesic G r b z := by
  obtain ⟨b, adj, step⟩ := exists_predecessor conn z a
    (Nat.pos_of_ne_zero (fun h => hne (conn.dist_eq_zero_iff.mp h).symm))
  rw [SimpleGraph.dist_comm (u := z) (v := b), SimpleGraph.dist_comm (u := z) (v := a)] at step
  have left := conn.dist_triangle (u := r) (v := a) (w := b)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr adj] at left
  have right := conn.dist_triangle (u := r) (v := b) (w := z)
  unfold OnGeodesic at *
  exact ⟨b, adj, by omega, by omega⟩

structure OutgoingRules (G : SimpleGraph V) (r : V) (U : Set V) (E : Set (Sym2 V))
    (T A : Set V) where
  root_out : r ∉ U
  old_ends : ∀ {a b}, s(a, b) ∈ E → a ∈ U ∧ b ∈ U
  original : T ⊆ A
  tag : V → V → Prop
  free : V → V → Prop
  starts : Set V
  terminal : V → V
  head : ∀ {a b}, tag a b → b ∈ A
  two_tails : ∀ {a c b}, tag a b → tag c b → a ≠ c → a ∈ A ∨ c ∈ A
  exterior : ∀ {a b}, a ∉ U → Arc G r T a b → tag a b ∨ free a b
  unique : ∀ {a b c}, a ≠ r → free a b → free a c → b = c
  old_mark : ∀ {a b}, a ∈ U → Arc G r T a b → s(a, b) ∉ E → a ∈ A
  old_heads : ∀ {a b c}, a ∈ U → Arc G r T a b → Arc G r T a c →
    s(a, b) ∉ E → s(a, c) ∉ E → b ≠ c → b ∈ A ∨ c ∈ A
  init : ∀ {b}, free r b → b ∈ starts
  init_ne : ∀ {b}, b ∈ starts → b ≠ r
  terminal_mem : ∀ {b}, b ∈ starts → terminal b ∈ T
  reach : ∀ {b}, b ∈ starts → OnGeodesic G r b (terminal b)
  exclusive : ∀ {b c}, b ∈ starts → c ∈ starts → b ≠ c → ¬OnGeodesic G r c (terminal b)
  follow : ∀ {i a b}, i ∈ starts → a ≠ r → OnGeodesic G r i a →
    OnGeodesic G r a (terminal i) → free a b → OnGeodesic G r b (terminal i)

variable {r : V} {U : Set V} {E : Set (Sym2 V)} {T A : Set V}

theorem OutgoingRules.depart (P : OutgoingRules G r U E T A) (conn : G.Connected)
    {p u : V} (hp : p ∈ U) (hu : u ∉ U) (hpu : OnGeodesic G r p u)
    (net : NetVertex G r T u) :
    ∃ a b, a ∈ U ∧ b ∉ U ∧ Arc G r T a b ∧ a ∈ A ∧
      OnGeodesic G r p a ∧ OnGeodesic G r b u := by
  classical
  obtain ⟨a, b, ha, hb, adj, step, hpa, hbu⟩ :=
    entering_arc conn Uᶜ (u := p) (w := u) (fun h => h hp) hu hpu
  have ina : a ∈ U := Classical.byContradiction ha
  have outb : b ∉ U := hb
  have arc : Arc G r T a b := ⟨adj, step, net_of_on conn hbu net⟩
  exact ⟨a, b, ina, outb, arc, P.old_mark ina arc (fun h => outb (P.old_ends h).2), hpa, hbu⟩

theorem OutgoingRules.single_root_ancestor (P : OutgoingRules G r U E T A) (conn : G.Connected)
    {u v : V} (distinct : u ≠ v) (lu : u ∉ U) (lv : v ∉ U)
    (nu : NetVertex G r T u) (nv : NetVertex G r T v)
    (level : G.dist r u = G.dist r v)
    (same : ∀ a ∈ A, OnGeodesic G r a u ↔ OnGeodesic G r a v) :
    ∀ p, OnGeodesic G r p u → OnGeodesic G r p v → p = r := by
  classical
  let common (p : V) := OnGeodesic G r p u ∧ OnGeodesic G r p v
  have ex : ∃ k, ∃ p, G.dist r u - G.dist r p = k ∧ common p :=
    ⟨_, r, rfl, on_self_left r u, on_self_left r v⟩
  obtain ⟨p, hp, hpu, hpv⟩ := Nat.find_spec ex
  have greatest {a : V} (hau : OnGeodesic G r a u) (hav : OnGeodesic G r a v) :
      G.dist r a ≤ G.dist r p := by
    have h := Nat.find_min' ex (show ∃ z, G.dist r u - G.dist r z = G.dist r u - G.dist r a ∧
      common z from ⟨a, rfl, hau, hav⟩)
    have := on_level_le hpu
    have := on_level_le hau
    omega
  have pneu : p ≠ u := by
    rintro rfl
    exact distinct (eq_of_on_level conn hpv (by omega))
  have pnev : p ≠ v := by
    rintro rfl
    exact distinct (eq_of_on_level conn hpu (by omega)).symm
  have stepU {b : V} (step : G.dist r p + 1 = G.dist r b) (hbu : OnGeodesic G r b u) :
      b ∉ A := fun h => by have := greatest hbu ((same b h).mp hbu); omega
  have stepV {b : V} (step : G.dist r p + 1 = G.dist r b) (hbv : OnGeodesic G r b v) :
      b ∉ A := fun h => by have := greatest ((same b h).mpr hbv) hbv; omega
  have hpRoot : p = r := by
    by_contra nr
    by_cases old : p ∈ U
    · obtain ⟨a, b, ha, hb, ab, markA, hpa, hbu⟩ := P.depart conn old lu hpu nu
      obtain ⟨c, d, hc, hd, cd, markC, hpc, hdv⟩ := P.depart conn old lv hpv nv
      have hau := on_trans conn ab.onPath hbu
      have hcv := on_trans conn cd.onPath hdv
      have pa := eq_of_on_level conn hpa (greatest hau ((same a markA).mp hau))
      have pc := eq_of_on_level conn hpc (greatest ((same c markC).mpr hcv) hcv)
      subst a
      subst c
      have bd : b ≠ d := by
        rintro rfl
        have := greatest hbu hdv
        have := ab.2.1
        omega
      exact (P.old_heads old ab cd (fun h => hb (P.old_ends h).2)
        (fun h => hd (P.old_ends h).2) bd).elim (stepU ab.2.1 hbu) (stepV cd.2.1 hdv)
    · obtain ⟨b, pb, sb, hbu⟩ := geodesic_successor conn hpu pneu
      obtain ⟨d, pd, sd, hdv⟩ := geodesic_successor conn hpv pnev
      have bfree := (P.exterior old ⟨pb, sb, net_of_on conn hbu nu⟩).resolve_left
        (fun t => stepU sb hbu (P.head t))
      have dfree := (P.exterior old ⟨pd, sd, net_of_on conn hdv nv⟩).resolve_left
        (fun t => stepV sd hdv (P.head t))
      have eq := P.unique nr bfree dfree
      subst d
      have := greatest hbu hdv
      omega
  intro z hzu hzv
  have h := greatest hzu hzv
  rw [hpRoot, SimpleGraph.dist_self] at h
  exact (conn.dist_eq_zero_iff.mp (by omega : G.dist r z = 0)).symm

theorem OutgoingRules.unmarked_route (P : OutgoingRules G r U E T A) (conn : G.Connected)
    {u : V} (out : u ∉ U) (nr : u ≠ r) (net : NetVertex G r T u)
    (unmarked : ∀ p ∈ A, OnGeodesic G r p u → p = r) :
    ∃ i ∈ P.starts, OnGeodesic G r i u ∧ OnGeodesic G r u (P.terminal i) := by
  suffices ∀ k u, G.dist r u = k → u ∉ U → u ≠ r → NetVertex G r T u →
      (∀ p ∈ A, OnGeodesic G r p u → p = r) →
      ∃ i ∈ P.starts, OnGeodesic G r i u ∧ OnGeodesic G r u (P.terminal i) by
    exact this _ u rfl out nr net unmarked
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hk out nr net unmarked
    obtain ⟨p, adj, step⟩ := exists_predecessor conn r u
      (Nat.pos_of_ne_zero (fun h => nr (conn.dist_eq_zero_iff.mp h).symm))
    have pu : Arc G r T p u := ⟨adj.symm, step, net⟩
    have pout : p ∉ U := by
      intro old
      have mark := P.old_mark old pu (fun e => out (P.old_ends e).2)
      exact P.root_out (unmarked p mark pu.onPath ▸ old)
    have fr := (P.exterior pout pu).resolve_left (fun h =>
      nr (unmarked u (P.head h) (on_self_right r u)))
    by_cases pr : p = r
    · subst p
      exact ⟨u, P.init fr, on_self_right r u, P.reach (P.init fr)⟩
    · obtain ⟨i, hi, hip, hpt⟩ := ih _ (by omega) p rfl pout pr (net_of_on conn pu.onPath net)
        (fun a ha hap => unmarked a ha (on_trans conn hap pu.onPath))
      exact ⟨i, hi, on_trans conn hip pu.onPath, P.follow hi pr hip hpt fr⟩

theorem OutgoingRules.paired_routes (P : OutgoingRules G r U E T A) (conn : G.Connected)
    {u v : V} (ne : u ≠ v) (ou : u ∉ U) (ov : v ∉ U)
    (nu : NetVertex G r T u) (nv : NetVertex G r T v)
    (level : G.dist r u = G.dist r v)
    (same : ∀ p ∈ A, OnGeodesic G r p u ↔ OnGeodesic G r p v) :
    ∃ i ∈ P.starts, ∃ j ∈ P.starts, i ≠ j ∧ OnGeodesic G r i u ∧
      OnGeodesic G r u (P.terminal i) ∧ OnGeodesic G r j v ∧ OnGeodesic G r v (P.terminal j) := by
  have alone := P.single_root_ancestor conn ne ou ov nu nv level same
  have ur : u ≠ r := by
    intro h
    have hz : G.dist r u = 0 := by rw [h, SimpleGraph.dist_self]
    exact ne (h.trans (conn.dist_eq_zero_iff.mp (by omega : G.dist r v = 0)))
  have vr : v ≠ r := by
    intro h
    have hz : G.dist r v = 0 := by rw [h, SimpleGraph.dist_self]
    exact ne ((conn.dist_eq_zero_iff.mp (by omega : G.dist r u = 0)).symm.trans h.symm)
  obtain ⟨i, hi, hiu, hut⟩ := P.unmarked_route conn ou ur nu
    (fun p h hp => alone p hp ((same p h).mp hp))
  obtain ⟨j, hj, hjv, hvt⟩ := P.unmarked_route conn ov vr nv
    (fun p h hp => alone p ((same p h).mpr hp) hp)
  refine ⟨i, hi, j, hj, ?_, hiu, hut, hjv, hvt⟩
  rintro rfl
  exact P.init_ne hi (alone _ hiu hjv)

end X1Metric

/- Individual identification of the new vertices and edges. -/

namespace X1Metric

variable {V : Type*} {G : SimpleGraph V} {r : V} {U : Set V} {E : Set (Sym2 V)} {T A : Set V}

theorem OutgoingRules.vertex_injective (P : OutgoingRules G r U E T A) (conn : G.Connected)
    {u v : V} (ou : u ∉ U) (ov : v ∉ U)
    (nu : NetVertex G r T u) (nv : NetVertex G r T v)
    (level : G.dist r u = G.dist r v) (same : ∀ a ∈ A, G.dist a u = G.dist a v) : u = v := by
  by_contra ne
  obtain ⟨i, hi, j, hj, ij, _, hut, hjv, _⟩ := P.paired_routes conn ne ou ov nu nv level
    (fun a ha => by
      have eq := same a ha
      have right : G.dist r a + G.dist a u = G.dist r a + G.dist a v := by rw [eq]
      unfold OnGeodesic
      omega)
  have hv := (on_congr level (same _ (P.original (P.terminal_mem hi)))).mp hut
  exact P.exclusive hi hj ij (on_trans conn hjv hv)

theorem OutgoingRules.edge_injective (P : OutgoingRules G r U E T A) (conn : G.Connected)
    {a b c d : V} (ab : Arc G r T a b) (cd : Arc G r T c d)
    (new₁ : s(a, b) ∉ E) (new₂ : s(c, d) ∉ E)
    (depth : G.dist r a = G.dist r c) (same : ∀ p ∈ A, pairDist G p a b = pairDist G p c d) :
    s(a, b) = s(c, d) := by
  classical
  have lab := SimpleGraph.dist_eq_one_iff_adj.mpr ab.1
  have lcd := SimpleGraph.dist_eq_one_iff_adj.mpr cd.1
  have len := lab.trans lcd.symm
  have prefixes (p : V) (hp : p ∈ A) : OnGeodesic G r p a ↔ OnGeodesic G r p c :=
    ⟨prefix_transfer conn ab.onPath cd.onPath depth len (same p hp),
     prefix_transfer conn cd.onPath ab.onPath depth.symm len.symm (same p hp).symm⟩
  have upper (p : V) (hp : p ∈ A) : OnGeodesic G r b p ↔ OnGeodesic G r d p :=
    ⟨upper_transfer conn ab.onPath cd.onPath depth len (same p hp),
     upper_transfer conn cd.onPath ab.onPath depth.symm len.symm (same p hp).symm⟩
  have marked_b (hb : b ∈ A) : b = d := head_mark_eq conn ab.onPath depth (by omega) (same b hb)
  have marked_d (hd : d ∈ A) : b = d :=
    (head_mark_eq conn cd.onPath depth.symm (by omega) (same d hd).symm).symm
  by_cases ac : a = c
  · subst c
    by_cases bd : b = d
    · rw [bd]
    · exfalso
      have unb : b ∉ A := fun h => bd (marked_b h)
      have und : d ∉ A := fun h => bd (marked_d h)
      by_cases old : a ∈ U
      · exact (P.old_heads old ab cd new₁ new₂ bd).elim unb und
      have bf := (P.exterior old ab).resolve_left (fun h => unb (P.head h))
      have df := (P.exterior old cd).resolve_left (fun h => und (P.head h))
      by_cases ar : a = r
      · subst a
        have hb := P.init bf
        have hd := P.init df
        have hdT := (upper _ (P.original (P.terminal_mem hb))).mp (P.reach hb)
        exact P.exclusive hb hd bd hdT
      · exact bd (P.unique ar bf df)
  · exfalso
    have unmA : a ∉ A := fun h => ac (eq_of_on_level conn
      ((prefixes a h).mp (on_self_right r a)) (by omega))
    have unmC : c ∉ A := fun h => ac (eq_of_on_level conn
      ((prefixes c h).mpr (on_self_right r c)) (by omega)).symm
    have outa : a ∉ U := fun h => unmA (P.old_mark h ab new₁)
    have outc : c ∉ U := fun h => unmC (P.old_mark h cd new₂)
    obtain ⟨i, hi, j, hj, ij, hia, hat, hjc, hct⟩ := P.paired_routes conn ac outa outc
      (net_of_on conn ab.onPath ab.2.2) (net_of_on conn cd.onPath cd.2.2) depth prefixes
    have ar : a ≠ r := by
      rintro rfl
      exact P.init_ne hi (eq_of_on_level conn hia (by simp))
    have cr : c ≠ r := by
      rintro rfl
      exact P.init_ne hj (eq_of_on_level conn hjc (by simp))
    have notFree₁ : ¬P.free a b := by
      intro free
      have hbt := P.follow hi ar hia hat free
      have hdt := (upper _ (P.original (P.terminal_mem hi))).mp hbt
      exact P.exclusive hi hj ij (on_trans conn hjc (on_trans conn cd.onPath hdt))
    have notFree₂ : ¬P.free c d := by
      intro free
      have hdt := P.follow hj cr hjc hct free
      have hbt := (upper _ (P.original (P.terminal_mem hj))).mpr hdt
      exact P.exclusive hj hi ij.symm (on_trans conn hia (on_trans conn ab.onPath hbt))
    have paid₁ := (P.exterior outa ab).resolve_right notFree₁
    have paid₂ := (P.exterior outc cd).resolve_right notFree₂
    have heads := marked_b (P.head paid₁)
    subst d
    exact (P.two_tails paid₁ paid₂ ac).elim unmA unmC

def IdentifiesVertices (G : SimpleGraph V) (U T : Set V) : Prop :=
  ∀ u ∈ U, ∀ v, (∀ s ∈ T, G.dist s u = G.dist s v) → u = v

def IdentifiesEdges (G : SimpleGraph V) (E : Set (Sym2 V)) (T : Set V) : Prop :=
  ∀ a b, s(a, b) ∈ E → ∀ c d, G.Adj c d →
    (∀ s ∈ T, pairDist G s a b = pairDist G s c d) → s(a, b) = s(c, d)

theorem OutgoingRules.protect_vertices (P : OutgoingRules G r U E T A) (conn : G.Connected)
    (hr : r ∈ A) (old : IdentifiesVertices G U T) :
    IdentifiesVertices G (U ∪ {w | NetVertex G r T w}) A := by
  intro u hu v same
  have oldSame := fun s (h : s ∈ T) => same s (P.original h)
  by_cases ou : u ∈ U
  · exact old u ou v oldSame
  by_cases ov : v ∈ U
  · exact (old v ov u (fun s hs => (oldSame s hs).symm)).symm
  have nu : NetVertex G r T u := hu.resolve_left ou
  obtain ⟨t, ht, hut⟩ := nu
  have level := same r hr
  have nv : NetVertex G r T v :=
    ⟨t, ht, (on_congr level (oldSame t ht)).mp hut⟩
  exact P.vertex_injective conn ou ov ⟨t, ht, hut⟩ nv level same

theorem OutgoingRules.protect_edges (P : OutgoingRules G r U E T A) (conn : G.Connected)
    (hr : r ∈ A) (old : IdentifiesEdges G E T) :
    IdentifiesEdges G (E ∪ {e | ∃ a b, e = s(a, b) ∧ Arc G r T a b}) A := by
  intro a b he c d cd same
  have oldSame := fun s (h : s ∈ T) => same s (P.original h)
  by_cases oa : s(a, b) ∈ E
  · exact old a b oa c d cd oldSame
  obtain ⟨u, v, huv, uv⟩ : ∃ u v, s(a, b) = s(u, v) ∧ Arc G r T u v := he.resolve_left oa
  by_cases oc : s(c, d) ∈ E
  · have eq := old c d oc u v uv.1 (fun s hs => (oldSame s hs).symm.trans (pairDist_congr huv s))
    exact huv.trans eq.symm
  obtain ⟨t, ht, hvt⟩ := uv.2.2
  have eqAt (p : V) (hp : p ∈ A) : pairDist G p u v = pairDist G p c d :=
    (pairDist_congr huv p).symm.trans (same p hp)
  have recd := segment_interval conn uv.onPath hvt
  rw [eqAt r hr, SimpleGraph.dist_eq_one_iff_adj.mpr uv.1,
    ← SimpleGraph.dist_eq_one_iff_adj.mpr cd, eqAt t (P.original ht)] at recd
  obtain ⟨w, z, hwz, onwz, onzt⟩ := orient_interval conn recd
  have len := (length_congr (G := G) hwz).symm.trans (SimpleGraph.dist_eq_one_iff_adj.mpr cd)
  have adj : G.Adj w z := SimpleGraph.dist_eq_one_iff_adj.mp len
  have step : G.dist r w + 1 = G.dist r z := by simpa only [OnGeodesic, len] using onwz.symm
  have wz : Arc G r T w z := ⟨adj, step, t, ht, onzt⟩
  have eq' (p : V) (hp : p ∈ A) : pairDist G p u v = pairDist G p w z :=
    (eqAt p hp).trans (pairDist_congr hwz p)
  have level := eq' r hr
  rw [pair_at_root uv.onPath, pair_at_root onwz] at level
  exact huv.trans ((P.edge_injective conn uv wz (fun h => oa (huv ▸ h))
    (fun h => oc (hwz ▸ h)) level eq').trans hwz.symm)

end X1Metric

/- Construction of the landmarks and the finite cardinality bound. -/

namespace X1Metric

variable {V : Type*} {G : SimpleGraph V}

structure Hull (G : SimpleGraph V) where
  verts : Finset V
  edges : Finset (Sym2 V)
  marks : Finset V
  inside : marks ⊆ verts
  endpoints : ∀ {a b}, s(a, b) ∈ edges → a ∈ verts ∧ b ∈ verts
  adj : ∀ {a b}, s(a, b) ∈ edges → G.Adj a b
  det_v : IdentifiesVertices G verts marks
  det_e : IdentifiesEdges G edges marks

structure Starts (G : SimpleGraph V) (r : V) (T : Finset V) where
  pts : Finset V
  dest : V → V
  arc : ∀ {i}, i ∈ pts → Arc G r T r i
  mem : ∀ {i}, i ∈ pts → dest i ∈ T
  reach : ∀ {i}, i ∈ pts → OnGeodesic G r i (dest i)
  excl : ∀ {i j}, i ∈ pts → j ∈ pts → i ≠ j → ¬OnGeodesic G r j (dest i)

theorem Starts.next (conn : G.Connected) (K : Hull G) {r : V} (B : Starts G r K.marks)
    {a : V} (ha : a ∉ K.verts) (net : NetVertex G r K.marks a) :
    ∃ b, Arc G r K.marks a b ∧ ∀ i ∈ B.pts, OnGeodesic G r i a →
      OnGeodesic G r a (B.dest i) → OnGeodesic G r b (B.dest i) := by
  classical
  by_cases qual : ∃ i ∈ B.pts, OnGeodesic G r i a ∧ OnGeodesic G r a (B.dest i)
  · obtain ⟨i, hi, hia, hat⟩ := qual
    have ne : a ≠ B.dest i := fun h => ha (h ▸ K.inside (B.mem hi))
    obtain ⟨b, ab, step, hbt⟩ := geodesic_successor conn hat ne
    refine ⟨b, ⟨ab, step, _, B.mem hi, hbt⟩, ?_⟩
    intro j hj hja haj
    by_cases eq : i = j
    · simpa [← eq] using hbt
    · exact False.elim (B.excl hi hj eq (on_trans conn hja hat))
  · obtain ⟨t, ht, hat⟩ := net
    obtain ⟨b, ab, step, hbt⟩ := geodesic_successor conn hat (fun h => ha (h ▸ K.inside ht))
    exact ⟨b, ⟨ab, step, t, ht, hbt⟩, fun i hi hia hai => False.elim (qual ⟨i, hi, hia, hai⟩)⟩

noncomputable def netVertices [Fintype V] (G : SimpleGraph V) (r : V) (T : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (NetVertex G r T)

noncomputable def netArcs [Fintype V] (G : SimpleGraph V) (r : V) (T : Finset V) :
    Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun a : V × V => Arc G r T a.1 a.2)

theorem mem_netVertices [Fintype V] {r a : V} {T : Finset V} :
    a ∈ netVertices G r T ↔ NetVertex G r T a := by
  classical
  simp [netVertices]

theorem mem_netArcs [Fintype V] {r a b : V} {T : Finset V} :
    (a, b) ∈ netArcs G r T ↔ Arc G r T a b := by
  classical
  simp [netArcs]

def unorderedArc (p : V × V) : Sym2 V := s(p.1, p.2)

theorem arc_image_injective [Fintype V] {r : V} {T : Finset V} :
    Set.InjOn (unorderedArc (V := V)) ↑(netArcs G r T) := by
  rintro ⟨a, b⟩ ha ⟨c, d⟩ hc same
  rcases Sym2.eq_iff.mp same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · have h₁ := (mem_netArcs.mp ha).2.1
    have h₂ := (mem_netArcs.mp hc).2.1
    dsimp only at h₁ h₂
    omega

theorem grow_with_starts [Fintype V] (conn : G.Connected) (K : Hull G) (r : V)
    (out : r ∉ K.verts) (inh : K.marks.Nonempty) (B : Starts G r K.marks) :
    ∃ K' : Hull G, K.marks ⊆ K'.marks ∧ r ∈ K'.marks ∧ K.verts ⊆ K'.verts ∧
      K'.marks.card + K'.verts.card + K.edges.card + B.pts.card ≤
        K.marks.card + K.verts.card + K'.edges.card + 2 := by
  classical
  let nv := netVertices G r K.marks
  let nd := netArcs G r K.marks
  let fresh := nv \ K.verts
  let extra := nd.filter (fun e => unorderedArc e ∉ K.edges)
  have memFresh {a : V} : a ∈ fresh ↔ NetVertex G r K.marks a ∧ a ∉ K.verts :=
    Finset.mem_sdiff.trans (and_congr_left' mem_netVertices)
  have memExtra {a b : V} : (a, b) ∈ extra ↔ Arc G r K.marks a b ∧ s(a, b) ∉ K.edges :=
    Finset.mem_filter.trans (and_congr_left' mem_netArcs)
  obtain ⟨t, ht⟩ := inh
  have rootFresh : r ∈ fresh := memFresh.mpr ⟨⟨t, ht, on_self_left r t⟩, out⟩
  have successors (a : V) : ∃ b, a ∈ fresh → Arc G r K.marks a b ∧
      ∀ i ∈ B.pts, OnGeodesic G r i a → OnGeodesic G r a (B.dest i) →
        OnGeodesic G r b (B.dest i) := by
    by_cases h : a ∈ fresh
    · obtain ⟨b, hb⟩ := B.next conn K (memFresh.mp h).2 (memFresh.mp h).1
      exact ⟨b, fun _ => hb⟩
    · exact ⟨r, fun ha => False.elim (h ha)⟩
  choose succ hs using successors
  let single := (fresh.erase r).image (fun a => (a, succ a))
  let initial := B.pts.image (fun b => (r, b))
  let freeSet := single ∪ initial
  have free_spec {a b : V} : (a, b) ∈ freeSet ↔
      (a ≠ r ∧ a ∈ fresh ∧ b = succ a) ∨ (a = r ∧ b ∈ B.pts) := by
    simp [freeSet, single, initial, Finset.mem_image, Prod.mk.injEq, and_assoc, eq_comm]
    tauto
  have free_sub : freeSet ⊆ extra := by
    rintro ⟨a, b⟩ hab
    rcases free_spec.mp hab with ⟨_, ha, rfl⟩ | ⟨rfl, hb⟩
    · exact memExtra.mpr ⟨(hs a ha).1, fun e => (memFresh.mp ha).2 (K.endpoints e).1⟩
    · exact memExtra.mpr ⟨B.arc hb, fun e => out (K.endpoints e).1⟩
  let paid := extra \ freeSet
  have chooseOld (a : V) : ∃ b, (∃ v, (a, v) ∈ paid) → (a, b) ∈ paid := by
    by_cases h : ∃ v, (a, v) ∈ paid
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨r, fun hv => (h hv).elim⟩
  choose oldHead oldHead_ok using chooseOld
  let tagged := paid.filter (fun e => e.1 ∉ K.verts ∨ e.2 ≠ oldHead e.1)
  have chooseHead (b : V) : ∃ a, (∃ v, (v, b) ∈ tagged) → (a, b) ∈ tagged := by
    by_cases h : ∃ v, (v, b) ∈ tagged
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨r, fun hv => (h hv).elim⟩
  choose tail tail_ok using chooseHead
  let charge (e : V × V) := if e ∈ tagged ∧ e.1 = tail e.2 then e.2 else e.1
  let newMarks := insert r (K.marks ∪ paid.image charge)
  have added {e : V × V} (he : e ∈ paid) : charge e ∈ newMarks :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ he))
  have headMark {a b : V} (tag : (a, b) ∈ tagged) : b ∈ newMarks := by
    have ht' := tail_ok b ⟨a, tag⟩
    have h := added (Finset.mem_filter.mp ht').1
    simpa [charge, ht'] using h
  have tailMark {a b : V} (tag : (a, b) ∈ tagged) (ne : a ≠ tail b) : a ∈ newMarks := by
    have h := added (Finset.mem_filter.mp tag).1
    simpa [charge, ne] using h
  have oldPaid {a b : V} (ha : a ∈ K.verts) (arc : Arc G r K.marks a b)
      (ne : s(a, b) ∉ K.edges) : (a, b) ∈ paid := by
    apply Finset.mem_sdiff.mpr
    refine ⟨memExtra.mpr ⟨arc, ne⟩, ?_⟩
    intro fr
    rcases free_spec.mp fr with h | h
    · exact (memFresh.mp h.2.1).2 ha
    · exact out (h.1 ▸ ha)
  have oldMark {a b : V} (ha : a ∈ K.verts) (arc : Arc G r K.marks a b)
      (ne : s(a, b) ∉ K.edges) : a ∈ newMarks := by
    have hd := oldHead_ok a ⟨b, oldPaid ha arc ne⟩
    have nt : (a, oldHead a) ∉ tagged := by simp [tagged, ha]
    simpa [charge, nt] using added hd
  have original : K.marks ⊆ newMarks := fun s h =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
  have rootMark : r ∈ newMarks := Finset.mem_insert_self _ _
  let plan : OutgoingRules G r K.verts K.edges K.marks newMarks := {
    root_out := out
    old_ends := K.endpoints
    original := original
    tag := fun a b => (a, b) ∈ tagged
    free := fun a b => (a, b) ∈ freeSet
    starts := B.pts
    terminal := B.dest
    head := headMark
    two_tails := by
      intro a c b ha hc ne
      by_cases atail : a = tail b
      · exact Or.inr (tailMark hc (fun h => ne (atail.trans h.symm)))
      · exact Or.inl (tailMark ha atail)
    exterior := by
      intro a b oa ab
      by_cases fr : (a, b) ∈ freeSet
      · exact Or.inr fr
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨memExtra.mpr ⟨ab, fun e => oa (K.endpoints e).1⟩, fr⟩, Or.inl oa⟩)
    unique := by
      intro a b c ne hb hc
      have h₁ := (free_spec.mp hb).resolve_right (fun h => ne h.1)
      have h₂ := (free_spec.mp hc).resolve_right (fun h => ne h.1)
      exact h₁.2.2.trans h₂.2.2.symm
    old_mark := oldMark
    old_heads := by
      intro a b c old ab ac nb nc bc
      by_cases eq : b = oldHead a
      · exact Or.inr (headMark (Finset.mem_filter.mpr ⟨oldPaid old ac nc,
          Or.inr (fun h => bc (eq.trans h.symm))⟩))
      · exact Or.inl (headMark (Finset.mem_filter.mpr ⟨oldPaid old ab nb, Or.inr eq⟩))
    init := by
      intro b hb
      exact ((free_spec.mp hb).resolve_left (fun h => h.1 rfl)).2
    init_ne := by
      intro b hb eq
      have h := (B.arc hb).2.1
      rw [eq] at h
      omega
    terminal_mem := B.mem
    reach := B.reach
    exclusive := B.excl
    follow := by
      intro i a b hi ar hia hat fr
      have h := (free_spec.mp fr).resolve_right (fun c => ar c.1)
      rw [h.2.2]
      exact (hs a h.2.1).2 i hi hia hat }
  let allV := K.verts ∪ nv
  let allE := K.edges ∪ nd.image unorderedArc
  have vset : (allV : Set V) = (K.verts : Set V) ∪ {w | NetVertex G r K.marks w} := by
    ext w
    simp [allV, nv, mem_netVertices]
  have eset : (allE : Set (Sym2 V)) = (K.edges : Set (Sym2 V)) ∪
      {e | ∃ a b, e = s(a, b) ∧ Arc G r K.marks a b} := by
    ext e
    simp [allE, nd, Prod.exists, mem_netArcs, unorderedArc, and_comm, eq_comm]
  have newAdj {a b : V} (he : s(a,b) ∈ allE) : G.Adj a b ∧ a ∈ allV ∧ b ∈ allV := by
    rcases Finset.mem_union.mp he with old | new
    · obtain ⟨ha, hb⟩ := K.endpoints old
      exact ⟨K.adj old, Finset.mem_union_left _ ha, Finset.mem_union_left _ hb⟩
    · obtain ⟨⟨u,v⟩, hn, eq⟩ := Finset.mem_image.mp new
      have arc := mem_netArcs.mp hn
      have lo : u ∈ nv := mem_netVertices.mpr (net_of_on conn arc.onPath arc.2.2)
      have hi : v ∈ nv := mem_netVertices.mpr arc.2.2
      rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨arc.1, Finset.mem_union_right _ lo, Finset.mem_union_right _ hi⟩
      · exact ⟨arc.1.symm, Finset.mem_union_right _ hi, Finset.mem_union_right _ lo⟩
  have allOld : K.verts ⊆ allV := Finset.subset_union_left
  let K' : Hull G := {
    verts := allV
    edges := allE
    marks := newMarks
    inside := by
      intro a ha
      rcases Finset.mem_insert.mp ha with eq | rest
      · subst a
        exact Finset.mem_union_right _ (Finset.mem_sdiff.mp rootFresh).1
      rcases Finset.mem_union.mp rest with old | new
      · exact allOld (K.inside old)
      obtain ⟨⟨p,b⟩, he, eq⟩ := Finset.mem_image.mp new
      have arc := (memExtra.mp (Finset.mem_sdiff.mp he).1).1
      have first : p ∈ allV := Finset.mem_union_right _
        (mem_netVertices.mpr (net_of_on conn arc.onPath arc.2.2))
      have second : b ∈ allV := Finset.mem_union_right _ (mem_netVertices.mpr arc.2.2)
      subst a
      dsimp [charge]
      split <;> assumption
    endpoints := fun h => (newAdj h).2
    adj := fun h => (newAdj h).1
    det_v := by rw [vset]; exact plan.protect_vertices conn rootMark K.det_v
    det_e := by rw [eset]; exact plan.protect_edges conn rootMark K.det_e }
  refine ⟨K', original, rootMark, allOld, ?_⟩
  change newMarks.card + allV.card + K.edges.card + B.pts.card ≤
    K.marks.card + K.verts.card + allE.card + 2
  have sc : single.card = (fresh.erase r).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb eq
    exact congrArg Prod.fst eq
  have ic : initial.card = B.pts.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb eq
    exact congrArg Prod.snd eq
  have dis : Disjoint single initial := by
    apply Finset.disjoint_left.mpr
    rintro z hm hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨b, hb, eq⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_erase.mp ha).1 (congrArg Prod.fst eq.symm)
  have fc : freeSet.card = single.card + initial.card := Finset.card_union_of_disjoint dis
  have erase := Finset.card_erase_add_one rootFresh
  have pd : paid.card + freeSet.card = extra.card := Finset.card_sdiff_add_card_eq_card free_sub
  have freshCard : allV.card = K.verts.card + fresh.card := by
    have eq : K.verts ∪ fresh = allV := by ext a; simp [fresh, allV]
    rw [← eq, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr (fun a ha h => (Finset.mem_sdiff.mp h).2 ha)
  have extraSub : extra ⊆ nd := Finset.filter_subset _ _
  have xc : (extra.image unorderedArc).card = extra.card :=
    Finset.card_image_of_injOn (fun a ha b hb h => arc_image_injective (extraSub ha) (extraSub hb) h)
  have ec : allE.card = K.edges.card + extra.card := by
    have eq : K.edges ∪ extra.image unorderedArc = allE := by
      ext e
      by_cases h : e ∈ K.edges
      · simp [allE, h]
      · simp [allE, h, extra, Finset.mem_image]
        constructor
        · rintro ⟨a, b, ⟨hn, _⟩, eq⟩
          exact ⟨a, b, hn, eq⟩
        · rintro ⟨a, b, hn, eq⟩
          exact ⟨a, b, ⟨hn, eq ▸ h⟩, eq⟩
    rw [← eq, ← xc, Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro e old i
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp i
    exact (Finset.mem_filter.mp hp).2 old
  have im : (paid.image charge).card ≤ paid.card := Finset.card_image_le
  have un := Finset.card_union_le K.marks (paid.image charge)
  have ins := Finset.card_insert_le r (K.marks ∪ paid.image charge)
  change newMarks.card ≤ (K.marks ∪ paid.image charge).card + 1 at ins
  omega

end X1Metric

/- Initialization and iteration of the extension. -/

namespace X1Metric

variable {V : Type*} {G : SimpleGraph V}

def UniversalParent (G : SimpleGraph V) (T : Finset V) (v p : V) : Prop :=
  G.Adj v p ∧ ∀ s ∈ T, G.dist s p + 1 = G.dist s v

theorem first_child (conn : G.Connected) {r t : V} {T : Finset V} (ht : t ∈ T) (ne : r ≠ t) :
    ∃ w, Arc G r T r w ∧ OnGeodesic G r w t := by
  obtain ⟨w, adj, step, hwt⟩ := geodesic_successor conn (on_self_left r t) ne
  exact ⟨w, ⟨adj, step, t, ht, hwt⟩, hwt⟩

theorem one_start (conn : G.Connected) (K : Hull G) {r : V} (out : r ∉ K.verts)
    (inh : K.marks.Nonempty) : ∃ B : Starts G r K.marks, B.pts.card = 1 := by
  classical
  obtain ⟨t, ht⟩ := inh
  obtain ⟨w, arc, hwt⟩ := first_child (r := r) conn ht (fun h => out (h ▸ K.inside ht))
  let B : Starts G r K.marks := {
    pts := {w}
    dest := fun _ => t
    arc := fun h => Finset.mem_singleton.mp h ▸ arc
    mem := fun _ => ht
    reach := fun h => Finset.mem_singleton.mp h ▸ hwt
    excl := by
      intro i j hi hj ne
      exact (ne ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm)).elim }
  exact ⟨B, Finset.card_singleton _⟩

theorem two_starts [Fintype V] (conn : G.Connected) (K : Hull G) {r : V} (out : r ∉ K.verts)
    (inh : K.marks.Nonempty) (none : ¬∃ w, UniversalParent G K.marks r w) :
    ∃ B : Starts G r K.marks, B.pts.card = 2 := by
  classical
  let children := Finset.univ.filter (fun w => Arc G r K.marks r w)
  let labels (w : V) := K.marks.filter (fun t => OnGeodesic G r w t)
  have child {w : V} : w ∈ children ↔ Arc G r K.marks r w := by simp [children]
  have lab {w t : V} : t ∈ labels w ↔ t ∈ K.marks ∧ OnGeodesic G r w t := Finset.mem_filter
  obtain ⟨s, hs⟩ := inh
  obtain ⟨w, hw, _⟩ := first_child (r := r) conn hs (fun h => out (h ▸ K.inside hs))
  obtain ⟨a, ha, maxa⟩ := children.exists_max_image (fun i => (labels i).card) ⟨w, child.mpr hw⟩
  have missing : ∃ t ∈ K.marks, ¬ OnGeodesic G r a t := by
    by_contra! all
    refine none ⟨a, (child.mp ha).1, ?_⟩
    intro t ht
    have eq := all t ht
    have da := SimpleGraph.dist_eq_one_iff_adj.mpr (child.mp ha).1
    unfold OnGeodesic at eq
    rw [SimpleGraph.dist_comm (u := t) (v := a), SimpleGraph.dist_comm (u := t) (v := r)]
    omega
  obtain ⟨t, ht, at'⟩ := missing
  obtain ⟨b, hb, bt⟩ := first_child (r := r) conn ht (fun h => out (h ▸ K.inside ht))
  have t_in : t ∈ labels b := lab.mpr ⟨ht, bt⟩
  have t_out : t ∉ labels a := fun h => at' (lab.mp h).2
  have ab : a ≠ b := fun h => t_out (h ▸ t_in)
  have diff : ∃ q ∈ labels a, q ∉ labels b := by
    by_contra! sub
    have eq := Finset.eq_of_subset_of_card_le sub (maxa b (child.mpr hb))
    exact t_out (eq ▸ t_in)
  obtain ⟨q, qa, qb⟩ := diff
  let dest (i : V) := if i = a then q else t
  let B : Starts G r K.marks := {
    pts := {a, b}
    dest := dest
    arc := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact child.mp ha
      · simpa only [Finset.mem_singleton.mp h] using hb
    mem := by
      intro i hi
      by_cases h : i = a <;> simp [dest, h, (lab.mp qa).1, ht]
    reach := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · simpa [dest] using (lab.mp qa).2
      · obtain rfl := Finset.mem_singleton.mp h
        simpa [dest, ab.symm] using bt
    excl := by
      intro i j hi hj ne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact (ne (hi.trans hj.symm)).elim
      · simpa [hi, hj, dest] using (show ¬OnGeodesic G r b q from fun h => qb (lab.mpr ⟨(lab.mp qa).1, h⟩))
      · simpa [hi, hj, dest, ab.symm] using at'
      · exact (ne (hi.trans hj.symm)).elim }
  exact ⟨B, by simp [B, ab]⟩

noncomputable def singletonHull (conn : G.Connected) (r : V) : Hull G := by
  classical
  exact {
    verts := {r}
    edges := ∅
    marks := {r}
    inside := fun _ h => h
    endpoints := fun h => (Finset.notMem_empty _ h).elim
    adj := fun h => (Finset.notMem_empty _ h).elim
    det_v := by
      intro u hu v same
      obtain rfl := Finset.mem_singleton.mp hu
      have hz := same u (Finset.mem_singleton_self _)
      exact conn.dist_eq_zero_iff.mp (by simpa only [SimpleGraph.dist_self] using hz.symm)
    det_e := fun _ _ h => (Finset.notMem_empty _ h).elim }

theorem seed_hull [Fintype V] (conn : G.Connected) (S : Finset V) (nonempty : S.Nonempty) :
    ∃ K : Hull G, S ⊆ K.marks ∧ K.marks.card + K.verts.card ≤ S.card + K.edges.card + 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty nonempty).elim
  | @insert r S hr ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨K, sub, bound⟩ := ih hS
      by_cases old : r ∈ K.verts
      · let T := insert r K.marks
        have incl : K.marks ⊆ T := Finset.subset_insert _ _
        let K' : Hull G := { K with
          marks := T
          inside := Finset.insert_subset old K.inside
          det_v := fun a ha b same => K.det_v a ha b (fun s hs => same s (incl hs))
          det_e := fun a b he c d adj same =>
            K.det_e a b he c d adj (fun s hs => same s (incl hs)) }
        refine ⟨K', Finset.insert_subset (Finset.mem_insert_self _ _) (sub.trans incl), ?_⟩
        change T.card + K.verts.card ≤ (insert r S).card + K.edges.card + 1
        have c := Finset.card_insert_le r K.marks
        change T.card ≤ K.marks.card + 1 at c
        rw [Finset.card_insert_of_notMem hr]
        omega
      · obtain ⟨B, size⟩ := one_start conn K old (hS.mono sub)
        obtain ⟨K', incl, added, _, cost⟩ := grow_with_starts conn K r old (hS.mono sub) B
        refine ⟨K', Finset.insert_subset added (sub.trans incl), ?_⟩
        rw [Finset.card_insert_of_notMem hr]
        omega
    · have eq : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨singletonHull conn r, by simp [singletonHull], by simp [singletonHull]⟩

theorem completed_hull [Fintype V] (conn : G.Connected) (S : Finset V) (nonempty : S.Nonempty) :
    ∃ K : Hull G, S ⊆ K.marks ∧ K.marks.card + K.verts.card ≤ S.card + K.edges.card + 1 ∧
      ∀ v ∉ K.verts, ∃ p, UniversalParent G K.marks v p := by
  classical
  let good (K : Hull G) := S ⊆ K.marks ∧ K.marks.card + K.verts.card ≤ S.card + K.edges.card + 1
  obtain ⟨K, sub, bound⟩ := seed_hull conn S nonempty
  suffices ∀ n, ∀ H : Hull G, Fintype.card V - H.verts.card = n → good H →
      ∃ Z : Hull G, good Z ∧ ∀ v ∉ Z.verts, ∃ p, UniversalParent G Z.marks v p by
    obtain ⟨Z, goodZ, doneZ⟩ := this _ K rfl ⟨sub, bound⟩
    exact ⟨Z, goodZ.1, goodZ.2, doneZ⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hn ok
    by_cases doneH : ∀ v ∉ H.verts, ∃ p, UniversalParent G H.marks v p
    · exact ⟨H, ok, doneH⟩
    push Not at doneH
    obtain ⟨r, outside, fail⟩ := doneH
    have inh := nonempty.mono ok.1
    obtain ⟨B, size⟩ := two_starts conn H outside inh (by simpa using fail)
    obtain ⟨Z, inc, added, verts, cost⟩ := grow_with_starts conn H r outside inh B
    have proper : H.verts ⊂ Z.verts := lt_of_le_of_ne verts
      (fun eq => outside (eq ▸ Z.inside added))
    have larger := Finset.card_lt_card proper
    have upper := Z.verts.card_le_univ
    refine ih _ (by omega) Z rfl ⟨ok.1.trans inc, ?_⟩
    have boundH := ok.2
    omega

end X1Metric

/- Parent edges at termination and conversion of resolving sets. -/

namespace X1Metric

variable {V : Type*} {G : SimpleGraph V}

noncomputable def edgeValue (G : SimpleGraph V) (s : V) (e : Sym2 V) : ℕ :=
  sInf {k : ℕ | ∃ x ∈ e, G.dist s x = k}

/-- The endpoint formula follows d5's DistanceCertificate4. -/
theorem edgeValue_pair (p a b : V) : edgeValue G p s(a,b) = pairDist G p a b := by
  apply (show IsLeast {k : ℕ | ∃ x ∈ s(a,b), G.dist p x = k} (pairDist G p a b) from ?_).csInf_eq
  unfold pairDist
  constructor
  · rcases le_total (G.dist p a) (G.dist p b) with h | h
    · exact ⟨a, Sym2.mem_mk_left _ _, (min_eq_left h).symm⟩
    · exact ⟨b, Sym2.mem_mk_right _ _, (min_eq_right h).symm⟩
  · rintro k ⟨x, hx, rfl⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

def Separated {X W : Type*} (d : W → X → ℕ) (B : Finset X) (T : Finset W) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, (∀ s ∈ T, d s x = d s y) → x = y

theorem IdentifiesEdges.arbitrary {T : Set V} {E : Set (Sym2 V)}
    (h : IdentifiesEdges G E T) {e f : Sym2 V} (he : e ∈ E) (hf : f ∈ G.edgeSet)
    (same : ∀ s ∈ T, edgeValue G s e = edgeValue G s f) : e = f := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      exact h a b he c d ((G.mem_edgeSet).mp hf) (fun p hp => by
        simpa only [edgeValue_pair] using same p hp)

theorem some_vertex_separates (conn : G.Connected) {e f : Sym2 V} (he : e ∈ G.edgeSet)
    (ne : e ≠ f) : ∃ s, edgeValue G s e ≠ edgeValue G s f := by
  classical
  by_contra! same
  apply ne
  induction e using Sym2.inductionOn with
  | _ a b =>
    induction f using Sym2.inductionOn with
    | _ c d =>
      have hit (p : V) (h : p = a ∨ p = b) : p = c ∨ p = d := by
        have hpd := same p
        simp only [edgeValue_pair, pairDist] at hpd
        have zero : min (G.dist p a) (G.dist p b) = 0 := by
          rcases h with rfl | rfl <;> simp
        rw [zero] at hpd
        rcases le_total (G.dist p c) (G.dist p d) with cd | dc
        · exact Or.inl (conn.dist_eq_zero_iff.mp (by simpa only [min_eq_left cd] using hpd.symm))
        · exact Or.inr (conn.dist_eq_zero_iff.mp (by simpa only [min_eq_right dc] using hpd.symm))
      have ab := ((G.mem_edgeSet).mp he).ne
      rcases hit a (Or.inl rfl) with ac | ad <;> rcases hit b (Or.inr rfl) with bc | bd
      · exact (ab (ac.trans bc.symm)).elim
      · exact Sym2.eq_iff.mpr (Or.inl ⟨ac, bd⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨ad, bc⟩)
      · exact (ab (ad.trans bd.symm)).elim

theorem separated_insert {X W : Type*} [DecidableEq X] (d : W → X → ℕ)
    (B : Finset X) (T : Finset W) (e : X) (sep : Separated d B T)
    (test : ∀ f ∈ B, e ≠ f → ∃ s, d s e ≠ d s f) :
    ∃ A : Finset W, A.card ≤ T.card + 1 ∧ Separated d (insert e B) A := by
  classical
  have assemble (A : Finset W) (incl : T ⊆ A)
      (one : ∀ y ∈ B, (∀ s ∈ A, d s e = d s y) → e = y) :
      Separated d (insert e B) A := by
    intro x hx y hy same
    rcases Finset.mem_insert.mp hx with rfl | hxb
    · rcases Finset.mem_insert.mp hy with rfl | hyb
      · rfl
      · exact one y hyb same
    · rcases Finset.mem_insert.mp hy with rfl | hyb
      · exact (one x hxb (fun p hp => (same p hp).symm)).symm
      · exact sep x hxb y hyb (fun p hp => same p (incl hp))
  by_cases bad : ∃ f ∈ B, e ≠ f ∧ ∀ s ∈ T, d s e = d s f
  · obtain ⟨f, hf, ef, tie⟩ := bad
    obtain ⟨p, hp⟩ := test f hf ef
    refine ⟨insert p T, Finset.card_insert_le _ _, assemble _ (Finset.subset_insert _ _) ?_⟩
    intro y hy same
    have fy := sep f hf y hy (fun s hs => (tie s hs).symm.trans (same s (Finset.mem_insert_of_mem hs)))
    subst y
    exact (hp (same p (Finset.mem_insert_self _ _))).elim
  · exact ⟨T, by omega, assemble T (fun _ h => h) (fun y hy h => by
      by_contra ne
      exact bad ⟨y, hy, ne, h⟩)⟩

theorem separated_superset {X W : Type*} (d : W → X → ℕ) (B M : Finset X) (T : Finset W)
    (incl : B ⊆ M) (sep : Separated d B T)
    (test : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∃ s, d s e ≠ d s f) :
    ∃ A : Finset W, Separated d M A ∧ A.card + B.card ≤ T.card + M.card := by
  classical
  have aux (C : Finset X) (sub : C ⊆ M) :
      ∃ A : Finset W, Separated d (C ∪ B) A ∧ A.card ≤ T.card + C.card := by
    induction C using Finset.induction_on with
    | empty => exact ⟨T, by simpa using sep, by simp⟩
    | @insert e C ne ih =>
      have cs : C ⊆ M := (Finset.subset_insert _ _).trans sub
      obtain ⟨L, hL, size⟩ := ih cs
      obtain ⟨A, card, hA⟩ := separated_insert d (C ∪ B) L e hL
        (fun f hf => test e (sub (Finset.mem_insert_self _ _)) f
          ((Finset.mem_union.mp hf).elim (fun h => cs h) (fun h => incl h)))
      refine ⟨A, by simpa only [Finset.insert_union] using hA, ?_⟩
      rw [Finset.card_insert_of_notMem ne]
      omega
  obtain ⟨A, det, card⟩ := aux (M \ B) Finset.sdiff_subset
  have eq : M \ B ∪ B = M := by
    ext e
    simp only [Finset.mem_union, Finset.mem_sdiff]
    by_cases h : e ∈ B <;> simp [h, (fun hh : e ∈ B => incl hh)]
  have c := Finset.card_sdiff_add_card_eq_card incl
  exact ⟨A, eq ▸ det, by omega⟩

theorem parents_and_count [Fintype V] [Fintype G.edgeSet] (H : Hull G) (inh : H.marks.Nonempty)
    (doneH : ∀ v ∉ H.verts, ∃ p, UniversalParent G H.marks v p) :
    ∃ (parent : V → V) (F : Finset (Sym2 V)),
      (∀ v ∉ H.verts, UniversalParent G H.marks v (parent v)) ∧
      (∀ e, e ∈ F ↔ (e ∈ H.edges ∨ ∃ v ∉ H.verts, s(v, parent v) = e)) ∧
      F ⊆ G.edgeFinset ∧ F.card + H.verts.card = H.edges.card + Fintype.card V := by
  classical
  have existsP (v : V) : ∃ p, v ∉ H.verts → UniversalParent G H.marks v p := by
    by_cases h : v ∈ H.verts
    · exact ⟨v, fun nh => (nh h).elim⟩
    · obtain ⟨p, hp⟩ := doneH v h
      exact ⟨p, fun _ => hp⟩
  choose parent hp using existsP
  let X := Finset.univ \ H.verts
  let arc (v : V) := s(v, parent v)
  let F := H.edges ∪ X.image arc
  have xmem {v : V} : v ∈ X ↔ v ∉ H.verts := by simp [X]
  have memF (e : Sym2 V) : e ∈ F ↔ e ∈ H.edges ∨ ∃ v ∉ H.verts, s(v, parent v) = e := by
    simp [F, X, Finset.mem_image, arc]
  refine ⟨parent, F, hp, memF, ?_, ?_⟩
  · intro e he
    apply SimpleGraph.mem_edgeFinset.mpr
    rcases (memF e).mp he with old | ⟨v, hv, rfl⟩
    · induction e using Sym2.inductionOn with
      | _ a b => exact (G.mem_edgeSet).mpr (H.adj old)
    · exact (G.mem_edgeSet).mpr (hp v hv).1
  · obtain ⟨s, hs⟩ := inh
    have size : (X.image arc).card = X.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb eq
      rcases Sym2.eq_iff.mp eq with same | same
      · exact same.1
      · have d₁ := (hp a (xmem.mp ha)).2 s hs
        have d₂ := (hp b (xmem.mp hb)).2 s hs
        rw [same.2] at d₁
        rw [← same.1] at d₂
        omega
    have dis : Disjoint H.edges (X.image arc) := by
      apply Finset.disjoint_left.mpr
      intro e he hm
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
      exact (xmem.mp ha) (H.endpoints he).1
    have add := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H.verts)
    change X.card + H.verts.card = Fintype.card V at add
    change (H.edges ∪ X.image arc).card + H.verts.card = _
    rw [Finset.card_union_of_disjoint dis, size]
    omega

theorem parent_value {T : Finset V} {u p s : V} (h : UniversalParent G T u p) (hs : s ∈ T) :
    edgeValue G s s(u, p) + 1 = G.dist s u := by
  rw [edgeValue_pair]
  unfold pairDist
  have step := h.2 s hs
  omega

theorem vertex_to_edge [Fintype V] [Fintype G.edgeSet] (conn : G.Connected)
    (S : Finset V) (inh : S.Nonempty)
    (source : ∀ a b, (∀ s ∈ S, G.dist s a = G.dist s b) → a = b) :
    ∃ A : Finset V, Separated (edgeValue G) G.edgeFinset A ∧
      A.card + Fintype.card V ≤ S.card + G.edgeFinset.card + 1 := by
  classical
  obtain ⟨H, sub, bound, doneH⟩ := completed_hull conn S inh
  obtain ⟨p, F, hp, memF, inside, size⟩ := parents_and_count H (inh.mono sub) doneH
  have det : Separated (edgeValue G) F H.marks := by
    intro e he f hf same
    by_cases old : e ∈ H.edges
    · exact H.det_e.arbitrary old (SimpleGraph.mem_edgeFinset.mp (inside hf)) same
    by_cases old' : f ∈ H.edges
    · exact (H.det_e.arbitrary old' (SimpleGraph.mem_edgeFinset.mp (inside he))
        (fun s hs => (same s hs).symm)).symm
    obtain ⟨u, hu, rfl⟩ := ((memF e).mp he).resolve_left old
    obtain ⟨v, hv, rfl⟩ := ((memF f).mp hf).resolve_left old'
    have eq := source u v (by
      intro s hs
      have a := parent_value (hp u hu) (sub hs)
      have b := parent_value (hp v hv) (sub hs)
      have c := same s (sub hs)
      omega)
    rw [eq]
  obtain ⟨A, hA, cost⟩ := separated_superset (edgeValue G) F G.edgeFinset H.marks inside det
    (fun _ he _ _ => some_vertex_separates conn (SimpleGraph.mem_edgeFinset.mp he))
  exact ⟨A, hA, by omega⟩

theorem edge_to_vertex [Fintype V] [Fintype G.edgeSet] (conn : G.Connected)
    (S : Finset V) (inh : S.Nonempty) (source : Separated (edgeValue G) G.edgeFinset S) :
    ∃ A : Finset V, (∀ a b, (∀ s ∈ A, G.dist s a = G.dist s b) → a = b) ∧
      A.card + Fintype.card V ≤ S.card + G.edgeFinset.card + 1 := by
  classical
  obtain ⟨H, sub, bound, doneH⟩ := completed_hull conn S inh
  obtain ⟨p, F, hp, memF, inside, size⟩ := parents_and_count H (inh.mono sub) doneH
  have fcard := Finset.card_le_card inside
  refine ⟨H.marks, ?_, by omega⟩
  intro a b same
  by_cases oa : a ∈ H.verts
  · exact H.det_v a oa b same
  by_cases ob : b ∈ H.verts
  · exact (H.det_v b ob a (fun s hs => (same s hs).symm)).symm
  have eq := source s(a,p a) (inside ((memF _).mpr (Or.inr ⟨a, oa, rfl⟩)))
    s(b,p b) (inside ((memF _).mpr (Or.inr ⟨b, ob, rfl⟩))) (by
      intro s hs
      have h₁ := parent_value (hp a oa) (sub hs)
      have h₂ := parent_value (hp b ob) (sub hs)
      have h₃ := same s (sub hs)
      omega)
  rcases Sym2.eq_iff.mp eq with h | h
  · exact h.1
  · obtain ⟨s, hs⟩ := inh
    have h₁ := (hp a oa).2 s (sub hs)
    have h₂ := (hp b ob).2 s (sub hs)
    rw [h.2] at h₁
    rw [← h.1] at h₂
    omega

end X1Metric

/- Minimum cardinalities and small orders. -/

namespace X1Metric

open OMA.S_arxiv_2010_10326

theorem separated_edges_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) : Separated (edgeValue G) G.edgeFinset S ↔ ResolvesEdges G S := by
  constructor
  · intro h e he f hf
    exact h e (SimpleGraph.mem_edgeFinset.mpr he) f (SimpleGraph.mem_edgeFinset.mpr hf)
  · intro h e he f hf
    exact h e (SimpleGraph.mem_edgeFinset.mp he) f (SimpleGraph.mem_edgeFinset.mp hf)

theorem minimum_attained {V : Type*} (P : Finset V → Prop) {U : Finset V} (good : P U) :
    ∃ S : Finset V, S.card = sInf {k : ℕ | ∃ A : Finset V, A.card = k ∧ P A} ∧ P S := by
  have inhabited : ({k : ℕ | ∃ A : Finset V, A.card = k ∧ P A} : Set ℕ).Nonempty :=
    ⟨U.card, U, rfl, good⟩
  exact Nat.sInf_mem inhabited

theorem metric_le_card {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    (h : ResolvesVertices G A) : metricDim G ≤ A.card :=
  Nat.sInf_le ⟨A, rfl, h⟩

theorem edge_metric_le_card {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)}
    (h : ResolvesEdges G A) : edgeMetricDim G ≤ A.card :=
  Nat.sInf_le ⟨A, rfl, h⟩

end X1Metric

open X1Metric OMA.S_arxiv_2010_10326 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_10326.main := by
  intro n G inst conn hn
  classical
  by_cases small : n ≤ 1
  · have eq (a b : Fin n) : a = b := by
      apply Fin.ext
      have ha := a.isLt
      have hb := b.isLt
      omega
    have vertices : ResolvesVertices G ∅ := fun a b _ => eq a b
    have edges : ResolvesEdges G ∅ := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ a b => exact (((G.mem_edgeSet).mp he).ne (eq a b)).elim
    have vd := metric_le_card vertices
    have ed := edge_metric_le_card edges
    simp only [Finset.card_empty, Nat.le_zero] at vd ed
    rw [vd, ed]
    simp only [Nat.cast_zero, sub_zero, abs_zero]
    omega
  have three : 3 ≤ n := by omega
  have allV : ResolvesVertices G Finset.univ := by
    intro a b same
    have h := same a (Finset.mem_univ a)
    exact conn.dist_eq_zero_iff.mp (by simpa only [SimpleGraph.dist_self] using h.symm)
  have allE : ResolvesEdges G Finset.univ := by
    intro e he f hf same
    by_contra ne
    obtain ⟨s, hs⟩ := some_vertex_separates conn he ne
    exact hs (same s (Finset.mem_univ s))
  obtain ⟨S, hSc, hS⟩ := minimum_attained _ allV
  obtain ⟨T, hTc, hT⟩ := minimum_attained _ allE
  change S.card = metricDim G at hSc
  change T.card = edgeMetricDim G at hTc
  have vnon : S.Nonempty := by
    by_contra empty
    have se := Finset.not_nonempty_iff_eq_empty.mp empty
    have clash := hS ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [se])
    exact Nat.zero_ne_one (congrArg Fin.val clash)
  have enon : T.Nonempty := by
    by_contra empty
    have te := Finset.not_nonempty_iff_eq_empty.mp empty
    have few : G.edgeFinset.card ≤ 1 := Finset.card_le_one.mpr (fun e he f hf =>
      hT e (SimpleGraph.mem_edgeFinset.mp he) f (SimpleGraph.mem_edgeFinset.mp hf) (by simp [te]))
    have count := conn.card_vert_le_card_edgeSet_add_one
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, ← G.edgeFinset_card] at count
    omega
  obtain ⟨A, asep, ac⟩ := vertex_to_edge conn S vnon hS
  obtain ⟨B, bsep, bc⟩ := edge_to_vertex conn T enon ((separated_edges_iff G T).mpr hT)
  have ea := edge_metric_le_card ((separated_edges_iff G A).mp asep)
  have vb := metric_le_card (G := G) bsep
  simp only [Fintype.card_fin] at ac bc
  rw [abs_le]
  constructor <;> omega
