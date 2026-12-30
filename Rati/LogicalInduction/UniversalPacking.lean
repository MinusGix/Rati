/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Universal
import Rati.LogicalInduction.UniversalCut
import Rati.LogicalInduction.BooleanFrontier

/-!
# Finite tests for a whole stream of evidence

Each ticket gives a portfolio, a date when a lower payoff bound holds, and
a possible world at that date. Protection of depth `K` requires the price
to exceed the floor by at least a `1 / (K + 1)` share of the upside at that
world. The tests below have no price process as input.

`Balanced` asks that no finite list of tickets with cancelling shares have
strictly positive total required price. Dates and witness worlds can vary
within one list. `packing_of_li` proves necessity on a tail, and
`Balanced.decide` turns the tests into one common system of price cuts.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

variable {s : Set World} {m n : ℕ} {D K δ : R} {p : Φ → R}

/-- Depth as a family of lower quote bounds, in units of the original claims. -/
theorem centered_floor_iff :
    Centered s eval p K ↔ ∀ (q : Portfolio Φ R) (b : R),
      (∀ w ∈ s, b ≤ value (eval w) q) → ∀ w ∈ s,
        value (eval w) q - b ≤ (K+1) * (value p q - b) := by
  rw [BooleanFrontier.centered_iff]
  constructor
  · intro h q b low w hw
    have nn (v) (hv : v ∈ s) : 0 ≤ BooleanFrontier.value (-b, q) (eval v) := by
      change 0 ≤ -b + value (eval v) q
      linarith [low v hv]
    have lim := h _ nn w hw
    change -b + value (eval w) q ≤ (K+1) * (-b + value p q) at lim
    simpa only [sub_eq_neg_add] using lim
  · rintro h ⟨c, q⟩ nn w hw
    have low (v) (hv : v ∈ s) : -c ≤ value (eval v) q :=
      neg_le_iff_add_nonneg'.mpr (nn v hv)
    have lim := h q _ low w hw
    change c + value (eval w) q ≤ (K+1) * (c + value p q)
    simpa only [sub_eq_neg_add, neg_neg] using lim

/-- An affine gamble valid at one date. Its chosen witness need not be
possible the next day. -/
structure Ticket (W : WorldStream World) (eval : World → Φ → R) (m : ℕ) where
  day : ℕ
  late : m ≤ day
  shares : Portfolio Φ R
  floor : R
  valid : ∀ w ∈ W.atDay day, floor ≤ value (eval w) shares
  winner : World
  possible : winner ∈ W.atDay day

/-- Price floor plus a specified fraction of one possible upside. -/
def Ticket.demand (D : R) (t : Ticket W eval m) : R :=
  t.floor + (value (eval t.winner) t.shares - t.floor) / D

theorem Ticket.demand_le (t : Ticket W eval m) (pos : 0 < D) :
    t.demand D ≤ value p t.shares ↔
      value (eval t.winner) t.shares - t.floor ≤ D * (value p t.shares - t.floor) := by
  rw [demand, ← le_sub_iff_add_le', div_le_iff₀ pos, mul_comm]

/-- The finite test, simultaneously over all dates from `m` onward. -/
def Balanced (W : WorldStream World) (eval : World → Φ → R) (m : ℕ) (D : R) : Prop :=
  ∀ ts : List (Ticket W eval m), (ts.map Ticket.shares).sum = 0 →
    (ts.map (Ticket.demand D)).sum ≤ 0

/-- A single set of lower quote bounds covers all the tickets. -/
def Covers (W : WorldStream World) (eval : World → Φ → R) (m : ℕ) (D : R)
    (C : QuoteCone Φ R) : Prop :=
  ∀ t : Ticket W eval m, (t.shares, t.demand D) ∈ C

/-- Every true lower bound on this day's profiles is available. -/
def Valid (C : QuoteCone Φ R) (s : Set World) (eval : World → Φ → R) : Prop :=
  ∀ q b, (∀ w ∈ s, b ≤ value (eval w) q) → (q, b) ∈ C

theorem Covers.valid {C : QuoteCone Φ R} (cover : Covers W eval m D C)
    (ok : Coherent C) (pos : 0 < D) (hn : m ≤ n) (live : (W.atDay n).Nonempty) :
    Valid C (W.atDay n) eval := by
  obtain ⟨w, hw⟩ := live
  intro q b low
  apply ok.weaken (cover ⟨n, hn, q, b, low, w, hw⟩)
  exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (low _ hw)) pos.le)

noncomputable def Ticket.scale (a : R) (ha : 0 ≤ a)
    (t : Ticket W eval m) : Ticket W eval m :=
  ⟨t.day, t.late, a • t.shares, a * t.floor, fun w hw => by
    rw [value_smul]; exact mul_le_mul_of_nonneg_left (t.valid _ hw) ha, t.winner, t.possible⟩

private theorem scale_list (ts : List (Ticket W eval m)) (a : R) (ha : 0 ≤ a) (D : R) :
    (((ts.map (Ticket.scale a ha)).map Ticket.shares).sum = a • (ts.map Ticket.shares).sum) ∧
    (((ts.map (Ticket.scale a ha)).map (Ticket.demand D)).sum =
      a * (ts.map (Ticket.demand D)).sum) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih.1, ih.2]
    constructor
    · rw [smul_add]; rfl
    · simp only [Ticket.demand, Ticket.scale, value_smul]; ring

/-- Finite tests suffice for a single coherent system of cuts, over any
ordered field and with no restriction on how many claims there are. -/
theorem Balanced.decide (h : Balanced W eval m D) :
    ∃ C, Coherent C ∧ Decides C ∧ Covers W eval m D C := by
  let S : QuoteCone Φ R := {z | ∃ ts : List (Ticket W eval m),
    (ts.map Ticket.shares).sum = z.1 ∧ z.2 ≤ (ts.map (Ticket.demand D)).sum}
  have ok : Coherent S := by
    constructor
    · intro b
      constructor
      · rintro ⟨ts, eq, lim⟩
        exact lim.trans (h ts eq)
      · intro hb
        exact ⟨[], rfl, hb⟩
    · rintro _ _ _ _ ⟨ts, et, ht⟩ ⟨us, eu, hu⟩
      refine ⟨ts ++ us, ?_, ?_⟩
      · rw [List.map_append, List.sum_append, et, eu]
      · rw [List.map_append, List.sum_append]; exact add_le_add ht hu
    · rintro _ _ ⟨ts, et, ht⟩ a ha
      obtain ⟨eq, cash⟩ := scale_list ts a ha D
      refine ⟨ts.map (Ticket.scale a ha), by rw [eq, et], ?_⟩
      rw [cash]
      exact mul_le_mul_of_nonneg_left ht ha
  obtain ⟨C, sub, c, tc⟩ := ok.decide
  exact ⟨C, c, tc, fun t => sub ⟨[t], by simp, by simp⟩⟩

omit [IsStrictOrderedRing R] in
theorem Covers.balanced {C : QuoteCone Φ R} (cover : Covers W eval m D C)
    (ok : Coherent C) : Balanced W eval m D := by
  intro ts cancel
  have mem : ((ts.map Ticket.shares).sum, (ts.map (Ticket.demand D)).sum) ∈ C := by
    clear cancel
    induction ts with
    | nil => exact (ok.cash 0).mpr le_rfl
    | cons t ts ih => exact ok.add (cover t) ih
  rwa [cancel, ok.cash] at mem

/-- A separate common quote for each finite collection suffices. -/
theorem balanced_of_finite_quotes
    (h : ∀ ts : List (Ticket W eval m), ∃ p : Φ → R,
      ∀ t ∈ ts, t.demand D ≤ value p t.shares) : Balanced W eval m D := by
  intro ts cancel
  obtain ⟨p, fit⟩ := h ts
  have bound : (ts.map (Ticket.demand D)).sum ≤ value p (ts.map Ticket.shares).sum := by
    clear cancel
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, value_add]
      exact add_le_add (fit t (by simp)) (ih (fun _ mem => fit _ (List.mem_cons_of_mem _ mem)))
  rwa [cancel, value_zero] at bound

/-- A later price pays for *all* earlier nonnegative gambles with nearly
the same depth. A gamble that vanishes identically is covered as well. -/
theorem simultaneous_depth [Archimedean R] (finite : FiniteVariation W eval P)
    (center : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K)
    (hk : 0 ≤ K) (slack : 0 < δ) :
    ∃ a ≥ m, ∀ n ≥ a, (W.atDay n).Nonempty → ∀ i ≥ a, i ≤ n →
      Centered (W.atDay i) eval (P n) (K + δ) := by
  let A := K + 1
  let B := K + δ + 1
  have ha : 0 < A := by unfold A; positivity
  have hb : 0 < B := by unfold B; positivity
  let ε := δ / (A*B)
  obtain ⟨a, hm, lim⟩ := finite.small m (show 0 < ε by unfold ε; positivity)
  refine ⟨a, hm, fun n hn live i hi hin => centered_floor_iff.mpr ?_⟩
  intro q b low w hw
  have upper := centered_floor_iff.mp (center i (hm.trans hi)) q b low
  let d := A * (value (P i) q - b)
  have width : Spread (W.atDay i) eval q d := fun v hv u hu =>
    (sub_le_sub_left (low u hu) _).trans (upper v hv)
  have nn : 0 ≤ d := (sub_nonneg.mpr (low w hw)).trans (upper w hw)
  rcases nn.eq_or_lt with eq | pos
  · have low' (v) (hv : v ∈ W.atDay n) := low v (W.anti hin hv)
    obtain ⟨u, hu⟩ := live
    have paid := centered_floor_iff.mp (center n (hm.trans hn)) q b low' u hu
    have gain := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr (low' u hu)).trans paid) ha
    exact (upper _ hw).trans (eq.ge.trans (mul_nonneg hb.le gain))
  have dist := (lim.later hi).distance hin live pos width
  have floor := (abs_le.mp dist).1
  have change : B * (d * ε) = δ * (value (P i) q - b) := by
    unfold d ε
    field_simp
  refine (upper w hw).trans ?_
  change A * _ ≤ B * _
  have h := mul_le_mul_of_nonneg_left floor hb.le
  rw [mul_neg, change] at h
  unfold A B at *
  linarith

omit [IsStrictOrderedRing R] in
/-- A horizon at which the last ticket in chronological order is live. -/
private theorem horizon (ts : List (Ticket W eval m)) :
    ts = [] ∨ ∃ n ≥ m, (W.atDay n).Nonempty ∧ ∀ t ∈ ts, t.day ≤ n := by
  induction ts with
  | nil => exact .inl rfl
  | cons t ts ih =>
    right
    rcases ih with rfl | ⟨n, hn, live, latest⟩
    · exact ⟨t.day, t.late, ⟨_, t.possible⟩, by simp⟩
    rcases le_total t.day n with le | le
    · exact ⟨n, hn, live, List.forall_mem_cons.mpr ⟨le, latest⟩⟩
    exact ⟨t.day, t.late, ⟨_, t.possible⟩,
      List.forall_mem_cons.mpr ⟨le_rfl, fun x hx => (latest x hx).trans le⟩⟩

theorem packing_of_depth [Archimedean R] (finite : FiniteVariation W eval P)
    (center : ∀ i ≥ m, Centered (W.atDay i) eval (P i) K)
    (hk : 0 ≤ K) (slack : 0 < δ) : ∃ a ≥ m, Balanced W eval a (K + δ + 1) := by
  obtain ⟨a, ha, fit⟩ := simultaneous_depth finite center hk slack
  refine ⟨a, ha, balanced_of_finite_quotes fun ts => ?_⟩
  rcases horizon ts with rfl | ⟨n, hn, live, last⟩
  · exact ⟨0, by simp⟩
  refine ⟨P n, fun t ht => (t.demand_le (by positivity)).mpr ?_⟩
  exact centered_floor_iff.mp (fit n hn live t.day t.late (last t ht))
    t.shares t.floor t.valid t.winner t.possible

/-- Necessary even with uncountably many claims. No bounded-payoff
assumption is needed for this implication. -/
theorem packing_of_li [Archimedean R] (safe : IsLogicalInductorStream W eval Set.univ P) :
    ∃ m : ℕ, ∃ D : R, 1 ≤ D ∧ Balanced W eval m D := by
  obtain ⟨_, K, hk, h⟩ := depth_of_li safe
  obtain ⟨m, _, test⟩ := packing_of_depth (variation_of_li safe) h (zero_le_one.trans hk)
    zero_lt_one
  exact ⟨m, _, by linarith, test⟩

end Rati.LogicalInduction.Universal
