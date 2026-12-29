/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessDepth
import Rati.LogicalInduction.UniversalFixed
import Rati.LogicalInduction.UniversalExistence

/-!
# World-free packing tests

Replace a witness world in a ticket by an upside threshold that is *not*
a valid upper bound. These strict tests give exactly the same cancellation
condition on explicit evidence. Lower the witness payoff of each ticket
slightly and let the common price slack go to zero.

For complete price fields this yields an existence theorem for monotone
regular systems of cuts. For incomplete fields scalar realizability
matters. Even a decided world with no scalar reading passes all packing
tests at factor one.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A finite gamble has a guaranteed floor and its payoff can strictly
exceed the threshold. Both tests use only the evidence at one date. -/
structure Bet (A : ℕ → QuoteCone Φ R) (m : ℕ) where
  day : ℕ
  late : m ≤ day
  shares : Portfolio Φ R
  floor : R
  low : (shares, floor) ∈ A day
  threshold : R
  possible : (-shares, -threshold) ∉ A day

variable {A : ℕ → QuoteCone Φ R} {m : ℕ} {D : R}

def Bet.demand (D : R) (t : Bet A m) : R :=
  t.floor + (t.threshold - t.floor) / D

/-- A cancelling list of bets cannot have a positive total demand. -/
def Packs (A : ℕ → QuoteCone Φ R) (m : ℕ) (D : R) : Prop :=
  ∀ ts : List (Bet A m), (ts.map Bet.shares).sum = 0 →
    (ts.map (Bet.demand D)).sum ≤ 0

omit [IsStrictOrderedRing R] in
theorem packs_of_cover {C : QuoteCone Φ R} (ok : Coherent C)
    (fit : ∀ t : Bet A m, (t.shares, t.demand D) ∈ C) : Packs A m D := by
  intro ts cancel
  have mem : ((ts.map Bet.shares).sum, (ts.map (Bet.demand D)).sum) ∈ C := by
    clear cancel
    induction ts with
    | nil => exact (ok.cash 0).mpr le_rfl
    | cons t _ ih => exact ok.add (fit t) ih
  rwa [cancel, ok.cash] at mem

/-- A decided cut always passes every static test at factor one,
whether or not it gives an attainable price in the field. -/
theorem packs_decided (w : CutWorld Φ R) (m : ℕ) : Packs (fun _ => w.cone) m 1 := by
  refine packs_of_cover w.regular.ok fun t => ?_
  rw [Bet.demand, div_one, add_sub_cancel]
  exact (w.decides _ _).resolve_right t.possible

variable {W : WorldStream World} {eval : World → Φ → R}

private def relax (pos : 0 < D) {δ : R} (small : 0 < δ)
    (t : Ticket W eval m) : Bet (cuts W eval) m where
  day := t.day
  late := t.late
  shares := t.shares
  floor := t.floor
  low := t.valid
  threshold := value (eval t.winner) t.shares - δ * D
  possible := by
    simp only [cuts, mem_bounds, value_neg, neg_le_neg_iff]
    exact fun cap => (sub_lt_self _ (mul_pos small pos)).not_ge (cap _ t.possible)

private theorem relaxed_sum (pos : 0 < D) {δ : R} (small : 0 < δ)
    (ts : List (Ticket W eval m)) :
    ((ts.map (relax pos small)).map (Bet.demand D)).sum =
      (ts.map (Ticket.demand D)).sum - ts.length * δ := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Bet.demand,
      Ticket.demand, relax, Nat.cast_succ]
    field_simp
    ring

/-- Exact equivalence. Strict witness thresholds lose no information even
for rational payoffs whose suprema are missing. -/
theorem packs_iff (pos : 0 < D) : Packs (cuts W eval) m D ↔ Balanced W eval m D := by
  constructor
  · intro test ts cancel
    by_contra! gain
    let G := (ts.map (Ticket.demand D)).sum
    have h : 0 < (ts.length : R) + 1 := by positivity
    let δ := G / (ts.length + 1)
    have small : 0 < δ := div_pos gain h
    have cap := test (ts.map (relax pos small)) (by rw [List.map_map]; exact cancel)
    rw [relaxed_sum pos small] at cap
    have eq : ((ts.length : R) + 1) * δ = G := mul_div_cancel₀ _ h.ne'
    change G - ts.length * δ ≤ 0 at cap
    linarith
  intro test
  obtain ⟨C, ok, _, cover⟩ := test.decide
  refine packs_of_cover ok fun t => ?_
  have high := t.possible
  simp only [cuts, mem_bounds, value_neg, neg_le_neg_iff] at high
  push Not at high
  obtain ⟨w, hw, win⟩ := high
  let u : Ticket W eval m := ⟨t.day, t.late, t.shares, t.floor, t.low, w, hw⟩
  exact ok.weaken (cover u) (add_le_add le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub win.le le_rfl) pos.le))

/-- One uniform factor on some tail, expressible with no worlds, prices,
or quantifiers over infinite trading schedules. -/
def Test (A : ℕ → QuoteCone Φ R) : Prop := ∃ m D, 1 ≤ D ∧ Packs A m D

theorem test_iff :
    Test (cuts W eval) ↔ ∃ m D, 1 ≤ D ∧ Balanced W eval m D := by
  exact ⟨fun ⟨m, D, h, p⟩ => ⟨m, D, h, (packs_iff (zero_lt_one.trans_le h)).mp p⟩,
    fun ⟨m, D, h, p⟩ => ⟨m, D, h, (packs_iff (zero_lt_one.trans_le h)).mpr p⟩⟩

/-- On scalar evidence the countable existence theorem translates directly,
including over the rationals. -/
theorem exists_of_profiles_iff [Archimedean R] [Countable Φ]
    (bounded : ∀ x, ∃ B, ∀ w ∈ W.atDay 0, |eval w x| ≤ B) :
    (∃ P, Safe (cuts W eval) P Set.univ) ↔ Test (cuts W eval) := by
  simp only [safe_iff, test_iff, exists_iff_balanced bounded]

/-- For complete fields, the finite cancellation tests characterize
constant-price existence for arbitrary claim types. -/
theorem fixed_iff_test [Archimedean R] (mono : Monotone A)
    (reg : ∀ n, Regular (A n)) (lub : HasSuprema R) :
    (∃ p, Safe A (fun _ => p) Set.univ) ↔ Test A := by
  obtain ⟨W, _, bound, eq⟩ := (representation_iff A lub).mp ⟨mono, reg⟩
  rw [← eq]
  simp only [safe_iff, test_iff, fixed_exists_iff lub,
    and_iff_right (fun n => finiteUpside_of_initial (A := Set.univ) (eval := id) bound n)]

theorem exists_iff_test [Archimedean R] (mono : Monotone A)
    (reg : ∀ n, Regular (A n)) (lub : HasSuprema R) :
    (∃ P, Safe A P Set.univ) ↔ Test A := by
  rw [← fixed_iff_test mono reg lub, ← models_exact A mono reg lub]
  simp only [safe_iff, constant_replacement lub]

end Rati.LogicalInduction.Worldless
