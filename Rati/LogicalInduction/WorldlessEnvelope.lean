/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessCapital

/-!
# The residual portfolio in the world-free packing test

A scalar price for each finite window has two jobs. It pays the demands
from the evidence and respects every bound shared by all scalar prices
at the end of that window. Include these shared bounds when testing for
inconsistency. This makes the test work over incomplete fields, even if
the evidence has no exact scalar representation.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {C : QuoteCone Φ R} {A : ℕ → QuoteCone Φ R} {P : Market Φ R}
  {q : Portfolio Φ R} {p : Φ → R} {K b c δ : R} {m n : ℕ}
  {D : R}

/-- The combined shares need not cancel. Compare the combined demand to
*any* cap on those shares implied by the scalar constraints at one date.
The date can be increased to cover every bet on the list. -/
def Checks (A : ℕ → QuoteCone Φ R) (m : ℕ) (D : R) : Prop :=
  ∀ (ts : List (Bet A m)) (N : ℕ) (b : R),
    (∀ p ∈ profiles (A N), value p (ts.map Bet.shares).sum ≤ b) →
      (ts.map (Bet.demand D)).sum ≤ b

omit [IsStrictOrderedRing R] in
theorem Checks.packs (test : Checks A m D) : Packs A m D := by
  intro ts zero
  exact test ts 0 0 fun p _ => by simp [zero]

theorem Checks.live (test : Checks A m D) (n : ℕ) : (profiles (A n)).Nonempty := by
  by_contra empty
  have absurd := test [] n (-1) fun p hp => (empty ⟨p, hp⟩).elim
  exact not_le_of_gt (neg_lt_zero.mpr zero_lt_one) absurd

theorem Center.price (ok : Coherent C) (h : Center C p K) (hk : 0 < K)
    (low : (q, b) ∈ C) (possible : (-q, -c) ∉ C) :
    b + (c-b)/(K+1) ≤ value p q := by
  have nonneg := h.valid ok q b low
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  rcases nonneg.eq_or_lt with eq | lt
  · by_contra! bad
    have gt : 0 < (c-b)/K := div_pos (by rw [← eq] at bad; linarith) hk
    have cap := h.cap ok gt (q := q) (ok.weaken low (by linarith))
    rw [div_mul_cancel₀ _ hk.ne', ← eq, sub_add_cancel] at cap
    exact possible cap
  have cap := h.cap ok (sub_pos.mpr lt) (q := q) (ok.weaken low (by linarith))
  exact sub_le_iff_le_add.mpr (by
    by_contra! bad
    exact possible (ok.weaken cap (by linarith)))

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem bet_bound (ts : List (Bet A m)) : ∃ k, ∀ t ∈ ts, t.day ≤ k := by
  induction ts with
  | nil => exact ⟨0, by simp⟩
  | cons t ts ih =>
    obtain ⟨k, h⟩ := ih
    refine ⟨max t.day k, fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact le_max_left ..
    exact (h _ hu).trans (le_max_right ..)

theorem Windows.checks (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (win : Windows A m K) (hk : 0 < K) : Checks A m (K+1) := by
  intro ts N b cap
  obtain ⟨k, early⟩ := bet_bound ts
  let n := max m (max N k)
  have hn : m ≤ n := le_max_left ..
  obtain ⟨p, hp⟩ := win n hn
  have valid := (hp n hn le_rfl).valid (ok n)
  have le := cap p (fun q t h => valid q t (mono ((le_max_left N k).trans (le_max_right ..)) h))
  refine le_trans ?_ le
  clear le cap
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, value_add]
    have day : t.day ≤ n := (early t List.mem_cons_self).trans
      ((le_max_right N k).trans (le_max_right ..))
    exact add_le_add ((hp _ t.late day).price (ok _) hk t.low t.possible)
      (ih fun u hu => early u (List.mem_cons_of_mem _ hu))

private noncomputable def raiseBet (ok : ∀ i, Coherent (A i)) {a : R} (ha : 0 < a)
    (t : Bet A m) : Bet A m where
  day := t.day
  late := t.late
  shares := a • t.shares
  floor := a * t.floor
  low := (ok _).scale t.low a ha.le
  threshold := a * t.threshold
  possible := by
    intro bound
    have h := (ok _).scale bound a⁻¹ (inv_nonneg.mpr ha.le)
    rw [smul_neg, inv_smul_smul₀ ha.ne', mul_neg, inv_mul_cancel_left₀ ha.ne'] at h
    exact t.possible h

private theorem scale_sum (ok : ∀ i, Coherent (A i)) {a : R} (ha : 0 < a)
    (ts : List (Bet A m)) :
    ((ts.map (raiseBet ok ha)).map Bet.shares).sum = a • (ts.map Bet.shares).sum ∧
    ((ts.map (raiseBet ok ha)).map (Bet.demand D)).sum = a * (ts.map (Bet.demand D)).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, smul_add, mul_add, ih.1, ih.2]
    refine ⟨rfl, congrArg (· + _) ?_⟩
    simp only [Bet.demand, raiseBet]
    ring


private def envelope (A : ℕ → QuoteCone Φ R) (m : ℕ) (D : R) : QuoteCone Φ R :=
  {z | ∃ (ts : List (Bet A m)) (N : ℕ), ∀ p ∈ profiles (A N),
    z.2 + (value p (ts.map Bet.shares).sum - (ts.map (Bet.demand D)).sum) ≤ value p z.1}

private theorem Checks.coherent (mono : Monotone A) (ok : ∀ i, Coherent (A i))
    (test : Checks A m D) : Coherent (envelope A m D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, fun le => ⟨[], 0, fun p _ => by simpa⟩⟩
    rintro ⟨ts, N, cap⟩
    have h := test ts N ((ts.map (Bet.demand D)).sum - t) (by
      intro p hp
      have lim := cap p hp
      dsimp only at lim
      rw [value_zero] at lim
      linarith)
    linarith
  · rintro q r b c ⟨ts, N, left⟩ ⟨us, M, right⟩
    refine ⟨ts ++ us, max N M, fun p hp => ?_⟩
    have h := left p fun _ _ h => hp _ _ (mono (le_max_left ..) h)
    have k := right p fun _ _ h => hp _ _ (mono (le_max_right ..) h)
    simp only [List.map_append, List.sum_append, value_add] at *
    linarith
  · rintro q b ⟨ts, N, h⟩ a ha
    rcases ha.eq_or_lt with e | pos
    · subst a
      exact ⟨[], 0, fun p _ => by simp⟩
    refine ⟨ts.map (raiseBet ok pos), N, fun p hp => ?_⟩
    obtain ⟨eq, bill⟩ := scale_sum (D := D) ok pos ts
    simp only [eq, bill, value_smul, ← mul_sub, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h p hp) ha

/-- One consistent system of price comparisons includes the demands and
all scalar consequences of every day's evidence. -/
theorem Checks.decide (mono : Monotone A) (ok : ∀ i, Coherent (A i))
    (test : Checks A m D) :
    ∃ C, Coherent C ∧ Decides C ∧ (∀ t : Bet A m, (t.shares, t.demand D) ∈ C) ∧
      (∀ n, Valid C (profiles (A n)) id) := by
  obtain ⟨C, sub, consistent, total⟩ := (test.coherent mono ok).decide
  refine ⟨C, consistent, total, fun t => sub ?_, fun n q b h => sub ?_⟩
  · exact ⟨[t], 0, fun p _ => by simp⟩
  exact ⟨[], n, fun p hp => by simpa using h p hp⟩

end Rati.LogicalInduction.Worldless
